import Martel.X86
import Martel.Semantics.Calls.Systems

namespace Martel.Semantics

open Martel.Ir

inductive Op where
  | mov (dst src : UInt8)
  | const (dst : UInt8) (value : I64)
  | load (dst base : UInt8) (off : Int)
  | store (base : UInt8) (off : Int) (src : UInt8)
  | lea (dst base : UInt8) (off : Int)
  | push (r : UInt8)
  | pop (r : UInt8)
  | grow (bytes : Nat)
  | shrink (bytes : Nat)
  | round
  | call (target : FnId)
  | callAt (r : UInt8)
  | jump (target : FnId)
  | ret
  | callRc (unlessTagged dec : Bool) (r : UInt8)
  | callCtor
  | skipNull (r : UInt8) (over : Nat)
  | skipCount (dec : Bool) (r : UInt8) (free last : Nat)
  | skipThreads (flag : UInt32) (over : Nat)
  | count (dec : Bool) (r : UInt8)
  | countLocked (r : UInt8)
  | jumpSlow
  | low32 (dst src : UInt8)
  | shiftRight (r : UInt8) (bits : Nat)
  | lowByte (dst src : UInt8)
  deriving BEq, DecidableEq, Inhabited, Repr

def Op.returns : Op → Bool
  | .call _ | .callAt _ | .callRc .. | .callCtor => true
  | _ => false

inductive Spot where
  | start
  | entry (f : FnId)
  | site (f : FnId) (pc : Nat)
  | rc (dec : Bool) (r : UInt8)
  | slow
  | ctor
  deriving BEq, DecidableEq, Inhabited, Repr

structure CodePlace where
  block : Spot
  at_ : Nat
  deriving BEq, DecidableEq, Inhabited, Repr

structure Helpers where
  rc : Bool → UInt8 → List Op
  slow : List Op
  ctor : List Op

structure Code where
  allocations : Allocations
  entry : FnId → List Op
  site : FnId → Nat → Option (List Op × Nat)
  helpers : Helpers

structure ReturnWords where
  word : CodePlace → Word
  place : Word → Option CodePlace

structure Mach where
  gpr : Vector Word 16
  vec : Vector Vec512 32
  mask : Vector Word 8
  memory : Memory
  place : CodePlace

def rsp : Nat := 4
def rbp : Nat := 5

def argumentRegisters : List UInt8 := [7, 6, 2, 1, 8, 9]
def savedAroundRc : List UInt8 := [0, 1, 2, 6, 8, 9, 10, 11]

def rcOps (stubs : RtStubs) (dec : Bool) (r : UInt8) : List Op :=
  [.skipNull r 3, .skipCount dec r 2 3, .skipThreads stubs.mtBss 2, .count dec r, .ret] ++
    if dec then [.push 7, .mov 7 r, .jumpSlow] else [.countLocked r, .ret]

def slowOps (stubs : RtStubs) : List Op :=
  savedAroundRc.map .push ++ [.const 6 1, .call stubs.dec] ++ savedAroundRc.reverse.map .pop ++ [.pop 7, .ret]

def ctorOps (stubs : RtStubs) : List Op :=
  [.low32 2 7, .shiftRight 2 16, .low32 6 7, .shiftRight 6 8, .lowByte 6 6, .lowByte 7 7, .jump stubs.allocCtor]

def martelHelpers : Option RtStubs → Helpers
  | some stubs => ⟨rcOps stubs, slowOps stubs, ctorOps stubs⟩
  | none => ⟨fun _ _ => [], [], []⟩

def Code.ops (code : Code) (main : FnId) : Spot → List Op
  | .start => [.call main]
  | .entry f => code.entry f
  | .site f pc => ((code.site f pc).map (·.1)).getD []
  | .rc dec r => code.helpers.rc dec r
  | .slow => code.helpers.slow
  | .ctor => code.helpers.ctor

def Memory.whole (m : Memory) : Memory := { m with frames := [(m.stackLow, m.stackHigh)] }

def Memory.put (m : Memory) (a : Word) (n : Nat) (w : Word) : Option Memory :=
  (m.whole.store a n w).map fun out => { out with frames := m.frames }

def Memory.putWords (m : Memory) (a : Word) : List Word → Option Memory
  | [] => some m
  | w :: rest => (m.put a 8 w).bind fun m => m.putWords (a + 8) rest

def Memory.apart (m : Memory) (a : Word) (size : Nat) : Bool :=
  a.toNat % pageBytes != 0 || a.toNat + pagesFor size * pageBytes ≤ m.stackLow || m.stackHigh ≤ a.toNat

def Effect.sparesStack (m : Memory) : Effect → Bool
  | .unmap a size => m.apart a size
  | _ => true

def Mach.reg (s : Mach) (r : UInt8) : Word := vget s.gpr r.toNat
def Mach.setReg (s : Mach) (r : UInt8) (w : Word) : Mach := { s with gpr := vset s.gpr r.toNat w }
def Mach.sp (s : Mach) : Word := vget s.gpr rsp
def Mach.go (s : Mach) (block : Spot) (at_ : Nat) : Mach := { s with place := ⟨block, at_⟩ }

def Mach.skip (s : Mach) (n : Nat) : Mach := s.go s.place.block (s.place.at_ + n)

def orBadAddress (o : Option Mach) : Reached Mach :=
  match o with
  | some s => .next s
  | none => .halt (.stuck .badAddress)

def Mach.lower (s : Mach) (n : Nat) (k : Mach → Reached Mach) : Reached Mach :=
  if s.sp.toNat < s.memory.stackLow + n then .halt (.exhausted .stack) else k (s.setReg 4 (s.sp - n.toUInt64))

def Mach.push (s : Mach) (w : Word) (k : Mach → Reached Mach) : Reached Mach :=
  s.lower 8 fun s =>
    match s.memory.put s.sp 8 w with
    | some memory => k { s with memory }
    | none => .halt (.stuck .badAddress)

def Mach.recount (s : Mach) (r : UInt8) (f : Word → Word) : Reached Mach :=
  orBadAddress do
    let c ← s.memory.whole.load (s.reg r) 4
    let memory ← s.memory.put (s.reg r) 4 (f c)
    pure { s with memory }

section
variable (p : Program) (code : Code) (words : ReturnWords) (main : FnId)

def Mach.enter (s : Mach) (f : FnId) : Reached Mach :=
  if f.toNat < p.funcs.size then .next (s.go (.entry f) 0) else .halt (.stuck .badFunction)

def Mach.leaving (s : Mach) : Mach :=
  match s.place.block with
  | .site f _ => { s with memory := s.memory.closeFrame (p.stackSize f) }
  | _ => s

def Mach.exec (s : Mach) (op : Op) : Reached Mach :=
  let back := words.word ⟨s.place.block, s.place.at_ + 1⟩
  let s := s.go s.place.block (s.place.at_ + 1)
  match op with
  | .mov d r => .next (s.setReg d (s.reg r))
  | .const d v => .next (s.setReg d v.bits)
  | .load d b off => orBadAddress ((s.memory.whole.load (s.reg b + X86.toU64 off) 8).map (s.setReg d))
  | .store b off r => orBadAddress ((s.memory.put (s.reg b + X86.toU64 off) 8 (s.reg r)).map fun memory => { s with memory })
  | .lea d b off => .next (s.setReg d (s.reg b + X86.toU64 off))
  | .push r => s.push (s.reg r) .next
  | .pop r => orBadAddress ((s.memory.whole.load s.sp 8).map fun w => (s.setReg 4 (s.sp + 8)).setReg r w)
  | .grow n => s.lower n .next
  | .shrink n => .next (s.setReg 4 (s.sp + n.toUInt64))
  | .round => s.lower (s.sp.toNat % 64) .next
  | .call f => s.push back fun s => s.enter p f
  | .callAt r =>
    match p.functionAt (s.reg r) with
    | some f => s.push back fun s => s.enter p f
    | none => .halt (.stuck .badFunction)
  | .jump f => (s.leaving p).enter p f
  | .ret =>
    match s.memory.whole.load s.sp 8 with
    | none => .halt (.stuck .badAddress)
    | some w =>
      match words.place w with
      | some ⟨block, at_⟩ => .next (((s.leaving p).setReg 4 (s.sp + 8)).go block at_)
      | none => .halt (.stuck .badFunction)
  | .callRc unlessTagged dec r =>
    if unlessTagged && s.reg r &&& 1 != 0 then .next s else s.push back fun s => .next (s.go (.rc dec r) 0)
  | .callCtor => s.push back fun s => .next (s.go .ctor 0)
  | .skipNull r n => .next (if s.reg r == 0 then s.skip n else s)
  | .skipCount dec r free last =>
    match s.memory.whole.load (s.reg r) 4 with
    | some c => .next (if c == 0 then s.skip free else if dec && c == 1 then s.skip last else s)
    | _ => .halt (.stuck .badAddress)
  | .skipThreads flag n =>
    match s.memory.whole.load (p.bssBase + flag.toUInt64) 8 with
    | some w => .next (if w != 0 then s.skip n else s)
    | none => .halt (.stuck .badAddress)
  | .count dec r => s.recount r fun c => if dec then c - 1 else c + 1
  | .countLocked r => s.recount r (· + 1)
  | .jumpSlow => .next (s.go .slow 0)
  | .low32 d r => .next (s.setReg d (s.reg r &&& 0xffffffff))
  | .shiftRight r n => .next (s.setReg r (s.reg r >>> n.toUInt64))
  | .lowByte d r => .next (s.setReg d (s.reg r &&& 0xff))

def Code.placement : Placement := ⟨p, code.allocations⟩

def Mach.slot (s : Mach) (off : Nat) : Word := s.sp + off.toUInt64

def Mach.readV (s : Mach) (f : FnId) (v : VReg) : Eval Val :=
  let get (o : Option Val) : Eval Val := match o with | some x => pure x | none => throw .badFrame
  match vregClass (p.func f) v, (code.placement p).loc f v with
  | .gpr, .reg r => pure (.word (vget s.gpr r.toNat))
  | .vec, .reg r => pure (.vec (vget s.vec r.toNat))
  | .mask, .reg r => pure (.mask (vget s.mask r.toNat))
  | .gpr, .spill off => get ((s.memory.whole.load (s.slot off) 8).map .word)
  | .mask, .spill off => get ((s.memory.whole.load (s.slot off) 8).map .mask)
  | .vec, .spill off => get ((s.memory.whole.loadVec (s.slot off)).map .vec)

def Mach.writeV (s : Mach) (f : FnId) (v : VReg) (value : Val) : Option Mach :=
  match value, (code.placement p).loc f v with
  | .word w, .reg r => some { s with gpr := vset s.gpr r.toNat w }
  | .vec x, .reg r => some { s with vec := vset s.vec r.toNat x }
  | .mask m, .reg r => some { s with mask := vset s.mask r.toNat m }
  | .word w, .spill off | .mask w, .spill off => (s.memory.put (s.slot off) 8 w).map fun memory => { s with memory }
  | .vec x, .spill off => (s.memory.putWords (s.slot off) x.words).map fun memory => { s with memory }

def Mach.finish (s : Mach) (junk : Junk) (f : FnId) (inst : Inst) : Mach :=
  let out := (code.placement p).clobber junk f inst ⟨s.gpr, s.vec, s.mask, #[], s.gpr⟩
  { s with gpr := vset out.gpr rbp (vget s.gpr rbp), vec := out.vec, mask := out.mask }

def Mach.body (c : Choice) (s : Mach) (f : FnId) (pc : Nat) : Reached Mach :=
  let func := p.func f
  if h : pc < func.insts.size then
    let inst := func.insts[pc]
    let done := (s.finish p code c.junk f inst).go (.site f (pc + 1)) 0
    match eval p s.memory.whole s.sp.toNat func.callArgs (s.readV p code f) inst with
    | .error e => .halt (.stuck e)
    | .ok action =>
      match action with
      | .next => .next done
      | .write d v => orBadAddress (done.writeV p code f d v)
      | .store a n w => orBadAddress ((s.memory.put a n w).map fun memory => { done with memory })
      | .exchangeAdd a w d =>
        orBadAddress do
          let old ← s.memory.whole.load a 8
          let memory ← s.memory.put a 8 (old + w)
          Mach.writeV p code { done with memory } f d (.word old)
      | .goto target =>
        let pc := arrGetD (arrGetD p.labels f.toNat #[]) target.toNat func.insts.size
        if arrGetD func.insts pc .fence == .label target then .next (done.go (.site f pc) 0) else .halt (.stuck .badLabel)
      | .wait request => .wait request s
      | .halt outcome => .halt outcome
      | .enter .. | .tail .. | .leave _ => .halt (.stuck .badFunction)
  else .halt (.stuck .endOfFunction)

def Mach.step (c : Choice) (s : Mach) : Reached Mach :=
  match (code.ops main s.place.block)[s.place.at_]? with
  | some op => s.exec p words op
  | none =>
    match s.place.block with
    | .start => .halt (if s.place.at_ == 1 then .returned (some (vget s.gpr 0)) else .stuck .badFunction)
    | .entry f =>
      let size := p.stackSize f
      let memory := if size == 0 then s.memory else { s.memory with frames := (s.sp.toNat, s.sp.toNat + size) :: s.memory.frames }
      .next ({ s with memory }.go (.site f 0) 0)
    | .site f pc =>
      match code.site f pc with
      | some (_, next) => .next (s.go (.site f next) 0)
      | none => s.body p code c f pc
    | .rc .. | .slow | .ctor => .halt (.stuck .badFunction)

def Mach.resume (c : Choice) (s : Mach) (request : Request) (reply : Reply) : Reached Mach :=
  match s.place.block with
  | .site f pc =>
    let inst := arrGetD (p.func f).insts pc .fence
    let done := (s.finish p code c.junk f inst).go (.site f (pc + 1)) 0
    let back (memory : Memory) (value : Word) : Reached Mach :=
      orBadAddress (Mach.writeV p code { done with memory } f inst.dstV (.word value))
    match request, reply with
    | .syscall _ _, .returned value effects =>
      if effects.all (·.sparesStack s.memory) then
        match applyEffects s.memory effects with
        | some m => back m value
        | none => .impossible
      else .impossible
    | .syscall _ _, .gone => .halt .replaced
    | .mmap bytes, .mapped a =>
      match s.memory.map a bytes.toNat true with
      | some m => back m a
      | none => .impossible
    | .mmap _, .refused => .halt (.exhausted .memory)
    | .munmap a bytes, .returned value [] =>
      if value != 0 then .next done
      else if s.memory.apart a bytes.toNat then .next { done with memory := s.memory.unmap a bytes.toNat }
      else .impossible
    | _, _ => .impossible
  | _ => .impossible

def loadArguments (args : Array Word) (gpr : Vector Word 16) : Vector Word 16 :=
  (argumentRegisters.zip args.toList).foldl (fun gpr (r, w) => vset gpr r.toNat w) gpr

def machine (l : Launch) : System Mach where
  start c := .next
    { gpr := vset (loadArguments l.args c.junk.gpr) rsp l.stackTop.toUInt64
      vec := c.junk.vec, mask := c.junk.mask, memory := l.memory, place := ⟨.start, 0⟩ }
  step := Mach.step p code words l.main
  resume := Mach.resume p code
  memory := Mach.memory

end

end Martel.Semantics
