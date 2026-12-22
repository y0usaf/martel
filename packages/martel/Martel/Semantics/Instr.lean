import Martel.Semantics.Base
import Martel.RegCheck

namespace Martel.Semantics

open Martel.Ir

structure Program where
  funcs : Array IrFunc
  labels : Array (Array Nat)
  rc : Option RtStubs
  functionAddress : FnId → Word
  functionAt : Word → Option FnId
  rodataBase : Word
  bssBase : Word
  float : FloatOps

def Program.func (p : Program) (f : FnId) : IrFunc := arrGetD p.funcs f.toNat {}

def immWord (i : I32) : Word := i.bits.toInt32.toInt64.toUInt64

def boolWord (b : Bool) : Word := if b then 1 else 0

def countOnes : Word → Nat → Word
  | _, 0 => 0
  | w, n + 1 => (w &&& (1 : Word)) + countOnes (w >>> 1) n

def countTrailingZeros : Word → Nat → Word
  | _, 0 => 0
  | w, n + 1 => if (w &&& (1 : Word)) == 1 then 0 else (1 : Word) + countTrailingZeros (w >>> 1) n

def equalBytes : Word → Word → Nat → Word
  | _, _, 0 => 0
  | a, b, n + 1 => boolWord (a.toUInt8 == b.toUInt8) ||| (equalBytes (a >>> 8) (b >>> 8) n <<< 1)

def equalByteMask : List Word → List Word → Word
  | a :: as, b :: bs => equalBytes a b 8 ||| (equalByteMask as bs <<< 8)
  | _, _ => 0

def splatByte (w : Word) : Vec512 :=
  let x := (w &&& 0xff) * 0x0101010101010101
  ⟨x, x, x, x, x, x, x, x⟩

def compare (op : CmpOp) (a b : Word) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a.toInt64 < b.toInt64
  | .le => a.toInt64 ≤ b.toInt64
  | .gt => b.toInt64 < a.toInt64
  | .ge => b.toInt64 ≤ a.toInt64
  | .ult => a < b
  | .ule => a ≤ b
  | .ugt => b < a
  | .uge => b ≤ a

def signedOverflow (a b : Word) : Bool := a == 0x8000000000000000 && b == 0xffffffffffffffff

def binary (fl : FloatOps) (op : IBinOp) (a b : Word) : Option Word :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => some (a <<< (b &&& 63))
  | .ushr => some (a >>> (b &&& 63))
  | .shr => some (a.toInt64 >>> (b &&& 63).toInt64).toUInt64
  | .udiv => if b == 0 then none else some (a / b)
  | .umod => if b == 0 then none else some (a % b)
  | .div => if b == 0 || signedOverflow a b then none else some (a.toInt64 / b.toInt64).toUInt64
  | .mod => if b == 0 || signedOverflow a b then none else some (a.toInt64 % b.toInt64).toUInt64
  | .fadd64 => some (fl.add a b)
  | .fsub64 => some (fl.sub a b)
  | .fmul64 => some (fl.mul a b)
  | .fdiv64 => some (fl.div a b)
  | .flt64 => some (boolWord (fl.less a b))

def takesImmediate : IBinOp → Bool
  | .add | .sub | .mul | .and | .or | .xor | .shl | .shr | .ushr => true
  | _ => false

def LoadKind.bytes : LoadKind → Nat
  | .i64 => 8
  | .u32 => 4
  | .u16 => 2
  | .u8 => 1
  | .v64U8 => 64

def StoreKind.bytes : StoreKind → Nat
  | .i64 => 8
  | .u32 => 4
  | .u16 => 2
  | .u8 => 1

inductive Action where
  | next
  | write (dst : VReg) (value : Val)
  | store (address : Word) (bytes : Nat) (value : Word)
  | exchangeAdd (address value : Word) (dst : VReg)
  | goto (target : UInt32)
  | enter (callee : FnId) (args : Array Word)
  | tail (callee : FnId) (args : Array Word)
  | leave (value : Option Word)
  | wait (request : Request)
  | halt (outcome : Outcome)
  deriving Inhabited

abbrev Eval := Except Stuck

abbrev ReadReg := VReg → Eval Val

def readWord (read : ReadReg) (v : VReg) : Eval Word := do
  match ← read v with
  | .word w => pure w
  | _ => throw .wrongClass

def readVec (read : ReadReg) (v : VReg) : Eval Vec512 := do
  match ← read v with
  | .vec x => pure x
  | _ => throw .wrongClass

def readMask (read : ReadReg) (v : VReg) : Eval Word := do
  match ← read v with
  | .mask m => pure m
  | _ => throw .wrongClass

def scaleFactor : UInt8 → Eval Word
  | 1 => pure 1
  | 2 => pure 2
  | 4 => pure 4
  | 8 => pure 8
  | _ => throw .badOperand

def scaledIndex (read : ReadReg) (addr : MemAddr) : Eval Word :=
  if addr.index.isSome then do
    let i ← readWord read addr.index
    let s ← scaleFactor addr.scale
    pure (i * s)
  else pure 0

def effectiveAddress (read : ReadReg) (addr : MemAddr) : Eval Word := do
  if addr.base.isNone then throw .badOperand
  let b ← readWord read addr.base
  let i ← scaledIndex read addr
  pure (b + i + immWord addr.disp)

def leaAddress (read : ReadReg) (addr : MemAddr) : Eval Word :=
  if addr.base.isNone then
    if addr.index.isNone then throw .badOperand
    else do
      let i ← scaledIndex read addr
      pure (i + immWord addr.disp)
  else effectiveAddress read addr

def readArgs (read : ReadReg) (args : CallArgs) (start count : Nat) (acc : Array Word) : Eval (Array Word) :=
  match count with
  | 0 => pure acc
  | n + 1 =>
    if h : start < args.size then do
      let w ← readWord read args[start].1
      readArgs read args (start + 1) n (acc.push w)
    else throw .badOperand

def evalUnary (fl : FloatOps) (read : ReadReg) (op : UnOp) (src : VReg) : Eval Val :=
  match op with
  | .zeroExt32 => do pure (.word ((← readWord read src) &&& 0xffffffff))
  | .tzcnt => do pure (.word (countTrailingZeros (← readWord read src) 64))
  | .popcnt64 => do pure (.word (countOnes (← readWord read src) 64))
  | .cvtI64F64 => do pure (.word (fl.ofSigned (← readWord read src)))
  | .vsplat64U8 => do pure (.vec (splatByte (← readWord read src)))
  | .kpopcnt => do pure (.word (countOnes (← readMask read src) 64))
  | .kToI64 => do pure (.word (← readMask read src))

def rcCallArgs (rc : Option RtStubs) (dstClass : RegClass) (inst : Inst) (args : Array Word) : Eval (Array Word) :=
  if isRcCall rc inst then
    if dstClass != .vec && (arrGetD args 0 0 &&& 1) != 0 then throw .taggedPointer else pure (args.push 1)
  else pure args

def unpackCtorArgs (rc : Option RtStubs) (callee : FnId) (args : Array Word) : Array Word :=
  match rc with
  | some stubs =>
    if args.size == 1 && callee == stubs.allocCtor then
      let w := arrGetD args 0 0
      #[w &&& 0xff, (w >>> 8) &&& 0xff, (w &&& 0xffffffff) >>> 16]
    else args
  | none => args

def branch (taken : Bool) (target : UInt32) : Action := if taken then .goto target else .next

def eval (p : Program) (m : Memory) (stackBase : Nat) (args : CallArgs) (read : ReadReg) (inst : Inst) : Eval Action :=
  match inst with
  | .label _ | .fence | .cpuPause => pure .next
  | .mov dst src isVec => do
    if isVec then throw .badOperand
    pure (.write dst (.word (← readWord read src)))
  | .constI64 dst val => pure (.write dst (.word val.bits))
  | .ibin dst op a b => do
    let x ← readWord read a
    let y ← readWord read b
    match binary p.float op x y with
    | some w => pure (.write dst (.word w))
    | none => pure (.halt (.trapped .divide))
  | .ibinImm dst op a imm => do
    if !takesImmediate op then throw .badOperand
    let x ← readWord read a
    match binary p.float op x (immWord imm) with
    | some w => pure (.write dst (.word w))
    | none => pure (.halt (.trapped .divide))
  | .un dst op src => do pure (.write dst (← evalUnary p.float read op src))
  | .icmp dst op a b => do
    let x ← readWord read a
    let y ← readWord read b
    pure (.write dst (.word (boolWord (compare op x y))))
  | .icmpImm dst op a imm => do
    let x ← readWord read a
    pure (.write dst (.word (boolWord (compare op x (immWord imm)))))
  | .load dst kind addr => do
    let a ← effectiveAddress read addr
    match kind with
    | .v64U8 =>
      match m.loadVec a with
      | some v => pure (.write dst (.vec v))
      | none => throw .badAddress
    | _ =>
      match m.load a (LoadKind.bytes kind) with
      | some w => pure (.write dst (.word w))
      | none => throw .badAddress
  | .store kind addr val => do
    let a ← effectiveAddress read addr
    let w ← readWord read val
    pure (.store a (StoreKind.bytes kind) w)
  | .storeImm kind base index scale disp imm => do
    let a ← effectiveAddress read { base, index, scale, disp }
    pure (.store a (StoreKind.bytes kind) (immWord imm))
  | .vcmpEq64U8 dst a b => do
    let x ← readVec read a
    let y ← readVec read b
    pure (.write dst (.mask (equalByteMask x.words y.words)))
  | .prefetchT0 addr => do
    let _ ← effectiveAddress read addr
    pure .next
  | .jmp target => pure (.goto target)
  | .branchICmp op a b target => do
    let x ← readWord read a
    let y ← readWord read b
    pure (branch (compare op x y) target)
  | .branchICmpImm op a imm target => do
    let x ← readWord read a
    pure (branch (compare op x (immWord imm)) target)
  | .branchTestImm a imm zero target => do
    let x ← readWord read a
    pure (branch (((x &&& immWord imm) == 0) == zero) target)
  | .mmapAnon _ bytes => do pure (.wait (.mmap (← readWord read bytes)))
  | .munmap ptr bytes => do
    let a ← readWord read ptr
    let n ← readWord read bytes
    pure (.wait (.munmap a n))
  | .leaRodata dst off => pure (.write dst (.word (p.rodataBase + off.toUInt64)))
  | .leaBss dst off => pure (.write dst (.word (p.bssBase + off.toUInt64)))
  | .stackAddr dst off => pure (.write dst (.word (stackBase + off.toNat).toUInt64))
  | .lea dst addr => do pure (.write dst (.word (← leaAddress read addr)))
  | .syscall _ num start len => do
    let n ← readWord read num
    let xs ← readArgs read args start.toNat len.toNat #[]
    if xs.size > 6 then throw .badOperand
    if n == 60 || n == 231 then pure (.halt (.exited (arrGetD xs 0 0).toUInt8))
    else pure (.wait (.syscall n xs))
  | .call _ dstClass target start len => do
    let xs ← readArgs read args start.toNat len.toNat #[]
    let ys ← rcCallArgs p.rc dstClass inst xs
    pure (.enter target (unpackCtorArgs p.rc target ys))
  | .indirectCall _ _ func start len => do
    let f ← readWord read func
    let xs ← readArgs read args start.toNat len.toNat #[]
    match p.functionAt f with
    | some callee => pure (.enter callee xs)
    | none => throw .badFunction
  | .tailCall target start len => do
    let xs ← readArgs read args start.toNat len.toNat #[]
    if xs.size > 6 then throw .badOperand
    pure (.tail target xs)
  | .ret none => pure (.leave none)
  | .ret (some (v, _)) => do pure (.leave (some (← readWord read v)))
  | .leaFunc dst target => pure (.write dst (.word (p.functionAddress target)))
  | .spawnThread .. => throw .thread
  | .atomicLoad dst addr => do
    let a ← effectiveAddress read addr
    match m.load a 8 with
    | some w => pure (.write dst (.word w))
    | none => throw .badAddress
  | .atomicStore addr val => do
    let a ← effectiveAddress read addr
    let w ← readWord read val
    pure (.store a 8 w)
  | .atomicAdd addr val => do
    let a ← effectiveAddress read addr
    let w ← readWord read val
    pure (.exchangeAdd a w val)

structure Junk where
  gpr : Vector Word 16
  vec : Vector Vec512 32
  mask : Vector Word 8
  slot : Nat → Word

structure Choice where
  junk : Junk
  stack : Nat → FnId → Option Nat
  stale : Nat → UInt8

structure RegFiles (R : Type) where
  launch : Junk → FnId → Array Word → Eval R
  read : FnId → R → VReg → Eval Val
  finish : Junk → FnId → Inst → R → R
  write : Junk → FnId → R → VReg → Option Val → Eval R
  call : Junk → FnId → R → FnId → Array Word → Eval R
  tail : Junk → FnId → R → FnId → Array Word → Eval R
  back : Junk → FnId → R → FnId → Inst → R → R

structure Frame (R : Type) where
  func : FnId
  pc : Nat
  stackBase : Nat
  stackTop : Nat
  regs : R

structure Thread (R : Type) where
  current : Frame R
  callers : List (Frame R)

structure State (R : Type) where
  memory : Memory
  thread : Thread R

inductive Result (R : Type) where
  | next (state : State R)
  | wait (request : Request) (state : State R)
  | halt (outcome : Outcome)
  | impossible

def Memory.fill (m : Memory) (stale : Nat → UInt8) (a : Nat) : Nat → Memory
  | 0 => m
  | n + 1 =>
    match findRegion m.regions a 1 0 with
    | some i => Memory.fill { m with regions := amod m.regions i fun r => r.setByte a (stale a) } stale (a + 1) n
    | none => Memory.fill m stale (a + 1) n

def Memory.openFrame (m : Memory) (stale : Nat → UInt8) (base size : Nat) : Memory :=
  if size == 0 then m
  else
    let m := m.fill stale base size
    { m with frames := (base, base + size) :: m.frames }

def Memory.closeFrame (m : Memory) (size : Nat) : Memory :=
  if size == 0 then m else { m with frames := m.frames.tail }

def Program.stackSize (p : Program) (f : FnId) : Nat := (p.func f).stackBytes.toNat

section
variable {R : Type} (p : Program) (files : RegFiles R)

def enterFrame (c : Choice) (m : Memory) (callee : FnId) (top : Nat) (callers : List (Frame R)) (regs : Eval R) : Result R :=
  if callee.toNat < p.funcs.size then
    match c.stack top callee with
    | none => .halt (.exhausted .stack)
    | some base =>
      let size := p.stackSize callee
      if base % 16 == 0 && m.stackLow ≤ base && base + size ≤ top && top ≤ m.stackHigh then
        match regs with
        | .ok regs => .next ⟨m.openFrame c.stale base size, ⟨⟨callee, 0, base, top, regs⟩, callers⟩⟩
        | .error e => .halt (.stuck e)
      else .impossible
  else .halt (.stuck .badFunction)

def writeBack (c : Choice) (m : Memory) (f : FnId) (inst : Inst) (pc stackBase stackTop : Nat) (regs : R)
    (callers : List (Frame R)) (value : Option Val) : Result R :=
  let regs := files.finish c.junk f inst regs
  match files.write c.junk f regs inst.dstV value with
  | .ok regs => .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, regs⟩, callers⟩⟩
  | .error e => .halt (.stuck e)

def leaveFrame (c : Choice) (m : Memory) (f : FnId) (regs : R) (value : Option Word) : List (Frame R) → Result R
  | [] => .halt (.returned value)
  | ⟨g, pc, stackBase, stackTop, saved⟩ :: callers =>
    let m := m.closeFrame (p.stackSize f)
    let inst := arrGetD (p.func g).insts pc .fence
    let regs := files.back c.junk f regs g inst saved
    if inst.dstV.isSome then
      match files.write c.junk g regs inst.dstV (value.map .word) with
      | .ok regs => .next ⟨m, ⟨⟨g, pc + 1, stackBase, stackTop, regs⟩, callers⟩⟩
      | .error e => .halt (.stuck e)
    else .next ⟨m, ⟨⟨g, pc + 1, stackBase, stackTop, regs⟩, callers⟩⟩

def perform (c : Choice) (m : Memory) (f : FnId) (inst : Inst) (pc stackBase stackTop : Nat) (regs : R)
    (callers : List (Frame R)) (action : Action) : Result R :=
  match action with
  | .next => .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, files.finish c.junk f inst regs⟩, callers⟩⟩
  | .write dst value =>
    match files.write c.junk f (files.finish c.junk f inst regs) dst (some value) with
    | .ok regs => .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, regs⟩, callers⟩⟩
    | .error e => .halt (.stuck e)
  | .store a n w =>
    match m.store a n w with
    | some m => .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, files.finish c.junk f inst regs⟩, callers⟩⟩
    | none => .halt (.stuck .badAddress)
  | .exchangeAdd a w dst =>
    match m.load a 8 with
    | none => .halt (.stuck .badAddress)
    | some old =>
      match m.store a 8 (old + w) with
      | none => .halt (.stuck .badAddress)
      | some m =>
        match files.write c.junk f (files.finish c.junk f inst regs) dst (some (.word old)) with
        | .ok regs => .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, regs⟩, callers⟩⟩
        | .error e => .halt (.stuck e)
  | .goto target =>
    let pc := arrGetD (arrGetD p.labels f.toNat #[]) target.toNat (p.func f).insts.size
    match arrGetD (p.func f).insts pc .fence with
    | .label id =>
      if id == target then .next ⟨m, ⟨⟨f, pc, stackBase, stackTop, files.finish c.junk f inst regs⟩, callers⟩⟩
      else .halt (.stuck .badLabel)
    | _ => .halt (.stuck .badLabel)
  | .enter callee args =>
    enterFrame p c m callee stackBase (⟨f, pc, stackBase, stackTop, regs⟩ :: callers) (files.call c.junk f regs callee args)
  | .tail callee args =>
    enterFrame p c (m.closeFrame (p.stackSize f)) callee stackTop callers (files.tail c.junk f regs callee args)
  | .leave value => leaveFrame p files c m f regs value callers
  | .wait request => .wait request ⟨m, ⟨⟨f, pc, stackBase, stackTop, regs⟩, callers⟩⟩
  | .halt outcome => .halt outcome

def step (c : Choice) (s : State R) : Result R :=
  let ⟨m, ⟨⟨f, pc, stackBase, stackTop, regs⟩, callers⟩⟩ := s
  let func := p.func f
  if h : pc < func.insts.size then
    let inst := func.insts[pc]
    match eval p m stackBase func.callArgs (files.read f regs) inst with
    | .ok action => perform p files c m f inst pc stackBase stackTop regs callers action
    | .error e => .halt (.stuck e)
  else .halt (.stuck .endOfFunction)

def resume (c : Choice) (s : State R) (request : Request) (reply : Reply) : Result R :=
  let ⟨m, ⟨⟨f, pc, stackBase, stackTop, regs⟩, callers⟩⟩ := s
  let inst := arrGetD (p.func f).insts pc .fence
  let back (m : Memory) (value : Word) : Result R :=
    writeBack files c m f inst pc stackBase stackTop regs callers (some (.word value))
  match request, reply with
  | .syscall _ _, .returned value effects =>
    match applyEffects m effects with
    | some m => back m value
    | none => .impossible
  | .syscall _ _, .gone => .halt .replaced
  | .mmap bytes, .mapped a =>
    match m.map a bytes.toNat true with
    | some m => back m a
    | none => .impossible
  | .mmap _, .refused => .halt (.exhausted .memory)
  | .munmap a bytes, .returned value [] =>
    let m := if value == 0 then m.unmap a bytes.toNat else m
    .next ⟨m, ⟨⟨f, pc + 1, stackBase, stackTop, files.finish c.junk f inst regs⟩, callers⟩⟩
  | _, _ => .impossible

structure Launch where
  memory : Memory
  main : FnId
  args : Array Word
  stackTop : Nat

def launch (c : Choice) (l : Launch) : Result R :=
  enterFrame p c l.memory l.main l.stackTop [] (files.launch c.junk l.main l.args)

inductive Step : State R → Option Event → State R → Prop where
  | silent {c s s'} : step p files c s = .next s' → Step s none s'
  | event {c c' s w s' request reply} : step p files c s = .wait request w → resume p files c' w request reply = .next s' →
      Step s (some ⟨w.memory, request, reply⟩) s'

inductive Halts : State R → List Event → Outcome → Prop where
  | silent {c s outcome} : step p files c s = .halt outcome → Halts s [] outcome
  | event {c c' s w request reply outcome} : step p files c s = .wait request w →
      resume p files c' w request reply = .halt outcome → Halts s [⟨w.memory, request, reply⟩] outcome

inductive Steps : State R → List Event → State R → Prop where
  | refl {s} : Steps s [] s
  | cons {s event t events u} : Step p files s event t → Steps t events u → Steps s (event.toList ++ events) u

inductive Behaves (l : Launch) : Behaviour → Prop where
  | fails {c outcome} : launch p files c l = .halt outcome → Behaves l (.stops [] outcome)
  | stops {c s t events last outcome} : launch p files c l = .next s → Steps p files s events t →
      Halts p files t last outcome → Behaves l (.stops (events ++ last) outcome)
  | runs {c} (s : Nat → State R) (events : Nat → Option Event) : launch p files c l = .next (s 0) →
      (∀ n, Step p files (s n) (events n) (s (n + 1))) → Behaves l (.runs events)

end

def labelTable (func : IrFunc) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for pc in [0:func.insts.size] do
    match arrGetD func.insts pc .fence with
    | .label id =>
      if out.size ≤ id.toNat then out := out ++ arrReplicate (id.toNat + 1 - out.size) func.insts.size
      out := aset out id.toNat pc
    | _ => pure ()
  return out

end Martel.Semantics
