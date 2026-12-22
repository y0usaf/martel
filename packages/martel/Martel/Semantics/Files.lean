import Martel.Semantics.Instr

namespace Martel.Semantics

open Martel.Ir

abbrev Virtual := Array (Option Val)

def vregClass (func : IrFunc) (v : VReg) : RegClass := arrGetD func.vregClasses v.idx .gpr

def Virtual.read (regs : Virtual) (v : VReg) : Eval Val :=
  match arrGetD regs v.idx none with
  | some x => pure x
  | none => throw .undefinedRegister

def Virtual.write (func : IrFunc) (regs : Virtual) (v : VReg) (value : Option Val) : Eval Virtual :=
  if v.idx < regs.size then
    match value with
    | some x => if x.regClass == vregClass func v then pure (aset regs v.idx (some x)) else throw .wrongClass
    | none => if vregClass func v == .gpr then pure (aset regs v.idx none) else throw .wrongClass
  else throw .noDestination

def bindParams {R : Type} (write : R → VReg → Option Val → Eval R) (args : Array Word) :
    List (VReg × Ty) → Nat → R → Eval R
  | [], _, regs => pure regs
  | (v, _) :: rest, i, regs => do
    let regs ← write regs v (args[i]?.map .word)
    bindParams write args rest (i + 1) regs

def Virtual.enter (func : IrFunc) (args : Array Word) : Eval Virtual :=
  bindParams (Virtual.write func) args func.params.toList 0 (arrReplicate func.nVRegs none)

def virtualFiles (p : Program) : RegFiles Virtual where
  launch _ f args := Virtual.enter (p.func f) args
  read _ regs v := regs.read v
  finish _ _ _ regs := regs
  write _ f regs v value := Virtual.write (p.func f) regs v value
  call _ _ _ callee args := Virtual.enter (p.func callee) args
  tail _ _ _ callee args := Virtual.enter (p.func callee) args
  back _ _ _ _ _ saved := saved

structure Located where
  gpr : Vector Word 16
  vec : Vector Vec512 32
  mask : Vector Word 8
  slots : Array Word
  entry : Vector Word 16

@[inline] def vget {α : Type} {n : Nat} [Inhabited α] (xs : Vector α n) (i : Nat) : α :=
  if h : i < n then xs[i] else default

@[inline] def vset {α : Type} {n : Nat} (xs : Vector α n) (i : Nat) (x : α) : Vector α n :=
  if h : i < n then xs.set i x h else xs

def copyRegs (src : Vector Word 16) : List Nat → Vector Word 16 → Vector Word 16
  | [], dst => dst
  | r :: rest, dst => copyRegs src rest (vset dst r (vget src r))

def scratchGprs : List Nat := [0, 2, 11]
def callerSavedGprs : List Nat := [0, 1, 2, 6, 7, 8, 9, 10, 11]
def calleeSavedGprs : List Nat := [3, 5, 12, 13, 14, 15]
def scratchVecs : List Nat := [14, 15, 30, 31]
def scratchMask : Nat := 7

abbrev Allocations := Array Allocation

structure Placement where
  program : Program
  allocations : Allocations

def Placement.alloc (pl : Placement) (f : FnId) : Allocation := arrGetD pl.allocations f.toNat default

def Placement.loc (pl : Placement) (f : FnId) (v : VReg) : Loc := arrGetD (pl.alloc f).locs v.idx (.spill 0)

def Placement.slot (pl : Placement) (f : FnId) (off size : Nat) : Eval Nat :=
  if slotFits (pl.program.func f) (pl.alloc f) off size then pure ((off - (pl.program.func f).slotBase) / 8)
  else throw .badFrame

def slotWord (regs : Located) (i : Nat) : Word := arrGetD regs.slots i 0

def slotVec (regs : Located) (i : Nat) : Vec512 :=
  ⟨slotWord regs i, slotWord regs (i + 1), slotWord regs (i + 2), slotWord regs (i + 3),
   slotWord regs (i + 4), slotWord regs (i + 5), slotWord regs (i + 6), slotWord regs (i + 7)⟩

def setSlots (slots : Array Word) (i : Nat) : List Word → Array Word
  | [] => slots
  | w :: rest => setSlots (aset slots i w) (i + 1) rest

def Placement.read (pl : Placement) (f : FnId) (regs : Located) (v : VReg) : Eval Val :=
  match vregClass (pl.program.func f) v, pl.loc f v with
  | .gpr, .reg r => pure (.word (vget regs.gpr r.toNat))
  | .vec, .reg r => pure (.vec (vget regs.vec r.toNat))
  | .mask, .reg r => pure (.mask (vget regs.mask r.toNat))
  | .gpr, .spill off => do pure (.word (slotWord regs (← pl.slot f off 8)))
  | .mask, .spill off => do pure (.mask (slotWord regs (← pl.slot f off 8)))
  | .vec, .spill off => do pure (.vec (slotVec regs (← pl.slot f off 64)))

def Placement.put (pl : Placement) (f : FnId) (regs : Located) (v : VReg) (value : Val) : Eval Located :=
  match value, pl.loc f v with
  | .word w, .reg r => pure { regs with gpr := vset regs.gpr r.toNat w }
  | .vec x, .reg r => pure { regs with vec := vset regs.vec r.toNat x }
  | .mask m, .reg r => pure { regs with mask := vset regs.mask r.toNat m }
  | .word w, .spill off | .mask w, .spill off => do
    let i ← pl.slot f off 8
    pure { regs with slots := aset regs.slots i w }
  | .vec x, .spill off => do
    let i ← pl.slot f off 64
    pure { regs with slots := setSlots regs.slots i x.words }

def Placement.write (pl : Placement) (junk : Junk) (f : FnId) (regs : Located) (v : VReg) (value : Option Val) : Eval Located :=
  match value with
  | some x => if x.regClass == vregClass (pl.program.func f) v then pl.put f regs v x else throw .wrongClass
  | none =>
    if vregClass (pl.program.func f) v == .gpr then pl.put f regs v (.word (vget junk.gpr 0)) else throw .wrongClass

def Placement.clobber (pl : Placement) (junk : Junk) (f : FnId) (inst : Inst) (regs : Located) : Located :=
  let rc := pl.program.rc
  let func := pl.program.func f
  let gpr := copyRegs junk.gpr scratchGprs regs.gpr
  let gpr := if (pl.alloc f).needsFp func then vset gpr 5 (vget junk.gpr 5) else gpr
  let gpr := if isScratchClob inst then vset gpr 1 (vget junk.gpr 1) else gpr
  let gpr := if isCallClobber rc inst then copyRegs junk.gpr callerSavedGprs gpr else gpr
  if isVecClobber inst && !(isRcCall rc inst && rcKeepsVectors pl.program.funcs rc) then
    { regs with gpr, vec := junk.vec, mask := junk.mask }
  else
    { regs with gpr, vec := scratchVecs.foldl (fun xs r => vset xs r (vget junk.vec r)) regs.vec,
                mask := vset regs.mask scratchMask (vget junk.mask scratchMask) }

def restoreRegs (alloc : Allocation) (func : IrFunc) (regs : Located) : List Nat → Vector Word 16 → Vector Word 16
  | [], out => out
  | r :: rest, out =>
    restoreRegs alloc func regs rest (vset out r (if alloc.savesGpr func r.toUInt8 then vget regs.entry r else vget regs.gpr r))

def Placement.leaveRegs (pl : Placement) (f : FnId) (regs : Located) (out : Vector Word 16) : Vector Word 16 :=
  restoreRegs (pl.alloc f) (pl.program.func f) regs calleeSavedGprs out

def Placement.enter (pl : Placement) (junk : Junk) (callee : FnId) (args : Array Word) (gpr : Vector Word 16) : Eval Located :=
  let func := pl.program.func callee
  let words := ((pl.alloc callee).frameBytes - func.slotBase) / 8
  bindParams (pl.write junk callee) args func.params.toList 0
    { gpr, vec := junk.vec, mask := junk.mask, slots := Array.ofFn (n := words) fun i => junk.slot i.val, entry := gpr }

def locatedFiles (pl : Placement) : RegFiles Located where
  launch junk f args := pl.enter junk f args junk.gpr
  read f regs v := pl.read f regs v
  finish junk f inst regs := pl.clobber junk f inst regs
  write junk f regs v value := pl.write junk f regs v value
  call junk _ regs callee args := pl.enter junk callee args (copyRegs regs.gpr calleeSavedGprs junk.gpr)
  tail junk f regs callee args := pl.enter junk callee args (pl.leaveRegs f regs junk.gpr)
  back junk f regs g inst saved :=
    let caller := pl.clobber junk g inst saved
    { caller with gpr := pl.leaveRegs f regs caller.gpr }

end Martel.Semantics
