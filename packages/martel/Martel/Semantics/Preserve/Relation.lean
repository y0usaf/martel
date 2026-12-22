import Martel.Semantics.Allocation

namespace Martel.Semantics

open Martel.Ir

def held (o : Owners) (c : Nat) : Nat := arrGetD o c 0

def Clean (o : Owners) : Prop := rejected o = false

def codeCells (code : Nat) : List Nat := if code % 2 = 0 then [code / 2] else List.range' (code / 2) 8

def codeOf (cells : Array Nat) (v : VReg) : Nat := arrGetD cells v.idx badCell

structure Owns (cells : Array Nat) (o : Owners) (v : VReg) : Prop where
  usable : codeOf cells v ≠ badCell
  held : ∀ c ∈ codeCells (codeOf cells v), held o c = v.idx + 1

def Placement.ctx (pl : Placement) (f : FnId) : CheckCtx := checkCtx pl.program.rc (pl.program.func f) (pl.alloc f)

def Placement.cells (pl : Placement) (f : FnId) : Array Nat := (pl.ctx f).cells

def Agrees (pl : Placement) (f : FnId) (o : Owners) (vr : Virtual) (lr : Located) : Prop :=
  ∀ v x, Owns (pl.cells f) o v → arrGetD vr v.idx none = some x → pl.read f lr v = .ok x

structure Kept (pl : Placement) (f : FnId) (vr : Virtual) (lr : Located) : Prop where
  width : vr.size = (pl.program.func f).nVRegs
  slots : lr.slots.size = ((pl.alloc f).frameBytes - (pl.program.func f).slotBase) / 8
  saved : ∀ r ∈ calleeSavedGprs, (pl.alloc f).savesGpr (pl.program.func f) r.toUInt8 = false → vget lr.gpr r = vget lr.entry r

structure Certified (pl : Placement) (f : FnId) (cert : Array Owners) (own : Nat → Owners) : Prop where
  narrow : (pl.program.func f).nVRegs < 4294967296
  located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs
  entry : Clean (paramsDisjoint (pl.cells f) (pl.program.func f).params.toList (own 0))
  before : ∀ (i : Nat) (h : i < (pl.program.func f).insts.size),
    own i = ownersBefore (pl.ctx f) cert (pl.program.func f).insts[i] (own (i + 1))
  label : ∀ (i : Nat) (h : i < (pl.program.func f).insts.size) (id : UInt32),
    (pl.program.func f).insts[i] = .label id → certOwners cert id = own i

structure Certificate (pl : Placement) where
  keeps : rcKeepsVectors pl.program.funcs pl.program.rc = true
  cert : FnId → Array Owners
  own : FnId → Nat → Owners
  good : ∀ f : FnId, f.toNat < pl.program.funcs.size → Certified pl f (cert f) (own f)

def isCall : Inst → Bool
  | .call .. | .indirectCall .. => true
  | _ => false

def falls : Inst → Bool
  | .jmp _ | .ret _ | .tailCall .. => false
  | _ => true

structure Regs (pl : Placement) (ct : Certificate pl) (f : FnId) (pc : Nat) (vr : Virtual) (lr : Located) : Prop where
  inRange : f.toNat < pl.program.funcs.size
  clean : Clean (ct.own f pc)
  agrees : Agrees pl f (ct.own f pc) vr lr
  kept : Kept pl f vr lr

inductive Suspended (pl : Placement) (ct : Certificate pl) : Vector Word 16 → List (Frame Virtual) → List (Frame Located) → Prop where
  | nil {entry} : Suspended pl ct entry [] []
  | cons {entry f pc base top vr lr vs ls} (h : pc < (pl.program.func f).insts.size) :
      isCall (pl.program.func f).insts[pc] = true → Regs pl ct f pc vr lr →
      (∀ r ∈ calleeSavedGprs, vget entry r = vget lr.gpr r) → Suspended pl ct lr.entry vs ls →
      Suspended pl ct entry (⟨f, pc, base, top, vr⟩ :: vs) (⟨f, pc, base, top, lr⟩ :: ls)

inductive Similar (pl : Placement) (ct : Certificate pl) : State Virtual → State Located → Prop where
  | mk {m f pc base top vr lr vs ls} : Regs pl ct f pc vr lr → Suspended pl ct lr.entry vs ls →
      Similar pl ct ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ ⟨m, ⟨⟨f, pc, base, top, lr⟩, ls⟩⟩

inductive Waiting (pl : Placement) (ct : Certificate pl) : Request → State Virtual → State Located → Prop where
  | mk {request m f pc base top vr lr vs ls} (h : pc < (pl.program.func f).insts.size) :
      falls (pl.program.func f).insts[pc] = true →
      (match request with
        | .munmap .. => (pl.program.func f).insts[pc].defV.isSome = false
        | _ => (pl.program.func f).insts[pc].dstV = (pl.program.func f).insts[pc].defV) →
      Regs pl ct f pc vr lr → Suspended pl ct lr.entry vs ls →
      Waiting pl ct request ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ ⟨m, ⟨⟨f, pc, base, top, lr⟩, ls⟩⟩

inductive Follows (pl : Placement) (ct : Certificate pl) : Result Virtual → Result Located → Prop where
  | stuck {why r} : Follows pl ct (.halt (.stuck why)) r
  | next {s t} : Similar pl ct s t → Follows pl ct (.next s) (.next t)
  | wait {request s t} : Waiting pl ct request s t → Follows pl ct (.wait request s) (.wait request t)
  | halt {o} : Follows pl ct (.halt o) (.halt o)
  | impossible : Follows pl ct .impossible .impossible

end Martel.Semantics
