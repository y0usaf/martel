import Martel.Semantics.Files

namespace Martel.Semantics

open Martel.Ir

def checkProgram (p : Program) (allocations : Allocations) : Bool :=
  allocations.size == p.funcs.size && rcKeepsVectors p.funcs p.rc &&
    (List.range p.funcs.size).all fun f =>
      checkAllocation p.rc (arrGetD p.funcs f {}) (arrGetD allocations f default)

def BehavesVirtually (p : Program) (l : Launch) (b : Behaviour) : Prop :=
  Behaves p (virtualFiles p) l b

def BehavesAllocated (p : Program) (allocations : Allocations) (l : Launch) (b : Behaviour) : Prop :=
  Behaves p (locatedFiles ⟨p, allocations⟩) l b

def GetsStuckWithin (p : Program) (l : Launch) (b : Behaviour) : Prop :=
  ∃ before why, BehavesVirtually p l (.stops before (.stuck why)) ∧ b.StartsWith before

def AllocationPreservesBehaviour : Prop :=
  ∀ (p : Program) (allocations : Allocations), checkProgram p allocations = true →
    ∀ (l : Launch) (b : Behaviour), BehavesAllocated p allocations l b →
      BehavesVirtually p l b ∨ GetsStuckWithin p l b

end Martel.Semantics
