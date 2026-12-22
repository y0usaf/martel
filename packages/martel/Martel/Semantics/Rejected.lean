import Martel.Semantics.Sanity

namespace Martel.Semantics
open Martel.Ir

def labelProgram : Program := sanityProgram #[{
  vregClasses := #[.gpr, .gpr, .gpr]
  callArgs := #[(⟨1⟩, .gpr)]
  insts := #[
    .constI64 ⟨0⟩ 60,
    .branchICmpImm .eq ⟨0⟩ 60 0,
    .ret none,
    .label 0,
    .constI64 ⟨1⟩ 1,
    .constI64 ⟨2⟩ 2,
    .syscall ⟨2⟩ ⟨0⟩ 0 1,
    .jmp 1] }]

def labelAllocations : Allocations :=
  #[{ sanityAllocation #[.reg 1, .reg 6, .reg 6] 0 with maxLbl := 1 }]

def wideProgram (n : Nat) : Program := sanityProgram #[{
  retTy := .i64
  vregClasses := .replicate n .gpr
  insts := #[.constI64 ⟨0⟩ 1, .constI64 VReg.none 2, .ret (some (⟨0⟩, .gpr))] }]

def wideAllocations (n : Nat) : Allocations := #[sanityAllocation (.replicate n (.reg 1)) 0]

theorem label_now_rejected : checkProgram labelProgram labelAllocations = false := by decide +kernel

theorem wide_now_rejected {n : Nat} (big : 4294967295 < n) : checkProgram (wideProgram n) (wideAllocations n) = false := by
  have size : ((wideProgram n).func 0).nVRegs = n := Array.size_replicate
  have no : checkAllocation none ((wideProgram n).func 0) (arrGetD (wideAllocations n) 0 default) = false := by
    unfold checkAllocation
    dsimp only
    rw [size, show decide (n < 4294967296) = false from decide_eq_false (by omega)]
    simp only [Bool.false_and]
  show (_ && _ && (checkAllocation none ((wideProgram n).func 0) (arrGetD (wideAllocations n) 0 default) && true)) = false
  rw [no]
  simp

end Martel.Semantics
