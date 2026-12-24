import Martel.Semantics.Sanity
import Martel.Semantics.Calls.OneResult

namespace Martel.Semantics
open Martel.Ir

theorem accepted_narrow {rc : Option RtStubs} {func : IrFunc} {a : Allocation} (h : checkAllocation rc func a = true) :
    func.nVRegs < 4294967296 := by
  simp only [checkAllocation, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem pair_defined (answer : Nat → Reply) : Defined (BehavesVirtually pairProgram pairLaunch) answer := by
  intro before why h _
  obtain ⟨_, same, ends⟩ := behaves_endsIn pair_ends h
  cases same
  rcases ends with ends | ends <;> cases ends

end Martel.Semantics
