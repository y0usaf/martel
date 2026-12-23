import Martel.Semantics.Calls.Helpers

namespace Martel.Semantics

open Martel.Ir

def countedElsewhere : Program := withHelperFunctions #[
  .leaBss ⟨9⟩ 0, .storeImm .i64 ⟨9⟩ VReg.none 1 0 1, .leaBss ⟨3⟩ 4096,
  .call VReg.none .gpr 1 0 1, .load ⟨4⟩ .i64 { base := ⟨3⟩ }, .ret (some (⟨4⟩, .gpr))]

def countedElsewhereAllocations : Allocations := withHelperAllocations [7, 6, 1, 1, 1, 16, 16, 16, 16, 8, 16, 16]

theorem countedElsewhere_allocated : martelAllocations countedElsewhere = countedElsewhereAllocations := by
  delta martelAllocations allocate liveVregs liveVregs._unary
  rw [liveWalk_by_fuel]
  decide +kernel

theorem countedElsewhere_supported : Supported countedElsewhere :=
  ⟨by decide +kernel, by decide +kernel, by rw [countedElsewhere_allocated]; decide +kernel, by decide +kernel⟩

def launchWith (regions : Array Region) : Launch :=
  { exampleLaunch with memory := { exampleLaunch.memory with regions := exampleLaunch.memory.regions ++ regions } }

def shortPage : Launch := launchWith #[⟨0x500000, 8192, true, #[ByteArray.empty, ⟨#[1, 0, 0, 0, 7, 0, 0, 0]⟩]⟩]

def countOfOne : ByteArray := setPageByte ByteArray.empty 0 1

def sharedAddresses : Launch := launchWith #[
  ⟨0x500000, 4096, true, #[ByteArray.empty]⟩, ⟨0x501000, 4, true, #[countOfOne]⟩, ⟨0x501000, 4096, true, #[countOfOne]⟩]

def tidyLaunch : Launch := launchWith #[⟨0x500000, 8192, true, #[ByteArray.empty, countOfOne]⟩]

theorem short_page_is_refused : ¬ GoodLaunch shortPage := fun good =>
  absurd (good.pages ⟨0x500000, 8192, true, #[ByteArray.empty, ⟨#[1, 0, 0, 0, 7, 0, 0, 0]⟩]⟩ (Array.getElem_mem (i := 1) (by decide))
    _ (Array.getElem_mem (i := 1) (by decide))) (by decide +kernel)

theorem shared_addresses_are_refused : ¬ GoodLaunch sharedAddresses := fun good =>
  absurd (good.separate 2 3 (by decide) (by decide) (by decide)) (by decide +kernel)

theorem tidyLaunch_good : GoodLaunch tidyLaunch where
  arguments := by decide
  low := by decide
  top := by decide
  frames := by intro _ mem; cases mem
  pages := wholePages_iff.mp (by decide +kernel)
  separate := separateRegions_iff.mp (by decide +kernel)
  stack := ⟨0, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem shortPage_means {b : Behaviour} (h : (meaning 8 countedElsewhere shortPage).Behaves (FairStack countedElsewhere shortPage) b) :
    b = .stops [] (.returned (some 0x700000002)) :=
  flat_behaves (room := 2000) (n := 40) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem sharedAddresses_means {b : Behaviour}
    (h : (meaning 8 countedElsewhere sharedAddresses).Behaves (FairStack countedElsewhere sharedAddresses) b) :
    b = .stops [] (.returned (some 2)) :=
  flat_behaves (room := 2000) (n := 40) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem machine_loses_rest_of_short_page :
    endingOf (bentCode entryOps id countedElsewhere countedElsewhereAllocations) countedElsewhere shortPage = some (.returned (some 2)) := by
  decide +kernel

theorem machine_counts_in_other_region :
    endingOf (bentCode entryOps id countedElsewhere countedElsewhereAllocations) countedElsewhere sharedAddresses = some (.returned (some 1)) := by
  decide +kernel

theorem both_conditions_needed :
    (shortPage.wholePages = false ∧ shortPage.separateRegions = true) ∧
      (sharedAddresses.wholePages = true ∧ sharedAddresses.separateRegions = false) ∧
      (tidyLaunch.wholePages = true ∧ tidyLaunch.separateRegions = true) := by
  decide +kernel

theorem tidy_launch_agrees :
    endingOf (bentCode entryOps id countedElsewhere countedElsewhereAllocations) countedElsewhere tidyLaunch = some (.returned (some 2)) ∧
      (meaning 8 countedElsewhere tidyLaunch).follow wideChoice 400 ((meaning 8 countedElsewhere tidyLaunch).start wideChoice) =
        some (.returned (some 2)) := by
  decide +kernel

end Martel.Semantics
