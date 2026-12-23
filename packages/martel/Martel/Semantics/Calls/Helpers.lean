import Martel.Semantics.Calls.Limits

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

abbrev Walked := Array Nat × Array Nat × Array Nat × Array Nat × Nat × Nat

def rowByCount (blocks : Array (Nat × Nat)) (firstClob predList : Array Nat) (stamp v : Nat) (defMark : Array Nat) :
    Nat → Nat → Array Nat → Array Nat → Array Nat → Array Nat → Nat → Nat → Walked
  | 0, _, inMark, outMark, stack, loPairs, lo, hi => (inMark, outMark, stack, loPairs, lo, hi)
  | n + 1, k, inMark, outMark, stack, loPairs, lo, hi =>
    let pb := arrGetD predList k 0
    let oNew := arrGetD outMark pb 0 != stamp
    let p1 := (blocks.getD pb (0, 0)).2 - 1
    let iNew := arrGetD inMark pb 0 != stamp && arrGetD defMark pb 0 != stamp
    let p2 := (blocks.getD pb (0, 0)).1
    let lo := if oNew then Nat.min lo p1 else lo
    let hi := if oNew then Nat.max hi p1 else hi
    rowByCount blocks firstClob predList stamp v defMark n (k + 1) (if iNew then aset inMark pb stamp else inMark)
      (if oNew then aset outMark pb stamp else outMark) (if iNew then stack.push pb else stack)
      (if oNew && arrGetD firstClob pb noPos != noPos then loPairs.push (pairKV pb v) else loPairs)
      (if iNew then Nat.min lo p2 else lo) (if iNew then Nat.max hi p2 else hi)

def walkByFuel (blocks : Array (Nat × Nat)) (firstClob predStart predList : Array Nat) (stamp v k stop fuel : Nat)
    (inMark outMark defMark stack loPairs : Array Nat) (lo hi : Nat) : Walked :=
  let row := rowByCount blocks firstClob predList stamp v defMark (stop - k) k inMark outMark stack loPairs lo hi
  match fuel with
  | 0 => row
  | fuel + 1 =>
    let (inMark, outMark, stack, loPairs, lo, hi) := row
    if stack.isEmpty then row
    else
      let b := arrGetD stack (stack.size - 1) 0
      walkByFuel blocks firstClob predStart predList stamp v (arrGetD predStart b 0) (arrGetD predStart (b + 1) 0) fuel
        inMark outMark defMark stack.pop loPairs lo hi

theorem liveWalk_by_fuel : @liveWalk = @walkByFuel := by
  funext blocks firstClob predStart predList stamp v k stop fuel inMark outMark defMark stack loPairs lo hi
  induction fuel generalizing k stop inMark outMark stack loPairs lo hi with
  | zero =>
    generalize count : stop - k = n
    induction n generalizing k inMark outMark stack loPairs lo hi with
    | zero =>
      rw [liveWalk, walkByFuel, count, ite_eq_right (by omega)]
      rfl
    | succ n ih =>
      rw [liveWalk, walkByFuel, count, ite_eq_left (by omega), ih _ _ _ _ _ _ _ (by omega), walkByFuel, show stop - (k + 1) = n by omega]
      rfl
  | succ fuel outer =>
    generalize count : stop - k = n
    induction n generalizing k inMark outMark stack loPairs lo hi with
    | zero =>
      rw [liveWalk, walkByFuel, count, ite_eq_right (by omega)]
      simp only [rowByCount, outer]
      rfl
    | succ n ih =>
      rw [liveWalk, walkByFuel, count, ite_eq_left (by omega), ih _ _ _ _ _ _ _ (by omega), walkByFuel, show stop - (k + 1) = n by omega]
      rfl

def located (regs : List UInt8) (maxLbl : Nat) : Allocation :=
  { handWritten [] #[] 0 with locs := (regs.map fun r => if r == 16 then .spill 0 else .reg r).toArray, maxLbl }

def withHelperAllocations (main : List UInt8) : Allocations :=
  #[located main 0, located [7, 6, 1, 8, 8, 1, 6, 16, 16, 16, 16, 16] 2, located [7, 6, 1, 1, 8, 8, 1, 16, 16, 16, 16, 16] 4,
    located [7, 6, 1, 8, 1, 7, 7, 16, 16, 16, 16, 16] 0]

def exampleStubs : RtStubs := { inc := 1, dec := 2, allocCtor := 3, mtBss := 0 }

def counting (params : Nat) (insts : Array Inst) : IrFunc :=
  { params := paramList params, vregClasses := .replicate 12 .gpr, callArgs := argList [3, 8, 5, 4], insts }

def withHelperFunctions (main : Array Inst) : Program :=
  { exampleProgram #[
      { counting 3 main with retTy := .i64 },
      counting 2 (incFunction 0),
      counting 2 (decFunctionStart 0 ++ #[.label 3, .label 2, .storeImm .u32 ⟨0⟩ VReg.none 1 8 5, .label 1, .ret none]),
      { counting 3 #[.ibinImm ⟨3⟩ .mul ⟨1⟩ 100, .ibinImm ⟨4⟩ .mul ⟨2⟩ 10000, .ibin ⟨5⟩ .add ⟨0⟩ ⟨3⟩, .ibin ⟨6⟩ .add ⟨5⟩ ⟨4⟩,
          .ret (some (⟨6⟩, .gpr))] with retTy := .i64 }] with
    rc := some exampleStubs, bssBase := 0x500000 }

def freeing : Program := withHelperFunctions #[
  .leaBss ⟨3⟩ 64, .storeImm .u32 ⟨3⟩ VReg.none 1 0 1, .constI64 ⟨8⟩ 3,
  .call VReg.none .vec 1 1 1, .call VReg.none .gpr 1 0 1, .call VReg.none .gpr 2 0 1, .call VReg.none .gpr 2 0 1,
  .load ⟨4⟩ .i64 { base := ⟨3⟩, disp := 8 }, .ibinImm ⟨4⟩ .mul ⟨4⟩ 10, .ibin ⟨4⟩ .add ⟨4⟩ ⟨0⟩, .ibinImm ⟨4⟩ .mul ⟨4⟩ 10,
  .ibin ⟨4⟩ .add ⟨4⟩ ⟨1⟩, .ibinImm ⟨4⟩ .mul ⟨4⟩ 10, .ibin ⟨4⟩ .add ⟨4⟩ ⟨2⟩, .ret (some (⟨4⟩, .gpr))]

def built : Program := withHelperFunctions #[
  .constI64 ⟨5⟩ 0x180207, .call ⟨6⟩ .gpr 3 2 1, .ret (some (⟨6⟩, .gpr))]

def helperLaunch : Launch :=
  { exampleLaunch with memory := { exampleLaunch.memory with
      regions := exampleLaunch.memory.regions.push ⟨0x500000, 4096, true, #[ByteArray.empty]⟩ } }

theorem helperLaunch_good : GoodLaunch helperLaunch where
  arguments := by decide
  low := by decide
  top := by decide
  frames := by intro _ mem; cases mem
  pages := wholePages_iff.mp (by decide +kernel)
  separate := separateRegions_iff.mp (by decide +kernel)
  stack := ⟨0, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

def freeingAllocations : Allocations := withHelperAllocations [7, 6, 1, 8, 8, 16, 16, 16, 9, 16, 16, 16]
def builtAllocations : Allocations := withHelperAllocations [7, 6, 1, 16, 16, 8, 1, 16, 16, 16, 16, 16]

theorem freeing_allocated : martelAllocations freeing = freeingAllocations := by
  delta martelAllocations allocate liveVregs liveVregs._unary
  rw [liveWalk_by_fuel]
  decide +kernel

theorem built_allocated : martelAllocations built = builtAllocations := by
  delta martelAllocations allocate liveVregs liveVregs._unary
  rw [liveWalk_by_fuel]
  decide +kernel

theorem freeing_supported : Supported freeing :=
  ⟨by decide +kernel, by decide +kernel, by rw [freeing_allocated]; decide +kernel, by decide +kernel⟩

theorem built_supported : Supported built :=
  ⟨by decide +kernel, by decide +kernel, by rw [built_allocated]; decide +kernel, by decide +kernel⟩

theorem freeing_means {b : Behaviour} (h : (meaning 8 freeing helperLaunch).Behaves (FairStack freeing helperLaunch) b) :
    b = .stops [] (.returned (some 5290)) :=
  flat_behaves (room := 2100) (n := 70) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem built_means {b : Behaviour} (h : (meaning 8 built helperLaunch).Behaves (FairStack built helperLaunch) b) :
    b = .stops [] (.returned (some 240207)) :=
  flat_behaves (room := 2100) (n := 70) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem freeing_runs : endingOf (bentCode entryOps id freeing freeingAllocations) freeing helperLaunch = some (.returned (some 5290)) := by
  decide +kernel

theorem built_runs : endingOf (bentCode entryOps id built builtAllocations) built helperLaunch = some (.returned (some 240207)) := by
  decide +kernel

def forgetsOneSave (h : Helpers) : Helpers := { h with slow := h.slow.filter fun op => op != .push 6 && op != .pop 6 }

def restoresInSavedOrder (h : Helpers) : Helpers :=
  { h with slow := h.slow.take 10 ++ savedAroundRc.map .pop ++ [.pop 7, .ret] }

def freeOther : Op → Op
  | .mov 7 _ => .mov 7 6
  | op => op

def freesOtherObject (h : Helpers) : Helpers := { h with rc := fun dec r => (h.rc dec r).map freeOther }

def swapTwoFields : Op → Op
  | .low32 2 7 => .low32 6 7
  | .low32 6 7 => .low32 2 7
  | .shiftRight 2 n => .shiftRight 6 n
  | .shiftRight 6 n => .shiftRight 2 n
  | .lowByte 6 6 => .lowByte 2 2
  | op => op

def swapsTwoFields (h : Helpers) : Helpers := { h with ctor := h.ctor.map swapTwoFields }

def flipTagTest : Op → Op
  | .callRc unlessTagged dec r => .callRc (!unlessTagged) dec r
  | op => op

theorem Quiet.map {ops : List Op} (h : Quiet ops) {f : Op → Op} (same : ∀ op, (f op).returns = op.returns) : Quiet (ops.map f) := by
  intro op mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact (same o).trans (h o inside)

theorem freeOther_returns (op : Op) : (freeOther op).returns = op.returns := by unfold freeOther; split <;> rfl
theorem swapTwoFields_returns (op : Op) : (swapTwoFields op).returns = op.returns := by unfold swapTwoFields; split <;> rfl

theorem helper_that_forgets_one_save_refused : ¬ CallsPreserved 8 (bent entryOps id (forgetsOneSave ∘ martelHelpers)) :=
  refutesAt freeing_supported helperLaunch_good freeing_allocated freeing_means
    (one_call_when 8 (by decide) (rcOps_quiet exampleStubs) (ctorOps_quiet exampleStubs) (by decide +kernel)) (by decide +kernel)

theorem helper_restoring_in_wrong_order_refused : ¬ CallsPreserved 8 (bent entryOps id (restoresInSavedOrder ∘ martelHelpers)) :=
  refutesAt freeing_supported helperLaunch_good freeing_allocated freeing_means
    (one_call_when 9 (by decide) (rcOps_quiet exampleStubs) (ctorOps_quiet exampleStubs) (by decide +kernel)) (by decide +kernel)

theorem helper_freeing_wrong_object_refused : ¬ CallsPreserved 8 (bent entryOps id (freesOtherObject ∘ martelHelpers)) :=
  refutesAt freeing_supported helperLaunch_good freeing_allocated freeing_means
    (one_call_when 9 (by decide) (fun dec r => (rcOps_quiet exampleStubs dec r).map freeOther_returns) (ctorOps_quiet exampleStubs)
      (by decide +kernel)) (by decide +kernel)

theorem constructor_helper_swapping_fields_refused : ¬ CallsPreserved 8 (bent entryOps id (swapsTwoFields ∘ martelHelpers)) :=
  refutesAt built_supported helperLaunch_good built_allocated built_means
    (one_call_when 9 (by decide) (rcOps_quiet exampleStubs) ((ctorOps_quiet exampleStubs).map swapTwoFields_returns)
      (by decide +kernel)) (by decide +kernel)

theorem flipped_tag_test_refused : ¬ CallsPreserved 8 (bent entryOps (everyOp flipTagTest)) :=
  refutesAt freeing_supported helperLaunch_good freeing_allocated freeing_means (martelHelpers_one_call freeing.rc) (by decide +kernel)

def someRegisters : UInt64 := 0x102020002

def helperBytes (m : AsmM Unit) : Option (Array UInt8 × List (Nat × UInt32) × Array (Option Nat)) :=
  match m (Asm.new rtLabelCount 4) with
  | .ok _ a => some (a.code.data, a.fixups.toList.map fun f => (f.pos, f.val), a.rtLabels)
  | .error .. => none

theorem HelpersEmitted.bytes {stubs : RtStubs} {used : UInt64} {blocks : List (Nat × List Op)} (h : HelpersEmitted stubs used blocks) :
    helperBytes (emitRtStubs stubs used) = helperBytes (emitBlocks blocks) := by
  obtain ⟨after, model, real, listed, code, fixups, _, labels⟩ := h (Asm.new rtLabelCount 4) (by decide +kernel)
  simp only [helperBytes, real, listed, code, fixups, labels]

theorem martel_helper_bytes : helperBytes (emitRtStubs exampleStubs someRegisters) =
    helperBytes (emitBlocks (helperBlocks (martelHelpers (some exampleStubs)) someRegisters)) := by decide +kernel

theorem wrong_helpers_contradict_emission : ∀ bad ∈ [forgetsOneSave, restoresInSavedOrder, freesOtherObject, swapsTwoFields],
    ¬ HelpersEmitted exampleStubs someRegisters (helperBlocks (bad (martelHelpers (some exampleStubs))) someRegisters) := by
  intro bad mem h
  have same := h.bytes
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact absurd same (by decide +kernel)

def fullCount (args : UInt8) : Program := withHelperFunctions #[
  .leaBss ⟨3⟩ 64, .leaBss ⟨9⟩ 0, .storeImm .i64 ⟨9⟩ VReg.none 1 0 1, .storeImm .u32 ⟨3⟩ VReg.none 1 0 (-1), .constI64 ⟨8⟩ 1,
  .call VReg.none .gpr 1 0 args, .load ⟨4⟩ .u32 { base := ⟨3⟩, disp := 4 }, .ret (some (⟨4⟩, .gpr))]

def fullCountAllocations : Allocations :=
  aset (withHelperAllocations []) 0 { located [7, 6, 1, 3, 1, 16, 16, 16, 6, 1, 16, 16] 0 with usedCalleeGprs := #[3] }

theorem full_count_helper_differs_from_function :
    endingOf (bentCode entryOps id (fullCount 1) fullCountAllocations) (fullCount 1) helperLaunch = some (.returned (some 0)) ∧
      endingOf (bentCode entryOps id (fullCount 2) fullCountAllocations) (fullCount 2) helperLaunch = some (.returned (some 1)) := by
  decide +kernel

def taggedNumber : Program := withHelperFunctions #[
  .leaBss ⟨9⟩ 0, .storeImm .i64 ⟨9⟩ VReg.none 1 0 1, .leaBss ⟨3⟩ 65, .storeImm .u32 ⟨3⟩ VReg.none 1 0 (-1),
  .call VReg.none .vec 1 0 1, .ret (some (⟨0⟩, .gpr))]

theorem only_an_object_has_a_full_count :
    (meaning 8 taggedNumber helperLaunch).follow wideChoice 400 ((meaning 8 taggedNumber helperLaunch).start wideChoice) =
        some (.returned (some 2)) ∧
      (meaning 8 (fullCount 1) helperLaunch).follow wideChoice 400 ((meaning 8 (fullCount 1) helperLaunch).start wideChoice) =
        some (.stuck .badOperand) := by
  decide +kernel

end Martel.Semantics
