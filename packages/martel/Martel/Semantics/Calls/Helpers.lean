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

theorem freeing_allocated : martelAllocations freeing = freeingAllocations := by
  delta martelAllocations allocate liveVregs liveVregs._unary
  rw [liveWalk_by_fuel]
  decide +kernel

theorem freeing_supported : Supported freeing :=
  ⟨by decide +kernel, by decide +kernel, by rw [freeing_allocated]; decide +kernel, by decide +kernel⟩

theorem Quiet.map {ops : List Op} (h : Quiet ops) {f : Op → Op} (same : ∀ op, (f op).returns = op.returns) : Quiet (ops.map f) := by
  intro op mem
  obtain ⟨o, inside, rfl⟩ := List.mem_map.mp mem
  exact (same o).trans (h o inside)

def helperBytes (m : AsmM Unit) : Option (Array UInt8 × List (Nat × UInt32) × Array (Option Nat)) :=
  match m (Asm.new rtLabelCount 4) with
  | .ok _ a => some (a.code.data, a.fixups.toList.map fun f => (f.pos, f.val), a.rtLabels)
  | .error .. => none

theorem HelpersEmitted.bytes {stubs : RtStubs} {used : UInt64} {blocks : List (Nat × List Op)} (h : HelpersEmitted stubs used blocks) :
    helperBytes (emitRtStubs stubs used) = helperBytes (emitBlocks blocks) := by
  obtain ⟨after, model, real, listed, code, fixups, _, labels⟩ := h (Asm.new rtLabelCount 4) (by decide +kernel)
  simp only [helperBytes, real, listed, code, fixups, labels]

def fullCount (args : UInt8) : Program := withHelperFunctions #[
  .leaBss ⟨3⟩ 64, .leaBss ⟨9⟩ 0, .storeImm .i64 ⟨9⟩ VReg.none 1 0 1, .storeImm .u32 ⟨3⟩ VReg.none 1 0 (-1), .constI64 ⟨8⟩ 1,
  .call VReg.none .gpr 1 0 args, .load ⟨4⟩ .u32 { base := ⟨3⟩, disp := 4 }, .ret (some (⟨4⟩, .gpr))]

def fullCountAllocations : Allocations :=
  aset (withHelperAllocations []) 0 { located [7, 6, 1, 3, 1, 16, 16, 16, 6, 1, 16, 16] 0 with usedCalleeGprs := #[3] }

theorem full_count_helper_differs_from_function :
    endingOf (bentCode entryOps id (fullCount 1) fullCountAllocations) (fullCount 1) helperLaunch = some (.returned (some 0)) ∧
      endingOf (bentCode entryOps id (fullCount 2) fullCountAllocations) (fullCount 2) helperLaunch = some (.returned (some 1)) := by
  decide +kernel

end Martel.Semantics
