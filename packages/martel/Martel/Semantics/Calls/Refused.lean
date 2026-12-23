import Martel.Semantics.Calls.Runs

namespace Martel.Semantics

open Martel.Ir

def heldAt (words : ReturnWords) (block : Spot) (ops : List Op) : Bool :=
  (List.range ops.length).all fun i =>
    !((ops[i]?.map Op.returns).getD false) || decide (words.place (words.word ⟨block, i + 1⟩) = some ⟨block, i + 1⟩)

theorem heldAt_get {words : ReturnWords} {block : Spot} {ops : List Op} (h : heldAt words block ops = true) {i : Nat} {op : Op} (e : ops[i]? = some op)
    (returns : op.returns = true) : words.place (words.word ⟨block, i + 1⟩) = some ⟨block, i + 1⟩ := by
  have lt : i < ops.length := (List.getElem?_eq_some_iff.mp e).1
  have one := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simp only [e, Option.map_some, Option.getD_some, returns, Bool.not_true, Bool.false_or, decide_eq_true_eq] at one
  exact one

def allHeld (words : ReturnWords) (p : Program) (code : Code) (main : FnId) : Bool :=
  heldAt words .start [.call main] && heldAt words .slow code.helpers.slow && (List.range p.funcs.size).all fun f =>
    heldAt words (.entry f.toUInt32) (code.entry f.toUInt32) && (List.range (p.func f.toUInt32).insts.size).all fun pc =>
      heldAt words (.site f.toUInt32 pc) (code.ops main (.site f.toUInt32 pc))

def bent (entry : IrFunc → Allocation → List Op) (site : List Op → List Op)
    (helpers : Option RtStubs → Helpers := martelHelpers) (p : Program) : Option Code :=
  some (assemble p (martelAllocations p) entry (fun func a pc => (siteOps p.rc func a pc).map fun (ops, next) => (site ops, next)) helpers)

theorem siteOps_past (rc : Option RtStubs) (func : IrFunc) (a : Allocation) {pc : Nat} (h : func.insts.size ≤ pc) :
    siteOps rc func a pc = none := by
  unfold siteOps arrGetD
  rw [dite_eq_right (Nat.not_lt.mpr h)]

theorem bent_distinct {words : ReturnWords} {p : Program} {main : FnId} {entry : IrFunc → Allocation → List Op}
    {site : List Op → List Op} {helpers : Option RtStubs → Helpers} {code : Code}
    (e : bent entry site helpers p = some code) (one : (helpers p.rc).OneCall) (outside : (entry {} default).all (!·.returns) = true)
    (held : allHeld words p code main = true) : words.Distinct code main := by
  cases e
  simp only [allHeld, Bool.and_eq_true] at held
  intro block i op at_ returns
  cases block with
  | start => exact heldAt_get held.1.1 at_ returns
  | slow => exact heldAt_get held.1.2 at_ returns
  | rc dec r => exact absurd ((one.rc dec r).below 0 i op at_ returns) (Nat.not_lt_zero _)
  | ctor => exact absurd (one.ctor.below 0 i op at_ returns) (Nat.not_lt_zero _)
  | entry f =>
    by_cases known : f.toNat < p.funcs.size
    · have one := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp held.2 f.toNat (List.mem_range.mpr known)).1
      rw [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one
      exact heldAt_get one at_ returns
    · have empty : p.func f = {} := by unfold Program.func arrGetD; rw [dite_eq_right known]
      have none' : arrGetD (martelAllocations p) f.toNat default = default := by
        unfold arrGetD martelAllocations; rw [dite_eq_right (by simpa using known)]
      have here : (entry {} default)[i]? = some op := by
        have at_ : (entry (p.func f) (arrGetD (martelAllocations p) f.toNat default))[i]? = some op := at_
        rwa [empty, none'] at at_
      have one := List.all_eq_true.mp outside op (List.mem_of_getElem? here)
      rw [returns] at one; cases one
  | site f pc =>
    by_cases inside : pc < (p.func f).insts.size
    · have known : f.toNat < p.funcs.size := by
        apply Classical.byContradiction; intro no
        unfold Program.func arrGetD at inside
        rw [dite_eq_right no] at inside
        exact Nat.not_lt_zero _ inside
      have one := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp held.2 f.toNat (List.mem_range.mpr known)).2
      rw [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one
      exact heldAt_get (List.all_eq_true.mp one pc (List.mem_range.mpr inside)) at_ returns
    · have none' : siteOps p.rc (p.func f) (arrGetD (martelAllocations p) f.toNat default) pc = none :=
        siteOps_past _ _ _ (Nat.not_lt.mp inside)
      simp [Code.ops, assemble, none'] at at_

theorem shows_exactly {b : Behaviour} {w : Word} (h : b.Shows (.stops [] (.returned (some w)))) : b = .stops [] (.returned (some w)) := by
  cases b with
  | runs _ => exact h.elim
  | stops events outcome =>
    cases events with
    | cons _ _ => exact h.1.elim
    | nil =>
      have same : outcome = .returned (some w) := by
        have h := h.2
        unfold SameOutcome at h
        split at h
        · exact nomatch ‹Outcome.returned (some w) = Outcome.returned none›
        · exact h
      rw [same]

theorem refuted {align : Nat} {compile : Program → Option Code} {p : Program} {code : Code} {words : ReturnWords} {l : Launch} {w : Word}
    (supported : Supported p) (good : GoodLaunch l) (e : compile p = some code) (distinct : words.Distinct code l.main)
    (means : ∀ b, (meaning align p l).Behaves (FairStack p l) b → b = .stops [] (.returned (some w)))
    {b : Behaviour} (runs : (machine p code words l).Behaves (fun _ => True) b) (wrong : b ≠ .stops [] (.returned (some w))) :
    ¬ CallsPreserved align compile := by
  intro holds
  have ⟨code', e', _, all⟩ := holds p supported
  cases e.symm.trans e'
  rcases all words l distinct good b runs with ⟨b', m, shows_⟩ | ⟨before, why, m, _⟩
  · cases means b' m
    exact wrong (shows_exactly shows_)
  · cases means _ m

def exampleProgram (funcs : Array IrFunc) : Program where
  funcs
  labels := funcs.map labelTable
  rc := none
  functionAddress f := 0x400000 + f.toUInt64
  functionAt w := if 0x400000 ≤ w && w < 0x400010 then some (w - 0x400000).toUInt32 else none
  rodataBase := 0
  bssBase := 0
  float := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => false, fun _ => 0⟩

def exampleLaunch : Launch where
  memory :=
    { regions := #[⟨65536, 41 * 4096, true, .replicate 41 ByteArray.empty⟩], stackLow := 65536, stackHigh := 65536 + 41 * 4096, frames := [] }
  main := 0
  args := #[2, 9, 0]
  stackTop := 65536 + 40 * 4096 + 256

def exampleChoice : Choice :=
  { junk := { gpr := .ofFn fun i => 0xbad00 + i.val.toUInt64, vec := .replicate 32 default, mask := .replicate 8 0, slot := fun _ => 0 }
    stack := fun _ _ => none, stale := fun _ => 0 }

theorem exampleLaunch_good : GoodLaunch exampleLaunch where
  arguments := by decide
  low := by decide
  top := by decide
  frames := by intro _ mem; cases mem
  stack := ⟨0, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, fun j h ne => absurd (Nat.lt_one_iff.mp h) ne⟩

def argList (vs : List UInt32) : CallArgs := (vs.map fun v => (⟨v⟩, .gpr)).toArray

def paramList (n : Nat) : Array (VReg × Ty) := ((List.range n).map fun i => (⟨i.toUInt32⟩, .i64)).toArray

def seventh : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [0, 1, 2, 0, 1, 2, 3]
    insts := #[.constI64 ⟨3⟩ 30, .call ⟨4⟩ .gpr 1 0 7, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 7, retTy := .i64, vregClasses := .replicate 9 .gpr
    insts := #[.ibinImm ⟨7⟩ .mul ⟨6⟩ 10, .ibin ⟨8⟩ .sub ⟨7⟩ ⟨0⟩, .ret (some (⟨8⟩, .gpr))] }]

def kept : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [1, 0]
    insts := #[.call ⟨3⟩ .gpr 1 0 2, .ibin ⟨4⟩ .sub ⟨3⟩ ⟨0⟩, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [0]
    insts := #[.call ⟨2⟩ .gpr 2 0 1, .ibin ⟨3⟩ .sub ⟨2⟩ ⟨0⟩, .ibin ⟨4⟩ .sub ⟨3⟩ ⟨1⟩, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 1, retTy := .i64, vregClasses := .replicate 2 .gpr
    insts := #[.ibinImm ⟨1⟩ .mul ⟨0⟩ 10, .ret (some (⟨1⟩, .gpr))] }]

def closure : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 6 .gpr
    callArgs := argList [1, 0]
    insts := #[.leaFunc ⟨3⟩ 1, .indirectCall ⟨4⟩ .gpr ⟨3⟩ 0 2, .ibin ⟨5⟩ .sub ⟨4⟩ ⟨0⟩, .ret (some (⟨5⟩, .gpr))] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 3 .gpr
    callArgs := argList [0, 1, 2, 1]
    insts := #[.call ⟨2⟩ .gpr 2 0 2, .tailCall 2 2 2] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 4 .gpr
    insts := #[.ibinImm ⟨2⟩ .mul ⟨0⟩ 10, .ibin ⟨3⟩ .sub ⟨2⟩ ⟨1⟩, .ret (some (⟨3⟩, .gpr))] }]

def crossed : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 4 .gpr
    callArgs := argList [1, 0]
    insts := #[.call ⟨3⟩ .gpr 1 0 2, .ret (some (⟨3⟩, .gpr))] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 4 .gpr
    insts := #[.ibinImm ⟨2⟩ .mul ⟨0⟩ 10, .ibin ⟨3⟩ .sub ⟨2⟩ ⟨1⟩, .ret (some (⟨3⟩, .gpr))] }]

theorem seventh_supported : Supported seventh := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
theorem kept_supported : Supported kept := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
theorem closure_supported : Supported closure := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem crossed_supported : Supported crossed := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem rooms {p : Program} {room : Nat} (h : (List.range p.funcs.size).all (fun f => frameRoom p f.toUInt32 ≤ room) = true) :
    ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room := by
  intro f known
  have one := of_decide_eq_true (List.all_eq_true.mp h f.toNat (List.mem_range.mpr known))
  rwa [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one

theorem seventh_means {b : Behaviour} (h : (meaning 8 seventh exampleLaunch).Behaves (FairStack seventh exampleLaunch) b) :
    b = .stops [] (.returned (some 298)) :=
  flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem kept_means {b : Behaviour} (h : (meaning 8 kept exampleLaunch).Behaves (FairStack kept exampleLaunch) b) :
    b = .stops [] (.returned (some 77)) :=
  flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem closure_means {b : Behaviour} (h : (meaning 8 closure exampleLaunch).Behaves (FairStack closure exampleLaunch) b) :
    b = .stops [] (.returned (some 876)) :=
  flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem crossed_means {b : Behaviour} (h : (meaning 8 crossed exampleLaunch).Behaves (FairStack crossed exampleLaunch) b) :
    b = .stops [] (.returned (some 88)) :=
  flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

deriving instance DecidableEq for Loc, Allocation

def handWritten (locs : List UInt8) (usedCalleeGprs : Array UInt8) (frameBytes : Nat) : Allocation :=
  { locs := (locs.map .reg).toArray, usedCalleeGprs, frameBytes, hasVecSpill := false, maxLbl := 0, gprSlots := 0, vecSpillBytes := 0 }

def seventhAllocations : Allocations :=
  #[handWritten [7, 6, 9, 1, 1] #[] 0, handWritten [3, 6, 1, 7, 8, 9, 10, 12, 12] #[3, 12] 0]

def keptAllocations : Allocations :=
  #[handWritten [3, 6, 1, 7, 7] #[3] 0, handWritten [3, 5, 1, 1, 1] #[3, 5] 0, handWritten [7, 1] #[] 0]

def closureAllocations : Allocations :=
  #[handWritten [3, 6, 1, 7, 1, 1] #[3] 0, handWritten [7, 3, 1] #[3] 0, handWritten [7, 6, 1, 1] #[] 0]

def crossedAllocations : Allocations := #[handWritten [7, 6, 1, 8] #[] 0, handWritten [7, 6, 1, 1] #[] 0]

def lowBitsAllocations : Allocations := #[handWritten [7, 6, 1, 8, 8] #[] 16]

theorem seventh_allocated : martelAllocations seventh = seventhAllocations := by decide +kernel
theorem kept_allocated : martelAllocations kept = keptAllocations := by decide +kernel
theorem closure_allocated : martelAllocations closure = closureAllocations := by decide +kernel
theorem crossed_allocated : martelAllocations crossed = crossedAllocations := by decide +kernel

def bentCode (entry : IrFunc → Allocation → List Op) (site : List Op → List Op) (p : Program) (allocations : Allocations)
    (helpers : Option RtStubs → Helpers := martelHelpers) : Code :=
  assemble p allocations entry (fun func a pc => (siteOps p.rc func a pc).map fun (ops, next) => (site ops, next)) helpers

def endingOf (code : Code) (p : Program) (l : Launch) : Option Outcome :=
  let sys := machine p code placeWords l
  sys.follow exampleChoice 400 (sys.start exampleChoice)

def goesWrong (entry : IrFunc → Allocation → List Op) (site : List Op → List Op) (p : Program)
    (allocations : Allocations) (w : Word) (l : Launch := exampleLaunch) (helpers : Option RtStubs → Helpers := martelHelpers) : Bool :=
  let code := bentCode entry site p allocations helpers
  (entry {} default).all (!·.returns) && allHeld placeWords p code l.main &&
    match endingOf code p l with
    | some outcome => decide (outcome ≠ .returned (some w))
    | none => false

theorem refutesAt {align : Nat} {p : Program} {w : Word} {allocations : Allocations} {l : Launch} (supported : Supported p)
    (good : GoodLaunch l) (allocated : martelAllocations p = allocations)
    (means : ∀ {b}, (meaning align p l).Behaves (FairStack p l) b → b = .stops [] (.returned (some w)))
    {entry : IrFunc → Allocation → List Op} {site : List Op → List Op} {helpers : Option RtStubs → Helpers}
    (one : (helpers p.rc).OneCall) (h : goesWrong entry site p allocations w l helpers = true) :
    ¬ CallsPreserved align (bent entry site helpers) := by
  subst allocated
  simp only [goesWrong, Bool.and_eq_true] at h
  have ⟨⟨outside, held⟩, ends⟩ := h
  cases e : endingOf (bentCode entry site p (martelAllocations p) helpers) p l with
  | none => rw [e] at ends; cases ends
  | some outcome =>
    rw [e] at ends
    refine refuted supported good (code := bentCode entry site p (martelAllocations p) helpers) rfl
      (bent_distinct (entry := entry) (site := site) (helpers := helpers) rfl one outside held) (fun _ => means)
      (System.follow_behaves (c := exampleChoice) trivial 400 e) ?_
    intro same
    cases same
    exact of_decide_eq_true ends rfl

theorem refutes {align : Nat} {p : Program} {w : Word} {allocations : Allocations} (supported : Supported p)
    (allocated : martelAllocations p = allocations)
    (means : ∀ {b}, (meaning align p exampleLaunch).Behaves (FairStack p exampleLaunch) b → b = .stops [] (.returned (some w)))
    {entry : IrFunc → Allocation → List Op} {site : List Op → List Op} (h : goesWrong entry site p allocations w = true) :
    ¬ CallsPreserved align (bent entry site) :=
  refutesAt supported exampleLaunch_good allocated means (martelHelpers_one_call p.rc) h

def everyOp (f : Op → Op) (ops : List Op) : List Op := ops.map f

def swapFirstTwo : Op → Op
  | .mov 7 r => .mov 6 r
  | .mov 6 r => .mov 7 r
  | op => op

def dropSaves (func : IrFunc) (a : Allocation) : List Op := entryOps func { a with usedCalleeGprs := #[] }

def dropRestores (ops : List Op) : List Op :=
  let framed := ops.any fun | .lea 4 5 _ => true | _ => false
  (ops.filter fun | .pop r => framed && r == 5 | _ => true).map fun | .lea 4 5 _ => .lea 4 5 0 | op => op

def loseStackArguments (ops : List Op) : List Op :=
  if ops.any (fun | .grow _ => true | _ => false) then ops.filter fun | .store .. => false | _ => true else ops

def writeOverReturn (func : IrFunc) (a : Allocation) : List Op :=
  entryOps func a ++ if a.needsFp func then [.store 5 8 7] else []

def resultInRcx : Op → Op
  | .mov 0 r => .mov 1 r
  | op => op

def keepArguments (ops : List Op) : List Op :=
  if ops.any Op.returns then ops.filter fun | .shrink _ => false | _ => true else ops

def restoreInWrongOrder : Op → Op
  | .pop 3 => .pop 5
  | .pop 5 => .pop 3
  | op => op

def hugeFrame (func : IrFunc) (a : Allocation) : List Op := entryOps func a ++ [.grow 0x100000]

def tailKeepsFrame (ops : List Op) : List Op :=
  if ops.any (fun | .jump _ => true | _ => false) then ops.filter fun | .pop _ | .shrink _ | .lea .. => false | _ => true else ops

def closureInWrongRegister : Op → Op
  | .callAt _ => .callAt 10
  | op => op

def stackArgumentOffByOne (func : IrFunc) (a : Allocation) : List Op :=
  (entryOps func a).map fun | .load r 5 off => .load r 5 (off + 8) | op => op

def movesInOrder (ops : List Op) : List Op :=
  if ops.any Op.returns then
    let kept := ops.findSome? fun | .mov 0 r => some r | _ => none
    ops.filterMap fun
      | .mov 0 _ => none
      | .mov d 0 => some (.mov d (kept.getD 0))
      | op => some op
  else ops

theorem swapped_arguments_refused : ¬ CallsPreserved 8 (bent entryOps (everyOp swapFirstTwo)) :=
  refutes crossed_supported crossed_allocated crossed_means (by decide +kernel)

theorem clobbered_saved_register_refused : ¬ CallsPreserved 8 (bent dropSaves dropRestores) :=
  refutes kept_supported kept_allocated kept_means (by decide +kernel)

theorem lost_stack_argument_refused : ¬ CallsPreserved 8 (bent entryOps loseStackArguments) :=
  refutes seventh_supported seventh_allocated seventh_means (by decide +kernel)

theorem overwritten_return_address_refused : ¬ CallsPreserved 8 (bent writeOverReturn id) :=
  refutes seventh_supported seventh_allocated seventh_means (by decide +kernel)

theorem result_in_wrong_register_refused : ¬ CallsPreserved 8 (bent entryOps (everyOp resultInRcx)) :=
  refutes crossed_supported crossed_allocated crossed_means (by decide +kernel)

theorem arguments_left_on_stack_refused : ¬ CallsPreserved 8 (bent entryOps keepArguments) :=
  refutes seventh_supported seventh_allocated seventh_means (by decide +kernel)

theorem restore_order_refused : ¬ CallsPreserved 8 (bent entryOps (everyOp restoreInWrongOrder)) :=
  refutes kept_supported kept_allocated kept_means (by decide +kernel)

theorem huge_frame_refused : ¬ CallsPreserved 8 (bent hugeFrame id) :=
  refutes crossed_supported crossed_allocated crossed_means (by decide +kernel)

theorem stack_argument_off_by_one_refused : ¬ CallsPreserved 8 (bent stackArgumentOffByOne id) :=
  refutes seventh_supported seventh_allocated seventh_means (by decide +kernel)

theorem tail_call_keeping_frame_refused : ¬ CallsPreserved 8 (bent entryOps tailKeepsFrame) :=
  refutes closure_supported closure_allocated closure_means (by decide +kernel)

theorem closure_in_wrong_register_refused : ¬ CallsPreserved 8 (bent entryOps (everyOp closureInWrongRegister)) :=
  refutes closure_supported closure_allocated closure_means (by decide +kernel)

theorem moves_in_order_refused : ¬ CallsPreserved 8 (bent entryOps movesInOrder) :=
  refutes crossed_supported crossed_allocated crossed_means (by decide +kernel)

theorem refusing_everything_refused : ¬ CallsPreserved 8 (fun _ => none) := by
  intro holds
  have ⟨_, e, _⟩ := holds crossed crossed_supported
  cases e

def jumpsToItself (p : Program) : Code :=
  { allocations := martelAllocations p, entry := fun f => [.jump f], site := fun _ _ => none, helpers := martelHelpers none }

theorem jump_stays {p : Program} {s : Mach} (known : 0 < p.funcs.size) (here : s.place = ⟨.entry 0, 0⟩) :
    (machine p (jumpsToItself p) placeWords exampleLaunch).step exampleChoice s = .next s := by
  obtain ⟨gpr, vec, mask, memory, place⟩ := s
  cases here
  exact ite_eq_left (show (0 : FnId).toNat < p.funcs.size from known)

def entersItself (p : Program) : Bool :=
  let sys := machine p (jumpsToItself p) placeWords exampleLaunch
  match sys.start exampleChoice with
  | .next s => match sys.step exampleChoice s with
    | .next t => decide (t.place = ⟨.entry 0, 0⟩)
    | _ => false
  | _ => false

theorem jumps_forever {p : Program} (known : 0 < p.funcs.size) (enters : entersItself p = true) :
    (machine p (jumpsToItself p) placeWords exampleLaunch).Behaves (fun _ => True) (.runs fun _ => none) := by
  unfold entersItself at enters
  dsimp only at enters
  split at enters
  next s first =>
    split at enters
    next t second =>
      have stays := jump_stays known (of_decide_eq_true enters)
      exact .runs (c := exampleChoice) (fun n => if n = 0 then s else t) _ trivial first fun n => by
        cases n with
        | zero => exact .silent trivial second
        | succ n => exact .silent trivial stays
    · cases enters
  · cases enters

theorem jumps_distinct {p : Program} : placeWords.Distinct (jumpsToItself p) 0 := by
  intro block i op at_ returns
  cases block with
  | start => exact heldAt_get (words := placeWords) (ops := [.call 0]) (by decide +kernel) at_ returns
  | entry f =>
    cases i with
    | zero => cases at_; cases returns
    | succ _ => cases at_
  | site _ _ => cases at_
  | rc _ _ => cases at_
  | slow => cases at_
  | ctor => cases at_

theorem never_returning_refused : ¬ CallsPreserved 8 (fun p => some (jumpsToItself p)) :=
  refuted crossed_supported exampleLaunch_good rfl jumps_distinct (fun _ => crossed_means)
    (jumps_forever (by decide) (by decide +kernel)) nofun

theorem crowded : ∀ (n : Nat) (f : Nat → Nat), (∀ i, i ≤ n → f i < n) →
    (∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) → False
  | 0, f, small, _ => Nat.not_lt_zero _ (small 0 (Nat.le_refl 0))
  | n + 1, f, small, inj => by
    have first : ∀ i, i ≤ n → f (i + 1) = n → f 0 ≠ n := fun i le e z =>
      absurd (inj 0 (i + 1) (by omega) (by omega) (z.trans e.symm)) (by omega)
    refine crowded n (fun i => if f (i + 1) = n then f 0 else f (i + 1)) (fun i le => ?_) fun i j hi hj e => ?_
    · have a := small 0 (by omega)
      have b := small (i + 1) (by omega)
      have c := first i le
      split
      next h => have := c h; omega
      next h => omega
    · split at e <;> split at e
      next a b => have := inj (i + 1) (j + 1) (by omega) (by omega) (a.trans b.symm); omega
      next => have := inj 0 (j + 1) (by omega) (by omega) e; omega
      next => have := inj (i + 1) 0 (by omega) (by omega) e; omega
      next => have := inj (i + 1) (j + 1) (by omega) (by omega) e; omega

def tooManyCalls : List Op := .replicate (2 ^ 64 + 1) (.call 0)

def loopsForever (p : Program) : Code :=
  { allocations := martelAllocations p, entry := fun f => .jump f :: tooManyCalls, site := fun _ _ => none, helpers := martelHelpers none }

theorem loopsForever_never_distinct (words : ReturnWords) (p : Program) (main : FnId) : ¬ words.Distinct (loopsForever p) main := by
  intro distinct
  have back : ∀ i, i ≤ 2 ^ 64 → words.place (words.word ⟨.entry 0, i + 2⟩) = some ⟨.entry 0, i + 2⟩ := fun i le =>
    distinct (.entry 0) (i + 1) (.call 0)
      (by
        show (Op.jump 0 :: tooManyCalls)[i + 1]? = _
        rw [List.getElem?_cons_succ, tooManyCalls, List.getElem?_replicate, ite_eq_left (by omega)]) rfl
  refine crowded (2 ^ 64) (fun i => (words.word ⟨.entry 0, i + 2⟩).toNat) (fun i _ => UInt64.toNat_lt _) fun i j hi hj e => ?_
  have same := back i hi
  rw [UInt64.toNat_inj.mp e, back j hj] at same
  injection same with same
  injection same with _ same
  omega

theorem looping_with_too_many_calls_refused : ¬ CallsPreserved 8 (fun p => some (loopsForever p)) := by
  intro holds
  obtain ⟨_, e, distinct, _⟩ := holds crossed crossed_supported
  cases e
  obtain ⟨words, distinct⟩ := distinct 0
  exact loopsForever_never_distinct words crossed 0 distinct

def stackLowBits (mask : UInt32) : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 5 .gpr, stackBytes := 8
    insts := #[.stackAddr ⟨3⟩ 0, .ibinImm ⟨4⟩ .and ⟨3⟩ ⟨mask⟩, .ret (some (⟨4⟩, .gpr))] }]

theorem low_bits_zero {base k : Nat} (h : base % 2 ^ k = 0) (small : k ≤ 32) : base.toUInt64 &&& (2 ^ k - 1 : Nat).toUInt64 = 0 := by
  apply UInt64.toNat_inj.mp
  have lt : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) small
  have _pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have dvd : 2 ^ k ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  rw [UInt64.toNat_and]
  show base % 2 ^ 64 &&& (2 ^ k - 1) % 2 ^ 64 = 0
  rw [Nat.mod_eq_of_lt (a := 2 ^ k - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ dvd, h]

theorem stackLowBits_means {align : Nat} {mask : UInt32} (zero : ∀ base : Nat, base % align = 0 → base.toUInt64 &&& immWord ⟨mask⟩ = 0)
    (room : frameRoom (stackLowBits mask) 0 = 1048) {b : Behaviour}
    (h : (meaning align (stackLowBits mask) exampleLaunch).Behaves (FairStack (stackLowBits mask) exampleLaunch) b) :
    b = .stops [] (.returned (some 0)) := by
  have ⟨last, e, same⟩ := System.behaves_endsIn (allowed := (· = .returned (some 0))) (n := 3) (fun c fair => by
    show System.EndsIn _ _ _ 3 (enterAligned align (stackLowBits mask) c exampleLaunch.memory 0 exampleLaunch.stackTop [] #[2, 9, 0])
    unfold enterAligned
    rw [ite_eq_left (by exact Nat.one_pos), ite_eq_right (by exact Nat.lt_irrefl 3)]
    cases e : c.stack exampleLaunch.stackTop 0 with
    | none =>
      have full := fair.full _ _ e
      rw [room] at full
      exact absurd full (by decide)
    | some base =>
      dsimp only
      split
      next fits =>
        simp only [Bool.and_eq_true, beq_iff_eq] at fits
        have regs : Virtual.enter ((stackLowBits mask).func 0) #[2, 9, 0] =
          .ok #[some (.word 2), some (.word 9), some (.word 0), none, none] := rfl
        rw [regs]
        dsimp only
        generalize Memory.openFrame _ _ _ _ = m
        intro _ _ _ _ _ _
        show Outcome.returned (some (base.toUInt64 &&& immWord ⟨mask⟩)) = .returned (some 0)
        rw [zero base fits.1.1.1]
      · trivial) h
  rw [e, same]

theorem lowBits8_supported : Supported (stackLowBits 7) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
theorem lowBits16_supported : Supported (stackLowBits 15) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

def misalignFrame (func : IrFunc) (a : Allocation) : List Op := entryOps func { a with frameBytes := a.frameBytes + 4 }

def misalignReturn : Op → Op
  | .shrink n => .shrink (n + 4)
  | op => op

theorem misaligned_stack_refused : ¬ CallsPreserved 8 (bent misalignFrame (everyOp misalignReturn)) :=
  refutes lowBits8_supported (allocations := lowBitsAllocations) (by decide +kernel)
    (stackLowBits_means (mask := 7) (fun _ h => low_bits_zero (k := 3) h (by decide)) (by decide +kernel)) (by decide +kernel)

theorem martelCalls_bent : bent entryOps id = martelCalls := by
  funext p
  show some (assemble _ _ _ (fun func a pc => (siteOps p.rc func a pc).map fun (ops, next) => (id ops, next)) _) = _
  simp only [id_eq, Option.map_id']
  rfl

theorem martel_refused_at_sixteen : ¬ CallsPreserved 16 martelCalls :=
  martelCalls_bent ▸ refutes lowBits16_supported (allocations := lowBitsAllocations) (by decide +kernel)
    (stackLowBits_means (mask := 15) (fun _ h => low_bits_zero (k := 4) h (by decide)) (by decide +kernel)) (by decide +kernel)

theorem seventh_runs : (machine seventh (bentCode entryOps id seventh seventhAllocations) placeWords exampleLaunch).Behaves (fun _ => True)
    (.stops [] (.returned (some 298))) :=
  System.follow_behaves (c := exampleChoice) trivial 200 (by decide +kernel)

theorem kept_runs : (machine kept (bentCode entryOps id kept keptAllocations) placeWords exampleLaunch).Behaves (fun _ => True)
    (.stops [] (.returned (some 77))) :=
  System.follow_behaves (c := exampleChoice) trivial 200 (by decide +kernel)

theorem closure_runs : (machine closure (bentCode entryOps id closure closureAllocations) placeWords exampleLaunch).Behaves (fun _ => True)
    (.stops [] (.returned (some 876))) :=
  System.follow_behaves (c := exampleChoice) trivial 200 (by decide +kernel)

theorem crossed_runs : (machine crossed (bentCode entryOps id crossed crossedAllocations) placeWords exampleLaunch).Behaves (fun _ => True)
    (.stops [] (.returned (some 88))) :=
  System.follow_behaves (c := exampleChoice) trivial 200 (by decide +kernel)

theorem kept_words_distinct : placeWords.Distinct (bentCode entryOps id kept keptAllocations) 0 :=
  bent_distinct (p := kept) (entry := entryOps) (site := id) (helpers := martelHelpers) (kept_allocated ▸ rfl) (martelHelpers_one_call none) (by decide +kernel) (by decide +kernel)

end Martel.Semantics
