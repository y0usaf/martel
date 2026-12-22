import Martel.Semantics.Allocation
import Martel.Semantics.Endings

namespace Martel.Semantics

open Martel.Ir

def sanityProgram (funcs : Array IrFunc) : Program where
  funcs
  labels := funcs.map labelTable
  rc := none
  functionAddress _ := 0
  functionAt _ := none
  rodataBase := 0
  bssBase := 0
  float := ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => false, fun _ => 0⟩

def sanityLaunch (args : Array Word) : Launch where
  memory := { regions := #[], stackLow := 0, stackHigh := 4096, frames := [] }
  main := 0
  args
  stackTop := 4096

def sanityChoice (junk : Junk) : Choice := { junk, stack := fun _ _ => some 0, stale := fun _ => 0 }

def spillMain : IrFunc where
  params := #[(⟨0⟩, .i64)]
  retTy := .i64
  vregClasses := #[.gpr, .gpr, .gpr, .gpr]
  callArgs := #[(⟨1⟩, .gpr)]
  insts := #[.constI64 ⟨1⟩ 5, .call ⟨2⟩ .gpr 1 0 1, .ibin ⟨3⟩ .add ⟨2⟩ ⟨0⟩, .ret (some (⟨3⟩, .gpr))]

def spillDouble : IrFunc where
  params := #[(⟨0⟩, .i64)]
  retTy := .i64
  vregClasses := #[.gpr, .gpr]
  insts := #[.ibin ⟨1⟩ .add ⟨0⟩ ⟨0⟩, .ret (some (⟨1⟩, .gpr))]

def spillProgram : Program := sanityProgram #[spillMain, spillDouble]

def sanityAllocation (locs : Array Loc) (frameBytes : Nat) : Allocation :=
  { locs, usedCalleeGprs := #[], frameBytes, hasVecSpill := false, maxLbl := 0, gprSlots := frameBytes / 8, vecSpillBytes := 0 }

def spillAllocations : Allocations :=
  #[sanityAllocation #[.spill 0, .reg 1, .reg 1, .reg 1] 8, sanityAllocation #[.reg 1, .reg 1] 0]

def lostAllocations : Allocations :=
  #[sanityAllocation #[.reg 6, .reg 1, .reg 1, .reg 1] 8, sanityAllocation #[.reg 1, .reg 1] 0]

def pairProgram : Program := sanityProgram #[{
  retTy := .i64
  vregClasses := #[.gpr, .gpr, .gpr]
  insts := #[.constI64 ⟨0⟩ 1, .constI64 ⟨1⟩ 2, .ibin ⟨2⟩ .add ⟨0⟩ ⟨1⟩, .ret (some (⟨2⟩, .gpr))] }]

def sharedAllocations : Allocations := #[sanityAllocation #[.reg 1, .reg 1, .reg 1] 0]

def separateAllocations : Allocations := #[sanityAllocation #[.reg 1, .reg 6, .reg 1] 0]

theorem spill_accepted : checkProgram spillProgram spillAllocations = true := by decide +kernel

theorem lost_rejected : checkProgram spillProgram lostAllocations = false := by decide +kernel

theorem separate_accepted : checkProgram pairProgram separateAllocations = true := by decide +kernel

theorem shared_rejected : checkProgram pairProgram sharedAllocations = false := by decide +kernel

theorem vget_vset {n : Nat} (xs : Vector Word n) (i : Nat) (w : Word) (h : i < n) : vget (vset xs i w) i = w := by
  simp [vget, vset, h]

theorem arrGetD_aset {α : Type} (xs : Array α) (i : Nat) (x d : α) (h : i < xs.size) : arrGetD (aset xs i x) i d = x := by
  simp [arrGetD, aset, h]

theorem clobber_slots (pl : Placement) (junk : Junk) (f : FnId) (inst : Inst) (regs : Located) :
    (pl.clobber junk f inst regs).slots = regs.slots := by
  unfold Placement.clobber
  dsimp only
  split <;> rfl

theorem back_slots (pl : Placement) (junk : Junk) (f : FnId) (regs : Located) (g : FnId) (inst : Inst) (saved : Located) :
    ((locatedFiles pl).back junk f regs g inst saved).slots = saved.slots :=
  clobber_slots pl junk g inst saved

def spillFiles : RegFiles Located := locatedFiles ⟨spillProgram, spillAllocations⟩

def spillEnds (x : Word) (outcome : Outcome) : Prop :=
  outcome = .returned (some (10 + x)) ∨ outcome = .exhausted .stack

def SpillFrom (x : Word) (n : Nat) (f : FnId) (pc : Nat) (regs : Located) (callers : List (Frame Located)) : Prop :=
  ∀ base top, EndsIn spillProgram spillFiles (spillEnds x) n
    (.next ⟨(sanityLaunch #[x]).memory, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩)

theorem spill_ret {x : Word} {regs : Located} (sum : vget regs.gpr 1 = 10 + x) : SpillFrom x 1 0 3 regs [] := by
  intro base top c
  show spillEnds x (.returned (some (vget regs.gpr 1)))
  exact .inl (by rw [sum])

theorem spill_add {x : Word} {regs : Located} (saved : slotWord regs 0 = x) (twice : vget regs.gpr 1 = 10) :
    SpillFrom x 2 0 2 regs [] := by
  intro base top c
  refine spill_ret (regs := { spillFiles.finish c.junk 0 (.ibin ⟨3⟩ .add ⟨2⟩ ⟨0⟩) regs with gpr := vset _ 1 (vget regs.gpr 1 + slotWord regs ((0 - spillMain.slotBase) / 8)) }) ?_ base top
  rw [vget_vset _ _ _ (by decide), twice, show slotWord regs ((0 - spillMain.slotBase) / 8) = x from saved]

theorem spill_double_ret {x : Word} {regs saved : Located} {base top : Nat} (kept : slotWord saved 0 = x)
    (twice : vget regs.gpr 1 = 10) : SpillFrom x 3 1 1 regs [⟨0, 1, base, top, saved⟩] := by
  intro _ _ c
  refine spill_add (regs := { spillFiles.back c.junk 1 regs 0 (.call ⟨2⟩ .gpr 1 0 1) saved with gpr := vset _ 1 (vget regs.gpr 1) }) ?_ ?_ base top
  · exact (congrArg (arrGetD · 0 0) (back_slots ⟨spillProgram, spillAllocations⟩ c.junk 1 regs 0 (.call ⟨2⟩ .gpr 1 0 1) saved)).trans kept
  · rw [vget_vset _ _ _ (by decide), twice]

theorem spill_double {x : Word} {regs saved : Located} {base top : Nat} (kept : slotWord saved 0 = x)
    (five : vget regs.gpr 1 = 5) : SpillFrom x 4 1 0 regs [⟨0, 1, base, top, saved⟩] := by
  intro b t c
  refine spill_double_ret (regs := { spillFiles.finish c.junk 1 (.ibin ⟨1⟩ .add ⟨0⟩ ⟨0⟩) regs with gpr := vset _ 1 (vget regs.gpr 1 + vget regs.gpr 1) }) kept ?_ b t
  rw [vget_vset _ _ _ (by decide), five]
  rfl

theorem spill_call {x : Word} {regs : Located} (kept : slotWord regs 0 = x) (five : vget regs.gpr 1 = 5) :
    SpillFrom x 5 0 1 regs [] := by
  intro base top c
  refine endsIn_enterFrame (p := spillProgram) (files := spillFiles) (allowed := spillEnds x) (callee := 1) (regs := { gpr := vset _ 1 (vget regs.gpr 1), vec := _, mask := _, slots := _, entry := _ })
    rfl (by decide) (.inr rfl) fun b => ?_
  exact spill_double kept ((vget_vset _ _ _ (by decide)).trans five) b base

theorem spill_const {x : Word} {regs : Located} (kept : slotWord regs 0 = x) : SpillFrom x 6 0 0 regs [] := by
  intro base top c
  refine spill_call (regs := { spillFiles.finish c.junk 0 (.constI64 ⟨1⟩ 5) regs with gpr := vset _ 1 5 }) ?_ ?_ base top
  · exact kept
  · exact vget_vset _ _ _ (by decide)

theorem spill_enter (junk : Junk) (x : Word) : ∃ regs, spillFiles.launch junk 0 #[x] = .ok regs ∧ slotWord regs 0 = x := by
  refine ⟨_, rfl, ?_⟩
  exact arrGetD_aset _ 0 _ _ (by rw [Array.size_ofFn]; decide)

theorem spill_ends (x : Word) (c : Choice) :
    EndsIn spillProgram spillFiles (spillEnds x) 6 (launch spillProgram spillFiles c (sanityLaunch #[x])) := by
  have ⟨regs, entered, kept⟩ := spill_enter c.junk x
  unfold launch
  rw [show spillFiles.launch c.junk (sanityLaunch #[x]).main (sanityLaunch #[x]).args = .ok regs from entered]
  exact endsIn_enterFrame rfl (show 0 < 2 by decide) (.inr rfl) fun b => spill_const kept b _

theorem spill_only_returns (x : Word) (b : Behaviour)
    (h : BehavesAllocated spillProgram spillAllocations (sanityLaunch #[x]) b) :
    b = .stops [] (.returned (some (10 + x))) ∨ b = .stops [] (.exhausted .stack) := by
  have ⟨outcome, same, ends⟩ := behaves_endsIn (spill_ends x) h
  cases ends with
  | inl e => exact .inl (e ▸ same)
  | inr e => exact .inr (e ▸ same)

theorem spill_returns (x : Word) :
    BehavesAllocated spillProgram spillAllocations (sanityLaunch #[x]) (.stops [] (.returned (some (10 + x)))) := by
  let junk : Junk := ⟨.replicate 16 7, .replicate 32 default, .replicate 8 7, fun _ => 7⟩
  have ⟨w, e⟩ : ∃ w, follow spillProgram spillFiles (sanityChoice junk) 6
      (launch spillProgram spillFiles (sanityChoice junk) (sanityLaunch #[x])) = some (.returned (some w)) :=
    ⟨_, by with_unfolding_all rfl⟩
  have run := follow_behaves 6 e
  cases spill_only_returns x _ run with
  | inl same => exact same ▸ run
  | inr same => cases same

def pairLaunch : Launch := sanityLaunch #[]

theorem pair_ends (c : Choice) : EndsIn pairProgram (virtualFiles pairProgram)
    (fun o => o = .returned (some 3) ∨ o = .exhausted .stack) 4 (launch pairProgram (virtualFiles pairProgram) c pairLaunch) := by
  refine endsIn_enterFrame (regs := #[none, none, none]) rfl (by decide) (.inr rfl) fun _ => ?_
  intro _ _ _ _
  exact .inl (by decide +kernel)

theorem pair_allocated : BehavesAllocated pairProgram sharedAllocations pairLaunch (.stops [] (.returned (some 4))) :=
  follow_behaves (c := sanityChoice ⟨.replicate 16 7, .replicate 32 default, .replicate 8 7, fun _ => 7⟩) 4 (by decide +kernel)

theorem shared_breaks_conclusion : ∃ (l : Launch) (b : Behaviour), BehavesAllocated pairProgram sharedAllocations l b ∧
    ¬ (BehavesVirtually pairProgram l b ∨ GetsStuckWithin pairProgram l b) := by
  refine ⟨pairLaunch, _, pair_allocated, ?_⟩
  rintro (h | ⟨before, why, h, _⟩)
  · have ⟨_, same, ends⟩ := behaves_endsIn pair_ends h
    cases same
    revert ends
    decide +kernel
  · have ⟨_, same, ends⟩ := behaves_endsIn pair_ends h
    cases same
    cases ends <;> contradiction

theorem spill_across_call_runs : checkProgram spillProgram spillAllocations = true ∧ ∀ x : Word,
    BehavesAllocated spillProgram spillAllocations (sanityLaunch #[x]) (.stops [] (.returned (some (10 + x)))) ∧
      ∀ b, BehavesAllocated spillProgram spillAllocations (sanityLaunch #[x]) b →
        b = .stops [] (.returned (some (10 + x))) ∨ b = .stops [] (.exhausted .stack) :=
  ⟨spill_accepted, fun x => ⟨spill_returns x, spill_only_returns x⟩⟩

theorem shared_register_breaks_conclusion : checkProgram pairProgram sharedAllocations = false ∧
    ∃ (l : Launch) (b : Behaviour), BehavesAllocated pairProgram sharedAllocations l b ∧
      ¬ (BehavesVirtually pairProgram l b ∨ GetsStuckWithin pairProgram l b) :=
  ⟨shared_rejected, shared_breaks_conclusion⟩

end Martel.Semantics
