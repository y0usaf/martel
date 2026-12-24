import Martel.Semantics.Calls.OneResult
import Martel.Semantics.Calls.Runs

namespace Martel.Semantics

open Martel.Ir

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
  pages := wholePages_iff.mp (by decide +kernel)
  separate := separateRegions_iff.mp (by decide +kernel)
  stack := ⟨0, by decide, by decide, by decide, by decide, by decide +kernel, by decide +kernel, fun j h ne => absurd (Nat.lt_one_iff.mp h) ne⟩

def argList (vs : List UInt32) : CallArgs := (vs.map fun v => (⟨v⟩, .gpr)).toArray

def paramList (n : Nat) : Array (VReg × Ty) := ((List.range n).map fun i => (⟨i.toUInt32⟩, .i64)).toArray

def kept : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [1, 0]
    insts := #[.call ⟨3⟩ .gpr 1 0 2, .ibin ⟨4⟩ .sub ⟨3⟩ ⟨0⟩, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [0]
    insts := #[.call ⟨2⟩ .gpr 2 0 1, .ibin ⟨3⟩ .sub ⟨2⟩ ⟨0⟩, .ibin ⟨4⟩ .sub ⟨3⟩ ⟨1⟩, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 1, retTy := .i64, vregClasses := .replicate 2 .gpr
    insts := #[.ibinImm ⟨1⟩ .mul ⟨0⟩ 10, .ret (some (⟨1⟩, .gpr))] }]

def crossed : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 4 .gpr
    callArgs := argList [1, 0]
    insts := #[.call ⟨3⟩ .gpr 1 0 2, .ret (some (⟨3⟩, .gpr))] },
  { params := paramList 2, retTy := .i64, vregClasses := .replicate 4 .gpr
    insts := #[.ibinImm ⟨2⟩ .mul ⟨0⟩ 10, .ibin ⟨3⟩ .sub ⟨2⟩ ⟨1⟩, .ret (some (⟨3⟩, .gpr))] }]

theorem crossed_supported : Supported crossed := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem rooms {p : Program} {room : Nat} (h : (List.range p.funcs.size).all (fun f => frameRoom p f.toUInt32 ≤ room) = true) :
    ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room := by
  intro f known
  have one := of_decide_eq_true (List.all_eq_true.mp h f.toNat (List.mem_range.mpr known))
  rwa [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one

theorem crossed_means {b : Behaviour} (h : (meaning 8 crossed exampleLaunch).Behaves (FairStack crossed exampleLaunch) b) :
    b = .stops [] (.returned (some 88)) :=
  flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel) h

theorem crossed_one_meaning (answer : Nat → Reply) :
    OneMeaning ((meaning 8 crossed exampleLaunch).Behaves (FairStack crossed exampleLaunch)) answer := by
  constructor
  · intro before why h _
    exact nomatch crossed_means h
  · intro m m' h h' _ _
    rw [crossed_means h, crossed_means h']
    exact ⟨trivial, rfl⟩

deriving instance DecidableEq for Loc, Allocation

def handWritten (locs : List UInt8) (usedCalleeGprs : Array UInt8) (frameBytes : Nat) : Allocation :=
  { locs := (locs.map .reg).toArray, usedCalleeGprs, frameBytes, hasVecSpill := false, maxLbl := 0, gprSlots := 0, vecSpillBytes := 0 }

def lowBitsAllocations : Allocations := #[handWritten [7, 6, 1, 8, 8] #[] 16]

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

theorem lowBits16_supported : Supported (stackLowBits 15) := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem martel_refused_at_sixteen : ¬ CallsPreserved 16 martelCalls :=
  martelCalls_bent ▸ refutes lowBits16_supported (allocations := lowBitsAllocations) (by decide +kernel)
    (stackLowBits_means (mask := 15) (fun _ h => low_bits_zero (k := 4) h (by decide)) (by decide +kernel)) (by decide +kernel)

end Martel.Semantics
