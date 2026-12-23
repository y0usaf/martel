import Martel.Semantics.Calls.Constants

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

instance : LawfulBEq VReg where
  eq_of_beq := vreg_eq
  rfl := beq_self_eq_true (α := UInt32) _

instance : DecidableEq VReg := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq

deriving instance ReflBEq, LawfulBEq for RegClass, CmpOp, IBinOp, UnOp, LoadKind, StoreKind, Martel.I64, Martel.I32
deriving instance ReflBEq, LawfulBEq for MemAddr
deriving instance ReflBEq, LawfulBEq for Inst

variable {pl : Placement} {l : Launch} {f : FnId} {base top : Nat} {vs : List (Frame Virtual)} {m : Memory} {pc : Nat} {vr : Virtual}

def Runs (pl : Placement) (l : Launch) (f : FnId) (base top : Nat) (vs : List (Frame Virtual)) (m : Memory) (pc : Nat) (vr : Virtual) (P : Memory → Nat → Prop) : Prop :=
  (meaning 8 pl.program l).Undefined (FairStack pl.program l) ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ ∨
    ∃ n m' pc' vr', (meaning 8 pl.program l).Quiet (FairStack pl.program l) n ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ ⟨m', ⟨⟨f, pc', base, top, vr'⟩, vs⟩⟩ ∧ P m' pc'

variable {P : Memory → Nat → Prop}

theorem Runs.stuck {why : Stuck} (h : ∀ c, (meaning 8 pl.program l).step c ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ = .halt (.stuck why)) : Runs pl l f base top vs m pc vr P :=
  .inl ⟨0, _, plainChoice, why, .refl, plain_fair _, h _⟩

theorem Runs.then {m1 : Memory} {pc1 : Nat} {vr1 : Virtual} (h : ∀ c, (meaning 8 pl.program l).step c ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ = .next ⟨m1, ⟨⟨f, pc1, base, top, vr1⟩, vs⟩⟩)
    (k : Runs pl l f base top vs m1 pc1 vr1 P) : Runs pl l f base top vs m pc vr P := by
  rcases k with u | ⟨n, m', pc', vr', q, p⟩
  · exact .inl ((fixed_step h).undefined u)
  · exact .inr ⟨_, m', pc', vr', (fixed_step h).trans q, p⟩

theorem Runs.done (h : P m pc) : Runs pl l f base top vs m pc vr P := .inr ⟨0, m, pc, vr, .refl, h⟩

theorem inst_of {i : Inst} (is : (pl.program.func f).insts[pc]? = some i) : ∃ h : pc < (pl.program.func f).insts.size, (pl.program.func f).insts[pc] = i :=
  Array.getElem?_eq_some_iff.mp is

theorem run_error {i : Inst} {why : Stuck} (is : (pl.program.func f).insts[pc]? = some i) (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .error why) :
    Runs pl l f base top vs m pc vr P := by
  obtain ⟨h, rfl⟩ := inst_of is
  exact .stuck fun c => means_error h ev

theorem perform_run {i : Inst} {action : Action} (is : (pl.program.func f).insts[pc]? = some i) (plain : Plain action)
    (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok action) (c : Choice) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ = (perform pl.program (virtualFiles pl.program) c m f i pc base top vr vs action).reached := by
  obtain ⟨h, rfl⟩ := inst_of is
  exact means_perform h plain ev c

theorem written_reads {func : IrFunc} {vr vr' : Virtual} {d : VReg} {x : Val} (h : Virtual.write func vr d (some x) = .ok vr') : vr'.read d = .ok x ∧ ∀ v, v ≠ d → vr'.read v = vr.read v := by
  unfold Virtual.write at h
  split at h
  · rename_i lt
    dsimp only at h
    split at h
    · cases h
      refine ⟨?_, fun v no => ?_⟩
      · unfold Virtual.read
        rw [arrGetD_aset_of, ite_eq_left ⟨rfl, lt⟩]
        rfl
      · unfold Virtual.read
        rw [arrGetD_aset_of, ite_eq_right]
        intro both
        exact no (by cases v; cases d; exact congrArg VReg.mk (UInt32.toNat_inj.mp both.1.symm))
    · cases h
  · cases h

theorem run_write {i : Inst} {d : VReg} {x : Val} (is : (pl.program.func f).insts[pc]? = some i)
    (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok (.write d x))
    (k : ∀ vr' : Virtual, vr'.read d = .ok x → (∀ v, v ≠ d → vr'.read v = vr.read v) → Runs pl l f base top vs m (pc + 1) vr' P) : Runs pl l f base top vs m pc vr P := by
  cases hw : Virtual.write (pl.program.func f) vr d (some x) with
  | error why => exact .stuck fun c => (perform_run is (by trivial) ev c).trans (perform_error hw)
  | ok vr' =>
    obtain ⟨a, b⟩ := written_reads hw
    exact .then (fun c => (perform_run is (by trivial) ev c).trans (perform_next hw)) (k vr' a b)

theorem run_next {i : Inst} (is : (pl.program.func f).insts[pc]? = some i) (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok .next)
    (k : Runs pl l f base top vs m (pc + 1) vr P) : Runs pl l f base top vs m pc vr P := .then (perform_run is (by trivial) ev) k

theorem run_store {i : Inst} {a x : Word} {n : Nat} (is : (pl.program.func f).insts[pc]? = some i) (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok (.store a n x))
    (k : ∀ m', m.store a n x = some m' → Runs pl l f base top vs m' (pc + 1) vr P) : Runs pl l f base top vs m pc vr P := by
  cases stored : m.store a n x with
  | none =>
    refine .stuck (why := .badAddress) fun c => (perform_run is (by trivial) ev c).trans ?_
    unfold perform
    dsimp only
    rw [stored]
    rfl
  | some m' =>
    refine .then (fun c => (perform_run is (by trivial) ev c).trans ?_) (k m' stored)
    unfold perform
    dsimp only
    rw [stored]
    rfl

theorem run_exchange {i : Inst} {a x : Word} {d : VReg} (is : (pl.program.func f).insts[pc]? = some i) (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok (.exchangeAdd a x d))
    (k : ∀ old m' vr', m.load a 8 = some old → m.store a 8 (old + x) = some m' → Runs pl l f base top vs m' (pc + 1) vr' P) : Runs pl l f base top vs m pc vr P := by
  cases loaded : m.load a 8 with
  | none =>
    refine .stuck (why := .badAddress) fun c => (perform_run is (by trivial) ev c).trans ?_
    unfold perform
    dsimp only
    rw [loaded]
    rfl
  | some old =>
  cases stored : m.store a 8 (old + x) with
  | none =>
    refine .stuck (why := .badAddress) fun c => (perform_run is (by trivial) ev c).trans ?_
    unfold perform
    dsimp only
    rw [loaded]
    dsimp only
    rw [stored]
    rfl
  | some m' =>
  have step (c : Choice) : (meaning 8 pl.program l).step c ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ =
      (perform pl.program (virtualFiles pl.program) c m' f i pc base top vr vs (.write d (.word old))).reached := by
    rw [perform_run is (by trivial) ev]
    unfold perform
    dsimp only
    rw [loaded]
    dsimp only
    rw [stored]
  cases hw : Virtual.write (pl.program.func f) vr d (some (.word old)) with
  | error why => exact .stuck fun c => (step c).trans (perform_error hw)
  | ok vr' => exact .then (fun c => (step c).trans (perform_next hw)) (k old m' vr' loaded stored)

theorem label_at {xs : Array Inst} {i : Nat} {t : UInt32} (h : arrGetD xs i .fence = .label t) : xs[i]? = some (.label t) := by
  unfold arrGetD at h
  split at h
  · rename_i lt
    exact Array.getElem?_eq_some_iff.mpr ⟨lt, h⟩
  · cases h

theorem run_goto {i : Inst} {t : UInt32} (is : (pl.program.func f).insts[pc]? = some i) (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok (.goto t))
    (k : ∀ to, to = arrGetD (arrGetD pl.program.labels f.toNat #[]) t.toNat (pl.program.func f).insts.size → (pl.program.func f).insts[to]? = some (.label t) → Runs pl l f base top vs m to vr P) :
    Runs pl l f base top vs m pc vr P := by
  by_cases label : arrGetD (pl.program.func f).insts (arrGetD (arrGetD pl.program.labels f.toNat #[]) t.toNat (pl.program.func f).insts.size) .fence = .label t
  · refine .then (fun c => (perform_run is (by trivial) ev c).trans ?_) (k _ rfl ?_)
    · unfold perform
      dsimp only
      rw [label]
      dsimp only
      rw [ite_eq_left (beq_self_eq_true _)]
      rfl
    · exact label_at label
  · refine .stuck (why := .badLabel) fun c => (perform_run is (by trivial) ev c).trans ?_
    unfold perform
    dsimp only
    split
    · rename_i id is
      rw [ite_eq_right]
      · rfl
      · intro e
        rw [is, eq_of_beq e] at label
        exact label rfl
    · rfl

theorem run_branch {i : Inst} {t : UInt32} {taken : Bool} (is : (pl.program.func f).insts[pc]? = some i)
    (ev : eval pl.program m base (pl.program.func f).callArgs vr.read i = .ok (Semantics.branch taken t))
    (yes : taken = true → ∀ to, to = arrGetD (arrGetD pl.program.labels f.toNat #[]) t.toNat (pl.program.func f).insts.size → (pl.program.func f).insts[to]? = some (.label t) → Runs pl l f base top vs m to vr P)
    (no : taken = false → Runs pl l f base top vs m (pc + 1) vr P) : Runs pl l f base top vs m pc vr P := by
  cases taken with
  | true => exact run_goto is ev (yes rfl)
  | false => exact run_next is ev (no rfl)

theorem word_read {read : ReadReg} {v : VReg} {x : Word} (h : read v = .ok (.word x)) : readWord read v = .ok x := by
  unfold readWord
  rw [h]
  rfl

theorem plain_address {read : ReadReg} {v : VReg} {x : Word} (h : read v = .ok (.word x)) (some' : v.isNone = false) : effectiveAddress read { base := v } = .ok x := by
  unfold effectiveAddress
  dsimp only
  rw [some', word_read h]
  show Except.ok (x + 0 + immWord 0) = _
  rw [show immWord 0 = 0 from rfl, UInt64.add_zero, UInt64.add_zero]

def flagOf (p : Program) (flag : UInt32) : Word := p.bssBase + flag.toUInt64

inductive Counted (p : Program) (flag : UInt32) (dec : Bool) (m m' : Memory) (x : Word) : Prop where
  | skip : m' = m → x = 0 ∨ x &&& 1 ≠ 0 → Counted p flag dec m m' x
  | free {c} : m' = m → x ≠ 0 → x &&& 1 = 0 → m.load x 4 = some c → c = 0 → Counted p flag dec m m' x
  | plain {c} : x ≠ 0 → x &&& 1 = 0 → m.load x 4 = some c → c ≠ 0 → (dec = true → c ≠ 1) → m.load (flagOf p flag) 8 = some 0 → m.store x 4 (if dec then c - 1 else c + 1) = some m' → Counted p flag dec m m' x
  | locked {c w old} : dec = false → x ≠ 0 → x &&& 1 = 0 → m.load x 4 = some c → c ≠ 0 → m.load (flagOf p flag) 8 = some w → w ≠ 0 → m.load x 8 = some old → m.store x 8 (old + 1) = some m' →
      Counted p flag dec m m' x

def Slow (p : Program) (flag : UInt32) (m : Memory) (x : Word) : Prop :=
  x ≠ 0 ∧ ∃ c w, m.load x 4 = some c ∧ c ≠ 0 ∧ m.load (flagOf p flag) 8 = some w ∧ (w ≠ 0 ∨ c = 1)

structure Shaped (p : Program) (f : FnId) (start : Array Inst) (back : UInt32) : Prop where
  params : (p.func f).params.toList.map (·.1) = [⟨0⟩, ⟨1⟩]
  stack : p.stackSize f = 0
  insts : ∀ k, k < start.size → (p.func f).insts[k]? = start[k]?
  back : ∀ to, to = arrGetD (arrGetD p.labels f.toNat #[]) back.toNat (p.func f).insts.size → (p.func f).insts[to]? = some (.label back) ∧ (p.func f).insts[to + 1]? = some (.ret none)

theorem opens_shaped {p : Program} {f : FnId} {start : Array Inst} {back : UInt32} (h : p.opensWith f start back = true) : Shaped p f start back := by
  unfold Program.opensWith at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨params, stack⟩, insts⟩, label⟩, ret⟩ := h
  refine ⟨eq_of_beq params, by unfold Program.stackSize; rw [eq_of_beq stack]; rfl, fun k lt => ?_, ?_⟩
  · have e := eq_of_beq insts
    rw [← Array.getElem?_toList, ← Array.getElem?_toList, ← e, List.getElem?_take_of_lt lt]
  · rintro to rfl
    exact ⟨eq_of_beq label, eq_of_beq ret⟩

def AtReturn (pl : Placement) (f : FnId) (Q : Memory → Prop) (m : Memory) (pc : Nat) : Prop := (pl.program.func f).insts[pc]? = some (.ret none) ∧ Q m

theorem back_runs {start : Array Inst} {back : UInt32} (shaped : Shaped pl.program f start back) {Q : Memory → Prop} (q : Q m) {to : Nat}
    (at_ : to = arrGetD (arrGetD pl.program.labels f.toNat #[]) back.toNat (pl.program.func f).insts.size) : Runs pl l f base top vs m to vr (AtReturn pl f Q) := by
  obtain ⟨label, ret⟩ := shaped.back to at_
  exact run_next label rfl (.done ⟨ret, q⟩)

theorem test_taken {x : Word} : (((x &&& immWord 1) == 0) == false) = true ↔ x &&& 1 ≠ 0 := by
  rw [show immWord 1 = 1 from rfl]
  simp

theorem inc_runs {flag : UInt32} (shaped : Shaped pl.program f (incFunction flag) 0) (size : (pl.program.func f).insts.size = 15) {x : Word} (r0 : vr.read ⟨0⟩ = .ok (.word x)) (r1 : vr.read ⟨1⟩ = .ok (.word 1)) :
    Runs pl l f base top vs m 0 vr (AtReturn pl f fun m' => Counted pl.program flag false m m' x) := by
  have insts : ∀ k, k < 15 → (pl.program.func f).insts[k]? = (incFunction flag)[k]? := shaped.insts
  refine run_branch (insts 0 (by decide)) (t := 0) (taken := x == immWord 0) (by show (readWord _ _ >>= _) = _; rw [word_read r0]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.skip rfl (.inl (eq_of_beq yes))) at_
  have nz : x ≠ 0 := fun e => by rw [e] at no; exact absurd no (by decide)
  refine run_branch (insts 1 (by decide)) (t := 0) (taken := ((x &&& immWord 1) == 0) == false) (by show (readWord _ _ >>= _) = _; rw [word_read r0]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.skip rfl (.inr (test_taken.mp yes))) at_
  have even : x &&& 1 = 0 := Decidable.byContradiction fun h => by rw [test_taken.mpr h] at no; cases no
  cases four : m.load x 4 with
  | none => exact run_error (insts 2 (by decide)) (why := .badAddress) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (match m.load x 4 with | some w => _ | none => _) = _; rw [four]; rfl)
  | some c =>
  refine run_write (insts 2 (by decide)) (d := ⟨2⟩) (x := .word c) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (match m.load x 4 with | some w => _ | none => _) = _; rw [four]; rfl) fun vr r2 same2 => ?_
  rw [← same2 _ (by decide)] at r0 r1
  refine run_branch (insts 3 (by decide)) (t := 0) (taken := c == immWord 0) (by show (readWord _ _ >>= _) = _; rw [word_read r2]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.free rfl nz even four (eq_of_beq yes)) at_
  have cz : c ≠ 0 := fun e => by rw [e] at no; exact absurd no (by decide)
  refine run_write (insts 4 (by decide)) (d := ⟨3⟩) (x := .word (flagOf pl.program flag)) rfl fun vr r3 same3 => ?_
  rw [← same3 _ (by decide)] at r0 r1 r2
  cases eight : m.load (flagOf pl.program flag) 8 with
  | none => exact run_error (insts 5 (by decide)) (why := .badAddress) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r3 rfl]; show (match m.load _ 8 with | some w => _ | none => _) = _; rw [eight]; rfl)
  | some w =>
  refine run_write (insts 5 (by decide)) (d := ⟨4⟩) (x := .word w) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r3 rfl]; show (match m.load _ 8 with | some w => _ | none => _) = _; rw [eight]; rfl) fun vr r4 same4 => ?_
  rw [← same4 _ (by decide)] at r0 r1 r2
  refine run_branch (insts 6 (by decide)) (t := 1) (taken := w != immWord 0) (by show (readWord _ _ >>= _) = _; rw [word_read r4]; rfl) (fun yes to at_ label => ?_) fun no => ?_
  · have wz : w ≠ 0 := by rintro rfl; exact absurd yes (by decide)
    have ten : to = 10 := by
      have lt : to < 15 := by have := (Array.getElem?_eq_some_iff.mp label).1; omega
      rw [insts to lt] at label
      revert label
      match to, lt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 12, _ | 13, _ | 14, _ => exact fun h => by cases h
      | 10, _ => exact fun _ => rfl
      | n + 15, lt => omega
    subst ten
    refine run_next (insts 10 (by decide)) rfl ?_
    refine run_write (insts 11 (by decide)) (d := ⟨6⟩) (x := .word 1) (by show (readWord _ _ >>= _) = _; rw [word_read r1]; rfl) fun vr r6 same6 => ?_
    rw [← same6 _ (by decide)] at r0
    refine run_exchange (insts 12 (by decide)) (a := x) (x := 1) (d := ⟨6⟩) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (readWord _ _ >>= _) = _; rw [word_read r6]; rfl) fun old m' vr loaded stored => ?_
    refine run_next (insts 13 (by decide)) rfl (.done ⟨insts 14 (by decide), ?_⟩)
    exact .locked rfl nz even four cz eight wz loaded stored
  · have wz : w = 0 := by simpa [show immWord 0 = 0 from rfl] using no
    subst wz
    refine run_write (insts 7 (by decide)) (d := ⟨5⟩) (x := .word (c + 1)) (by show (readWord _ _ >>= _) = _; rw [word_read r2]; show (readWord _ _ >>= _) = _; rw [word_read r1]; rfl) fun vr r5 same5 => ?_
    rw [← same5 _ (by decide)] at r0
    refine run_store (insts 8 (by decide)) (a := x) (n := 4) (x := c + 1) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (readWord _ _ >>= _) = _; rw [word_read r5]; rfl) fun m' stored => ?_
    exact .done ⟨insts 9 (by decide), .plain nz even four cz (fun h => nomatch h) eight stored⟩

theorem dec_runs {flag : UInt32} (shaped : Shaped pl.program f (decFunctionStart flag) 1) {x : Word} (r0 : vr.read ⟨0⟩ = .ok (.word x)) (r1 : vr.read ⟨1⟩ = .ok (.word 1)) :
    (Slow pl.program flag m x ∧ x &&& 1 = 0) ∨ Runs pl l f base top vs m 0 vr (AtReturn pl f fun m' => Counted pl.program flag true m m' x) := by
  have insts : ∀ k, k < 13 → (pl.program.func f).insts[k]? = (decFunctionStart flag)[k]? := shaped.insts
  by_cases slow : Slow pl.program flag m x ∧ x &&& 1 = 0
  · exact .inl slow
  refine .inr ?_
  refine run_next (insts 0 (by decide)) rfl ?_
  refine run_branch (insts 1 (by decide)) (t := 1) (taken := x == immWord 0) (by show (readWord _ _ >>= _) = _; rw [word_read r0]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.skip rfl (.inl (eq_of_beq yes))) at_
  have nz : x ≠ 0 := fun e => by rw [e] at no; exact absurd no (by decide)
  refine run_branch (insts 2 (by decide)) (t := 1) (taken := ((x &&& immWord 1) == 0) == false) (by show (readWord _ _ >>= _) = _; rw [word_read r0]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.skip rfl (.inr (test_taken.mp yes))) at_
  have even : x &&& 1 = 0 := Decidable.byContradiction fun h => by rw [test_taken.mpr h] at no; cases no
  have address : effectiveAddress vr.read { base := ⟨0⟩, disp := 7 } = .ok (x + 0 + immWord 7) := by
    show (readWord _ _ >>= _) = _
    rw [word_read r0]
    rfl
  cases tag : m.load (x + 0 + immWord 7) 1 with
  | none => exact run_error (insts 3 (by decide)) (why := .badAddress) (by show (effectiveAddress _ _ >>= _) = _; rw [address]; show (match m.load _ 1 with | some w => _ | none => _) = _; rw [tag]; rfl)
  | some y =>
  refine run_write (insts 3 (by decide)) (d := ⟨2⟩) (x := .word y) (by show (effectiveAddress _ _ >>= _) = _; rw [address]; show (match m.load _ 1 with | some w => _ | none => _) = _; rw [tag]; rfl) fun vr r2 same2 => ?_
  rw [← same2 _ (by decide)] at r0 r1
  cases four : m.load x 4 with
  | none => exact run_error (insts 4 (by decide)) (why := .badAddress) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (match m.load x 4 with | some w => _ | none => _) = _; rw [four]; rfl)
  | some c =>
  refine run_write (insts 4 (by decide)) (d := ⟨3⟩) (x := .word c) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (match m.load x 4 with | some w => _ | none => _) = _; rw [four]; rfl) fun vr r3 same3 => ?_
  rw [← same3 _ (by decide)] at r0 r1
  refine run_branch (insts 5 (by decide)) (t := 1) (taken := c == immWord 0) (by show (readWord _ _ >>= _) = _; rw [word_read r3]; rfl) (fun yes to at_ _ => ?_) fun no => ?_
  · exact back_runs shaped (.free rfl nz even four (eq_of_beq yes)) at_
  have cz : c ≠ 0 := fun e => by rw [e] at no; exact absurd no (by decide)
  refine run_write (insts 6 (by decide)) (d := ⟨4⟩) (x := .word (flagOf pl.program flag)) rfl fun vr r4 same4 => ?_
  rw [← same4 _ (by decide)] at r0 r1 r3
  cases eight : m.load (flagOf pl.program flag) 8 with
  | none => exact run_error (insts 7 (by decide)) (why := .badAddress) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r4 rfl]; show (match m.load _ 8 with | some w => _ | none => _) = _; rw [eight]; rfl)
  | some w =>
  have fast : w = 0 ∧ c ≠ 1 := by
    refine Decidable.byContradiction fun h => slow ⟨⟨nz, c, w, four, cz, eight, ?_⟩, even⟩
    by_cases wz : w = 0
    · exact .inr (Decidable.byContradiction fun one => h ⟨wz, one⟩)
    · exact .inl wz
  obtain ⟨rfl, one⟩ := fast
  refine run_write (insts 7 (by decide)) (d := ⟨5⟩) (x := .word 0) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r4 rfl]; show (match m.load _ 8 with | some w => _ | none => _) = _; rw [eight]; rfl) fun vr r5 same5 => ?_
  rw [← same5 _ (by decide)] at r0 r1 r3
  refine run_next (insts 8 (by decide)) (by show (readWord _ _ >>= _) = _; rw [word_read r5]; rfl) ?_
  refine run_branch (insts 9 (by decide)) (t := 2) (taken := decide (c ≤ 1)) (by show (readWord _ _ >>= _) = _; rw [word_read r3]; show (readWord _ _ >>= _) = _; rw [word_read r1]; rfl) (fun yes _ _ _ => ?_) fun _ => ?_
  · exfalso
    have le := UInt64.le_iff_toNat_le.mp (of_decide_eq_true yes)
    have : c.toNat ≠ 0 := fun e => cz (UInt64.toNat_inj.mp e)
    have : c.toNat ≠ 1 := fun e => one (UInt64.toNat_inj.mp e)
    have : (1 : Word).toNat = 1 := rfl
    omega
  refine run_write (insts 10 (by decide)) (d := ⟨6⟩) (x := .word (c - 1)) (by show (readWord _ _ >>= _) = _; rw [word_read r3]; show (readWord _ _ >>= _) = _; rw [word_read r1]; rfl) fun vr r6 same6 => ?_
  rw [← same6 _ (by decide)] at r0
  refine run_store (insts 11 (by decide)) (a := x) (n := 4) (x := c - 1) (by show (effectiveAddress _ _ >>= _) = _; rw [plain_address r0 rfl]; show (readWord _ _ >>= _) = _; rw [word_read r6]; rfl) fun m' stored => ?_
  exact .done ⟨insts 12 (by decide), .plain nz even four cz (fun _ => one) eight stored⟩

end Martel.Semantics
