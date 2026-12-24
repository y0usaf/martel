import OutputCheck.ExecProof

namespace OutputCheck

theorem force_bool (b : Bool) : forceBool b = b := by cases b <;> rfl

theorem force_mem (m : Mem) : forceMem m = m := by
  induction m with
  | nil => rfl
  | cons p rest ih => simp only [forceMem, forceNat_eq, ih]

theorem force_eq (c : CSt) : force c = c := by
  obtain ⟨regs, tags, fl, flOk, ofOk, rip, writes, slots, events, mapped, outcome⟩ := c
  have h1 : ∀ r, forceRegs r = r := by intro r; cases r; simp only [forceRegs, forceNat_eq]
  have h2 : forceFl fl = fl := by cases fl; simp only [forceFl, force_bool]
  have h3 : forceEvents events = events := by cases events <;> rfl
  have h4 : forceOutcome outcome = outcome := by cases outcome <;> rfl
  simp only [force, h1, h2, h3, h4, force_mem, force_bool, forceNat_eq]

theorem step_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    (hc : cstep p c = some c2) : SR w p c2 (step w p s) := by
  simp only [cstep] at hc
  simp only [step, h.rip]
  split at hc
  · cases hc
  rename_i i len hd
  rw [hd]
  split at hc
  · rename_i hr
    simp only [hr, ite_true]
    split at hc
    · cases hc
    rename_i c3 he
    cases hc
    rw [force_eq]
    have hn : c.rip + len < 2 ^ 64 := by
      simp only [within, Bool.and_eq_true, Nat.ble_eq] at hr
      have := f.data; have := f.data2; have := f.data3
      omega
    obtain ⟨s2, e, hs⟩ := exec_sound f h hn he
    rw [e]
    exact hs
  · cases hc

theorem run_sound {w : World} {p : Prog} (f : Facts w p) : ∀ (n : Nat) {c : CSt} {s : St} {r : CSt × List Nat},
    SR w p c s → crun p n c = some r → SR w p r.1 (run w p n s).1 ∧ (run w p n s).2 = r.2 := by
  intro n
  induction n with
  | zero => intro c s r h hc; cases hc; exact ⟨h, rfl⟩
  | succ k ih =>
    intro c s r h hc
    simp only [crun] at hc
    simp only [run, h.outcome]
    split at hc
    · rename_i x hx
      cases hc
      rw [hx]
      exact ⟨h, rfl⟩
    · rename_i hx
      rw [hx]
      split at hc
      · cases hc
      rename_i c2 h2
      split at hc
      · cases hc
      rename_i r2 h3
      cases hc
      have := ih (step_sound f h h2) h3
      exact ⟨this.1, by simp only [h.rip, this.2]⟩

theorem strs_sound {w : World} {p : Prog} (f : Facts w p) : ∀ (l : List Nat) (k : Nat) {ws ws' : Mem},
    k + l.length = (strBytes p.argv).length → MR w p false ws [] ws' →
    MR w p false (putStr ws (strs0 + k) l) [] (putStr ws' (w.strs + k) l) := by
  intro l
  induction l with
  | nil => intro k ws ws' _ h; exact h
  | cons b rest ih =>
    intro k ws ws' hk h
    simp only [List.length_cons] at hk
    have hr : region p false 3 (strs0 + k) 1 = true := by
      rw [region3]; simp only [strs0]; omega
    have hm : move w 3 (strs0 + k) = w.strs + k := by
      simp only [move, base, base0]; omega
    have := mr_plain (v := b) f h hr (by omega) (fun i _ => by simp [slotAt, memGet, pageFind])
    rw [hm] at this
    exact ih (k + 1) (by omega) this

theorem empty_mr {w : World} {p : Prog} (f : Facts w p) : MR w p false [] [] [] := by
  obtain ⟨l1, l2, _, _, _, _, _, _, _, _, _, _⟩ := f.l
  have h1 := f.text; have h2 := f.data; have h3 := f.data2; have h4 := f.data3
  have e1 : stackLo w + 0x10000 = w.sp := Nat.sub_add_cancel (by omega)
  have g : ∀ a, memGet [] a = 256 := by intro a; simp [memGet, pageFind]
  constructor
  · intro t a hr hw _
    rcases tag_cases hr with e | e | e | e <;> subst e
    · rw [region0] at hr
      simp only [readByte, g, move, base, base0, beq_self_eq_true, ite_true, Nat.add_zero, Nat.sub_zero, bg, cbg, within_iff]
      rcases hr with hr | hr
      · rw [ite_eq_left hr, ite_eq_left hr]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · simp [g] at hw
    · simp [region2] at hr
    · simp [g] at hw
  · intro t a _ _ h
    simp [slotAt, g] at h
  · intro _ a _
    exact ⟨g _, by simp [slotAt, g], g _⟩

theorem args_sound {w : World} {p : Prog} (f : Facts w p) : ∀ (l : List (List Nat)) (i k : Nat) {c c2 : CSt} {s : St},
    k ≤ 4096 → k + (strBytes l).length ≤ 4096 → i + l.length ≤ 100 →
    SR w p c s → cputArgs p c (sp0 + 8 + 8 * i) (strs0 + k) l = some c2 →
    SR w p c2 { s with writes := putArgs s.writes (w.sp + 8 + 8 * i) (w.strs + k) l } := by
  have lsp := f.l.strs_above
  have lst := f.l.strs_high
  have ptr : ∀ i, i ≤ 100 → VR w 1 (sp0 + 8 + 8 * i) (w.sp + 8 + 8 * i) := by
    intro i hi
    simp only [VR, base, base0, sp0]
    omega
  have st : ∀ {a a' n v v' t} {c c2 : CSt} {s : St}, SR w p c s → VR w 1 a a' → VR w t v v' →
      cstore p c (a, 1) n (v, t) = some c2 → SR w p c2 { s with writes := writeBytes s.writes a' n v' } := by
    intro a a' n v v' t c c2 s h ha hv hc
    obtain ⟨s2, e, hs⟩ := store_sound f h (a := (a, 1)) (v := (v, t)) ha hv hc
    simp only [store] at e
    split at e
    · cases e; exact hs
    · cases e
  intro l
  induction l with
  | nil =>
    intro i k c c2 s _ _ hi h hc
    exact st h (ptr i (by simpa using hi)) (vr_num (by omega)) hc
  | cons x rest ih =>
    intro i k c c2 s hk hk2 hi h hc
    simp only [strBytes, cString, List.length_append, List.length_cons, List.length_nil] at hk2 hi
    simp only [cputArgs] at hc
    split at hc
    · cases hc
    rename_i c3 h3
    have hs : VR w 3 (strs0 + k) (w.strs + k) := by
      simp only [VR, base, base0, strs0]
      omega
    have := st h (ptr i (by omega)) hs h3
    have := ih (i + 1) (k + x.length + 1) (by omega) (by omega) (by omega) this
      (by rw [show sp0 + 8 + 8 * (i + 1) = sp0 + 8 + 8 * i + 8 by omega,
            show strs0 + (k + x.length + 1) = strs0 + k + x.length + 1 by omega]; exact hc)
    rw [show w.sp + 8 + 8 * (i + 1) = w.sp + 8 + 8 * i + 8 by omega,
      show w.strs + (k + x.length + 1) = w.strs + k + x.length + 1 by omega] at this
    exact this

theorem start_sound {w : World} {p : Prog} (f : Facts w p) {c : CSt} (hc : cstart p = some c) :
    SR w p c (start w p) := by
  simp only [cstart] at hc
  split at hc
  · cases hc
  rename_i c1 h1
  split at hc
  · cases hc
  rename_i c2 h2
  cases hc
  rw [force_eq]
  have lsp := f.l.strs_above
  have lst := f.l.strs_high
  have hrsp : VR w 1 sp0 w.sp := by
    simp only [VR, base, base0, sp0]
    omega
  have h0 : SR w p
      { regs := { zeroRegs with rsp := sp0 }, tags := { zeroRegs with rsp := 1 }, fl := noFlags, flOk := true, ofOk := true,
        rip := p.entry, writes := putStr [] strs0 (strBytes p.argv), slots := [], events := [], mapped := false,
        outcome := none }
      { regs := { zeroRegs with rsp := w.sp }, fl := noFlags, rip := p.entry,
        writes := putStr [] w.strs (strBytes p.argv), events := [], heap := [], outcome := none } := by
    refine ⟨?_, fr_same _ _ _, rfl, ?_, rfl, rfl, rfl⟩
    · intro r
      cases r <;> first | exact hrsp | exact vr_num (by simp only [regsGet, zeroRegs]; omega)
    · have := strs_sound f (strBytes p.argv) 0 (by omega) (empty_mr f)
      simpa using this
  have ha := f.args
  obtain ⟨s1, e1, hs1⟩ := store_sound f h0 (a := (sp0, 1)) (v := (p.argv.length, 0)) (v' := p.argv.length) hrsp
    (vr_num (by omega)) h1
  simp only [store] at e1
  split at e1
  case isFalse => cases e1
  cases e1
  exact args_sound f p.argv 0 0 (by omega) (by have := f.strs; omega) (by omega) hs1 h2

theorem result_sound {w : World} {p : Prog} {n : Nat} {r : CSt × List Nat} (l : w.Linux p) (h : result p n = some r) :
    SR w p r.1 (run w p n (start w p)).1 ∧ (run w p n (start w p)).2 = r.2 := by
  simp only [result] at h
  split at h
  · rename_i ho
    split at h
    · cases h
    rename_i c hc
    exact run_sound (facts w p ho l) n (start_sound (facts w p ho l) hc) h
  · cases h

theorem accepts_sound {p : Prog} {n status : Nat} {events : List Event} (h : accepts p n status events = true)
    (w : World) (l : w.Linux p) :
    (run w p n (start w p)).1.outcome = some status ∧ (run w p n (start w p)).1.events = events := by
  simp only [accepts] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hs := (result_sound l hr).1
  exact ⟨by rw [hs.outcome]; exact h.1, by rw [hs.events]; exact h.2⟩

theorem acceptsTrace_sound {p : Prog} {n status : Nat} {events : List Event} {rips : List Nat}
    (h : acceptsTrace p n status events rips = true) (w : World) (l : w.Linux p) :
    (run w p n (start w p)).1.outcome = some status ∧ (run w p n (start w p)).1.events = events ∧
    (run w p n (start w p)).2 = rips := by
  simp only [acceptsTrace] at h
  split at h
  · cases h
  rename_i r hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hs := result_sound l hr
  exact ⟨by rw [hs.1.outcome]; exact h.1.1, by rw [hs.1.events]; exact h.1.2, by rw [hs.2]; exact h.2⟩

theorem run_settled {w : World} {p : Prog} {status : Nat} : ∀ (n k : Nat) {s : St},
    (run w p n s).1.outcome = some status → run w p (n + k) s = run w p n s := by
  intro n
  induction n with
  | zero =>
    intro k s h
    replace h : s.outcome = some status := h
    cases k with
    | zero => rfl
    | succ k => simp only [run, h]
  | succ n ih =>
    intro k s h
    rw [Nat.succ_add]
    cases e : s.outcome with
    | some x => simp only [run, e]
    | none =>
      simp only [run, e] at h ⊢
      rw [ih k h]

theorem run_one_ending {w : World} {p : Prog} {a b : Nat} {s : St} {n m : Nat} (h : (run w p n s).1.outcome = some a)
    (k : (run w p m s).1.outcome = some b) : run w p n s = run w p m s := by
  rcases Nat.le_total n m with le | le <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  · exact (run_settled n d h).symm
  · exact run_settled m d k

theorem accepts_one_result {p : Prog} {n m a b : Nat} {events events' : List Event} (h : accepts p n a events = true)
    (k : accepts p m b events' = true) (w : World) (linux : w.Linux p) : a = b ∧ events = events' := by
  have ⟨h1, h2⟩ := accepts_sound h w linux
  have ⟨k1, k2⟩ := accepts_sound k w linux
  have same := run_one_ending h1 k1
  rw [same] at h1 h2
  exact ⟨Option.some.inj (h1.symm.trans k1), h2.symm.trans k2⟩

theorem acceptsTrace_one_result {p : Prog} {n m a b : Nat} {events events' : List Event} {rips rips' : List Nat}
    (h : acceptsTrace p n a events rips = true) (k : acceptsTrace p m b events' rips' = true) (w : World) (linux : w.Linux p) :
    a = b ∧ events = events' ∧ rips = rips' := by
  have ⟨h1, h2, h3⟩ := acceptsTrace_sound h w linux
  have ⟨k1, k2, k3⟩ := acceptsTrace_sound k w linux
  have same := run_one_ending h1 k1
  rw [same] at h1 h2 h3
  exact ⟨Option.some.inj (h1.symm.trans k1), h2.symm.trans k2, h3.symm.trans k3⟩

theorem accepted_alike {p q : Prog} {n m status : Nat} {events : List Event} (h : accepts p n status events = true)
    (k : accepts q m status events = true) (w v : World) (lw : w.Linux p) (lv : v.Linux q) :
    (run w p n (start w p)).1.outcome = (run v q m (start v q)).1.outcome ∧
    (run w p n (start w p)).1.events = (run v q m (start v q)).1.events := by
  have ⟨h1, h2⟩ := accepts_sound h w lw
  have ⟨k1, k2⟩ := accepts_sound k v lv
  exact ⟨h1.trans k1.symm, h2.trans k2.symm⟩

def exampleWorld (p : Prog) : World :=
  { sp := 0x7ffc12345670, strs := 0x7ffc12347003, mmap := 0x7f1234567000, stack := fun a => a,
    reply := fun _ ev => match ev with
      | .mmap .. => 0x7f1234567000
      | .write _ _ len => len
      | _ => 0,
    r11 := fun _ => 0x246 + p.entry, rcx := fun _ => 0, overflow := fun rip _ _ => rip % 2 == 0 }

theorem example_linux (p : Prog) (h1 : p.argv.length ≤ 100) (h2 : (strBytes p.argv).length ≤ 4096)
    (h3 : p.dataHi ≤ 0x10000000) : (exampleWorld p).Linux p := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ <;>
    simp only [exampleWorld] <;> omega

end OutputCheck
