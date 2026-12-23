import OutputCheck.Relate

set_option maxRecDepth 10000

namespace OutputCheck

def FR (ok ofOk : Bool) (c s : Fl) : Prop :=
  ok = true → s.cf = c.cf ∧ s.zf = c.zf ∧ s.sf = c.sf ∧ (ofOk = true → s.of = c.of)

structure SR (w : World) (p : Prog) (c : CSt) (s : St) : Prop where
  regs : ∀ r, VR w (regsGet c.tags r) (regsGet c.regs r) (regsGet s.regs r)
  fl : FR c.flOk c.ofOk c.fl s.fl
  rip : s.rip = c.rip
  mem : MR w p c.mapped c.writes c.slots s.writes
  heap : s.heap = if c.mapped then [(w.mmap, 0x1000000)] else []
  events : s.events = c.events
  outcome : s.outcome = c.outcome

theorem fr_same (ok ofOk : Bool) (f : Fl) : FR ok ofOk f f := fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩

theorem get_set (rs : Regs) (r q : Reg) (v : Nat) :
    regsGet (regsSet rs r v) q = if q = r then v else regsGet rs q := by
  cases r <;> cases q <;> rfl

theorem within_iff {lo hi a n : Nat} : within lo hi a n = true ↔ lo ≤ a ∧ a + n ≤ hi := by
  simp [within]

theorem writable_of {w : World} {p : Prog} {c : CSt} {s : St} {t a n : Nat} (f : Facts w p)
    (hh : s.heap = if c.mapped then [(w.mmap, 0x1000000)] else [])
    (h : cwritable p c.mapped t a n = true) :
    region p c.mapped t a n = true ∧ writable w p s (move w t a) n = true := by
  have hr : region p c.mapped t a n = true := by
    unfold cwritable at h
    split at h
    · simp only [region, h, Bool.or_true]
    · cases h
    · exact h
  refine ⟨hr, ?_⟩
  have hl := region_low f hr
  have l := f.l
  obtain ⟨l1, l2, l3, _, l5, _, _, _, _, _, _, _⟩ := l
  simp only [writable, within_iff, Bool.or_eq_true]
  have e1 : stackLo w + 0x10000 = w.sp := Nat.sub_add_cancel (by omega)
  have e2 : stackHi w p = w.strs + (strBytes p.argv).length := rfl
  rcases tag_cases hr with e | e | e | e <;> subst e <;>
    simp only [base, base0, sp0, mmap0, strs0] at hl
  · simp only [cwritable, within, Bool.and_eq_true, Nat.ble_eq] at h
    left; right; omega
  · rw [region1] at hr
    left; left; omega
  · rw [region2] at hr
    right
    simp only [hh, hr.1, ite_true, List.any_cons, List.any_nil, Bool.or_false, within_iff]
    omega
  · simp [cwritable] at h

theorem readable_of {w : World} {p : Prog} {c : CSt} {s : St} {t a n : Nat} (f : Facts w p)
    (hh : s.heap = if c.mapped then [(w.mmap, 0x1000000)] else [])
    (h : region p c.mapped t a n = true) : readable w p s (move w t a) n = true := by
  have hl := region_low f h
  obtain ⟨l1, l2, l3, _, l5, _, _, _, _, _, _, _⟩ := f.l
  simp only [readable, writable, within_iff, Bool.or_eq_true]
  have e1 : stackLo w + 0x10000 = w.sp := Nat.sub_add_cancel (by omega)
  have e2 : stackHi w p = w.strs + (strBytes p.argv).length := rfl
  rcases tag_cases h with e | e | e | e <;> subst e <;>
    simp only [base, base0, sp0, mmap0, strs0] at hl
  · rw [region0] at h
    rcases h with h | h
    · left; omega
    · right; left; right; omega
  · rw [region1] at h
    right; left; left; omega
  · rw [region2] at h
    right; right
    simp only [hh, h.1, ite_true, List.any_cons, List.any_nil, Bool.or_false, within_iff]
    omega
  · rw [region3] at h
    right; left; left; omega

theorem known_spec {c : CSt} {t a n : Nat} (h : known c t a n = true) :
    t = 0 ∨ t = 2 ∨ ∀ i, i < n → memGet c.writes (a + i) ≠ 256 := by
  simp only [known, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr fun i hi => writtenWord_spec _ _ _ _ hi h)

theorem load_sound {w : World} {p : Prog} {c : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {a : V} {a' n : Nat} {v : V} (ha : VR w a.2 a.1 a') (hc : cload p c a n = some v) :
    ∃ v', load w p s a' n = some v' ∧ VR w v.2 v.1 v' := by
  obtain ⟨a, t⟩ := a
  simp only [cload] at hc
  split at hc
  case isFalse => cases hc
  rename_i hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg
  obtain ⟨⟨h8, hr⟩, hk⟩ := hg
  have hk := known_spec hk
  have hm := region_move f hr ha
  subst hm
  have hl : load w p s (move w t a) n = some (readBytes (bg w p) s.writes (move w t a) n) := by
    simp only [load, readable_of f h.heap hr, ite_true]
  refine ⟨_, hl, ?_⟩
  split at hc
  · rename_i ha8
    simp only [Bool.and_eq_true, beq_iff_eq] at ha8
    obtain ⟨hn, ha8⟩ := ha8
    subst hn
    cases hc
    by_cases h0 : slotAt c.slots a = 0
    · have hs : ∀ i, i < 8 → slotAt c.slots (a + i) = 0 := by
        intro i hi
        rw [← h0]
        simp only [slotAt, Nat.shiftRight_eq_div_pow]
        rw [show (a + i) / 2 ^ 3 = a / 2 ^ 3 by omega]
      rw [read_same f h.mem hr hk hs, h0]
      exact vr_num (read_lt _ _ _ _ h8)
    · exact h.mem.words t a hr ha8 h0
  · split at hc
    · rename_i hp
      cases hc
      rw [read_same f h.mem hr hk (fun i hi => plainWord_spec _ _ _ _ h8 hi hp)]
      exact vr_num (read_lt _ _ _ _ h8)
    · cases hc

theorem buffer_sound {w : World} {p : Prog} {c : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {a : V} {a' n v : Nat} (ha : VR w a.2 a.1 a') (hc : cbuffer p c a n = some v) :
    load w p s a' n = some v := by
  obtain ⟨a, t⟩ := a
  simp only [cbuffer] at hc
  split at hc
  case isFalse => cases hc
  rename_i hg
  simp only [Bool.and_eq_true] at hg
  obtain ⟨⟨⟨_, hr⟩, hk⟩, hp⟩ := hg
  have hm := region_move f hr ha
  subst hm
  cases hc
  simp only [load, readable_of f h.heap hr, ite_true]
  rw [read_same f h.mem hr (known_spec hk) (fun i hi => plain_spec _ _ _ _ hi hp)]

theorem store_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {a v : V} {a' v' n : Nat} (ha : VR w a.2 a.1 a') (hv : VR w v.2 v.1 v')
    (hc : cstore p c a n v = some c2) :
    ∃ s2, store w p s a' n v' = some s2 ∧ SR w p c2 s2 := by
  obtain ⟨a, t⟩ := a
  obtain ⟨v, u⟩ := v
  simp only [cstore] at hc
  split at hc
  case isFalse => cases hc
  rename_i hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at hg
  obtain ⟨h8, hw⟩ := hg
  obtain ⟨hr, hw'⟩ := writable_of f h.heap hw
  have hm := region_move f hr ha
  subst hm
  have hl : store w p s (move w t a) n v' = some { s with writes := writeBytes s.writes (move w t a) n v' } := by
    simp only [store, hw', ite_true]
  refine ⟨_, hl, ?_⟩
  split at hc
  · rename_i ha8
    simp only [Bool.and_eq_true, beq_iff_eq] at ha8
    obtain ⟨hn, ha8⟩ := ha8
    subst hn
    cases hc
    exact ⟨h.regs, h.fl, h.rip, mr_word f h.mem hr ha8 hv, h.heap, h.events, h.outcome⟩
  · split at hc
    · rename_i hp
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨hu, hp⟩ := hp
      subst hu
      cases hc
      have hvv := vr_eq hv
      simp only at hvv
      subst hvv
      by_cases hn : n = 0
      · subst hn
        refine ⟨h.regs, h.fl, h.rip, ?_, h.heap, h.events, h.outcome⟩
        have e : ∀ (m : Mem) (b : Nat), writeBytes m b 0 v' = m := by
          intro m b
          simp [writeBytes, memWriteWord, wmask, writeBytesSlow]
        simp only [e]
        exact h.mem
      · exact ⟨h.regs, h.fl, h.rip, mr_plain f h.mem hr (by omega) (fun i hi => plainWord_spec _ _ _ _ h8 hi hp),
          h.heap, h.events, h.outcome⟩
    · cases hc

theorem and_m64 (x : Nat) : x &&& m64 = x % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod x 64

theorem opt_vr {w : World} {ts rs rs' : Regs} (h : ∀ r, VR w (regsGet ts r) (regsGet rs r) (regsGet rs' r))
    (o : Option Reg) : VR w (optReg ts o) (optReg rs o) (optReg rs' o) := by
  cases o with
  | none => exact vr_num (by simp only [optReg]; omega)
  | some r => exact h r

theorem addr_sound {w : World} {p : Prog} {c : CSt} {s : St} (h : SR w p c s) {m : MemOp} {a : V}
    (hc : caddr c m = some a) : VR w a.2 a.1 (addrOf s.regs m) := by
  have hb := opt_vr h.regs m.base
  have hi := opt_vr h.regs m.index
  simp only [caddr] at hc
  split at hc
  case isFalse => cases hc
  rename_i hg
  simp only [Bool.or_eq_true, beq_iff_eq] at hg
  simp only [addrOf] at hc ⊢
  generalize optReg c.tags m.base = tb at *
  generalize optReg c.regs m.base = b at *
  generalize optReg s.regs m.base = b' at *
  generalize optReg c.tags m.index = ti at *
  generalize optReg c.regs m.index = i at *
  generalize optReg s.regs m.index = i' at *
  simp only [addTag] at hc
  by_cases h1 : ti = 0
  · subst h1
    have := vr_eq hi
    subst this
    simp only [beq_self_eq_true, ite_true] at hc
    cases hc
    generalize i' * m.scale = j at *
    unfold VR at *
    simp only [and_m64] at *
    omega
  · have e : (ti == 0) = false := by simp [h1]
    have hs : m.scale = 1 := by omega
    simp only [e, hs, Nat.mul_one, Bool.false_eq_true, ite_false] at hc ⊢
    by_cases h2 : tb = 0
    · subst h2
      have := vr_eq hb
      subst this
      simp only [beq_self_eq_true, ite_true] at hc
      cases hc
      unfold VR at *
      simp only [and_m64] at *
      omega
    · have e : (tb == 0) = false := by simp [h2]
      simp only [e, Bool.false_eq_true, ite_false] at hc
      cases hc

theorem mw_and_le (n v : Nat) : v &&& mw n ≤ v := Nat.and_le_left

theorem heap_low {w : World} {p : Prog} (f : Facts w p) {v v' : Nat} (h : VR w 2 v v' ∨ VR w 5 v v') :
    v % 256 = v' % 256 := by
  have := f.l.mmap_aligned
  unfold VR at h
  simp only [base, base0, mmap0] at h
  omega

theorem narrow_sound {w : World} {p : Prog} (f : Facts w p) {n t v v' : Nat} {r : V} (h : VR w t v v')
    (hc : narrow n (v, t) = some r) : VR w r.2 r.1 (v' &&& mw n) := by
  simp only [narrow] at hc
  split at hc
  · rename_i hg
    simp only [Bool.or_eq_true, beq_iff_eq] at hg
    cases hc
    rcases hg with hg | hg
    · subst hg
      simp only [mw]
      have e := and_m64 v
      have e' := and_m64 v'
      simp only [m64] at e e'
      rw [e, e', Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h.2.1]
      exact h
    · subst hg
      rw [vr_eq h]
      exact vr_num (Nat.lt_of_le_of_lt (mw_and_le _ _) h.1)
  · split at hc
    · rename_i hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg
      obtain ⟨hn, ht⟩ := hg
      subst hn
      cases hc
      have : v % 256 = v' % 256 := heap_low f (by rcases ht with ht | ht <;> subst ht <;> simp [h])
      simp only [mw, low_byte, ← this]
      exact vr_num (by omega)
    · cases hc

theorem get_sound {w : World} {p : Prog} {c : CSt} {s : St} (f : Facts w p) (h : SR w p c s) {n : Nat} {o : Op}
    {v : V} (hc : cget p c n o = some v) : ∃ v', getOp w p s n o = some v' ∧ VR w v.2 v.1 v' := by
  cases o with
  | reg r => exact ⟨_, rfl, narrow_sound f (h.regs r) hc⟩
  | imm x =>
    simp only [cget] at hc
    split at hc
    · rename_i hg
      simp only [Nat.ble_eq] at hg
      cases hc
      exact ⟨_, rfl, vr_num (by simp only [m64] at hg; omega)⟩
    · cases hc
  | mem m =>
    simp only [cget] at hc
    split at hc
    · cases hc
    · rename_i a ha
      exact load_sound f h (addr_sound h ha) hc

theorem set_vr {w : World} {ts rs rs' : Regs} (h : ∀ r, VR w (regsGet ts r) (regsGet rs r) (regsGet rs' r))
    {q : Reg} {t v v' : Nat} (hv : VR w t v v') :
    ∀ r, VR w (regsGet (regsSet ts q t) r) (regsGet (regsSet rs q v) r) (regsGet (regsSet rs' q v') r) := by
  intro r
  rw [get_set, get_set, get_set]
  by_cases e : r = q
  · simp only [ite_eq_left e]; exact hv
  · simp only [ite_eq_right e]; exact h r

theorem merge_low (o v : Nat) (h : o < 2 ^ 64) : (o &&& (m64 ^^^ 255)) ||| (v &&& 255) = o / 256 * 256 + v % 256 := by
  have e1 : o &&& (m64 ^^^ 255) = (o / 256) <<< 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show m64 ^^^ 255 = (2 ^ 56 - 1) <<< 8 by decide, show o / 256 = o >>> 8 from (Nat.shiftRight_eq_div_pow o 8).symm]
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
    by_cases hi : i ≥ 8
    · have e : 8 + (i - 8) = i := by omega
      simp only [hi, decide_true, Bool.true_and, e]
      by_cases h6 : i - 8 < 56
      · simp [h6]
      · have : o.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [this]
    · simp [hi]
  rw [e1, low_byte, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]

theorem merge_lt (n o v : Nat) (hn : n = 1 ∨ n = 2) (h : o < 2 ^ 64) : merge n o v < 2 ^ 64 := by
  rcases hn with e | e <;> subst e <;> simp only [merge, mw]
  · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left h) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))
  · exact Nat.or_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_left h) (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))

theorem setReg_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (h : SR w p c s) {n v' : Nat} {r : Reg} {v : V}
    (hv : VR w v.2 v.1 v') (hc : csetReg c r n v = some c2) :
    SR w p c2 { s with regs := setRegW s.regs r n v' } := by
  obtain ⟨v, t⟩ := v
  simp only at hv
  have ho := h.regs r
  simp only [csetReg] at hc
  split at hc
  · rename_i hn
    simp only [beq_iff_eq] at hn
    subst hn
    cases hc
    refine ⟨?_, h.fl, h.rip, h.mem, h.heap, h.events, h.outcome⟩
    simp only [setRegW, merge]
    apply set_vr h.regs
    rw [and_m64, and_m64, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hv.2.1]
    exact hv
  · split at hc
    · rename_i h8 hg
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hg h8
      obtain ⟨ht, hg⟩ := hg
      subst ht
      have := vr_eq hv
      subst this
      cases hc
      refine ⟨?_, h.fl, h.rip, h.mem, h.heap, h.events, h.outcome⟩
      simp only [setRegW]
      apply set_vr h.regs
      by_cases h4 : n = 4
      · subst h4
        simp only [beq_self_eq_true, Bool.true_or, ite_true, merge]
        exact vr_num (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))
      · by_cases h0 : regsGet c.tags r = 0
        · rw [h0] at ho
          rw [vr_eq ho, h0]
          simp only [beq_self_eq_true, Bool.or_true, ite_true]
          exact vr_num (merge_lt _ _ _ (by omega) ho.1)
        · have h1 : n = 1 := by omega
          subst h1
          have e : ((1 == 4) || regsGet c.tags r == 0) = false := by simp [h0]
          simp only [e, Bool.false_eq_true, ite_false]
          refine ⟨merge_lt _ _ _ (by omega) ho.1, merge_lt _ _ _ (by omega) ho.2.1, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
          simp only [merge, mw]
          rw [merge_low _ _ ho.1, merge_low _ _ ho.2.1]
          omega
    · cases hc

theorem put_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s) {n : Nat} {o : Op}
    {v : V} {v' : Nat} (hv : VR w v.2 v.1 v') (hc : cput p c n o v = some c2) :
    ∃ s2, putOp w p s n o v' = some s2 ∧ SR w p c2 s2 := by
  cases o with
  | reg r => exact ⟨_, rfl, setReg_sound h hv hc⟩
  | imm x => cases hc
  | mem m =>
    simp only [cput] at hc
    split at hc
    · cases hc
    · rename_i a ha
      exact store_sound f h (addr_sound h ha) hv hc

end OutputCheck
