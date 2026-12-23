import OutputCheck.Sound

namespace OutputCheck

theorem mw_le {n : Nat} (h : n ≤ 8) : mw n < 2 ^ 64 := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with e | e | e | e | e | e | e | e | e <;> subst e <;> decide

theorem and_mw_lt {n x : Nat} (h : n ≤ 8) : x &&& mw n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (mw_le h)

theorem alu_lt {op : Alu} {n a b : Nat} (hn : n ≤ 8) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (alu op n a b).1 < 2 ^ 64 := by
  cases op
  · exact and_mw_lt hn
  · exact and_mw_lt hn
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
  · exact Nat.xor_lt_two_pow ha hb
  · exact Nat.or_lt_two_pow ha hb
  · exact ha

theorem inside_spec {w : World} {p : Prog} {m : Bool} {a : V} {a' : Nat} (f : Facts w p) (ha : VR w a.2 a.1 a')
    (h : inside p m a = true) : a.1 < 2 ^ 47 ∧ a' < 2 ^ 47 ∧ 0x10000 ≤ a.1 ∧ 0x10000 ≤ a' ∧
      a' + base0 a.2 = a.1 + base w a.2 := by
  simp only [inside, Bool.and_eq_true] at h
  have hm := region_move f h.2 ha
  have hl := region_low f h.2
  rw [← hm] at hl
  omega

theorem sub_flags {a b a' b' : Nat} (ha : a < 2 ^ 47) (hb : b < 2 ^ 47) (ha' : a' < 2 ^ 47) (hb' : b' < 2 ^ 47)
    (h : a + b' = a' + b) : alu .sub 8 a b = alu .sub 8 a' b' ∧ (alu .cmp 8 a b).2 = (alu .cmp 8 a' b').2 ∧
      (alu .sub 8 a b).1 < 2 ^ 64 := by
  have e : (a + mw 8 + 1 - b) &&& mw 8 = (a' + mw 8 + 1 - b') &&& mw 8 := by
    have := and_m64 (a + mw 8 + 1 - b)
    have := and_m64 (a' + mw 8 + 1 - b')
    simp only [m64, mw] at *
    omega
  have e1 : Nat.blt a b = Nat.blt a' b' := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, Nat.blt_eq]; omega
  have hn : ∀ x, x < 2 ^ 47 → Nat.ble (mh 8) x = false := by
    intro x hx
    rw [← Bool.not_eq_true, Nat.ble_eq]; simp only [mh]; omega
  have hf : flagsSub 8 a b = flagsSub 8 a' b' := by
    simp only [flagsSub, e, e1, hn a ha, hn b hb, hn a' ha', hn b' hb']
  refine ⟨?_, ?_, and_mw_lt (by omega)⟩
  · simp only [alu, e, hf]
  · simp only [alu, hf]

theorem cmp_small {a a' b : Nat} (ha : a < 2 ^ 47) (ha' : a' < 2 ^ 47) (h1 : 0x10000 ≤ a) (h2 : 0x10000 ≤ a')
    (hb : b < 4096 ∨ (m64 - 4096 < b ∧ b < 2 ^ 64)) : (alu .cmp 8 a b).2 = (alu .cmp 8 a' b).2 := by
  have key : ∀ x, x < 2 ^ 47 → 0x10000 ≤ x → flagsSub 8 x b =
      if b < 4096 then ⟨false, false, false, false⟩ else ⟨true, false, false, false⟩ := by
    intro x hx hx1
    have hr : (x + mw 8 + 1 - b) &&& mw 8 = (x + 2 ^ 64 - b) % 2 ^ 64 := by
      have := and_m64 (x + mw 8 + 1 - b)
      simp only [m64, mw] at *
      omega
    simp only [m64] at hb
    have hr2 : 0 < (x + 2 ^ 64 - b) % 2 ^ 64 ∧ (x + 2 ^ 64 - b) % 2 ^ 64 < 2 ^ 63 := by omega
    have e1 : Nat.ble (mh 8) x = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; simp only [mh]; omega
    have e2 : Nat.ble (mh 8) ((x + 2 ^ 64 - b) % 2 ^ 64) = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; simp only [mh]; omega
    have e3 : ((x + 2 ^ 64 - b) % 2 ^ 64 == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
    simp only [flagsSub, hr, e1, e2, e3, bne_self_eq_false, Bool.and_false]
    by_cases h4 : b < 4096
    · have : Nat.blt x b = false := by rw [← Bool.not_eq_true, Nat.blt_eq]; omega
      rw [ite_eq_left h4, this]
    · have : Nat.blt x b = true := by rw [Nat.blt_eq]; omega
      rw [ite_eq_right h4, this]
  simp only [alu]
  rw [key a ha h1, key a' ha' h2]

theorem align_pow (t : Nat) : alignOf t = 0 ∨ (∃ k, alignOf t = 2 ^ k ∧ k ≤ 12) := by
  unfold alignOf
  split
  · exact Or.inr ⟨4, rfl, by omega⟩
  · exact Or.inr ⟨12, rfl, by omega⟩
  · exact Or.inr ⟨0, rfl, by omega⟩
  · exact Or.inl rfl

theorem align_mod {w : World} {p : Prog} (f : Facts w p) {t v v' : Nat} (h : VR w t v v') (ha : alignOf t ≠ 0) :
    v % alignOf t = v' % alignOf t := by
  have l1 := f.l.sp_aligned
  have l2 := f.l.mmap_aligned
  unfold alignOf at *
  split at ha <;> simp only [VR, base, base0, sp0, mmap0, strs0] at h ⊢
  · omega
  · omega
  · omega
  · exact absurd rfl ha

theorem and_low {w : World} {p : Prog} (f : Facts w p) {t v v' b : Nat} (h : VR w t v v') (hb : b < alignOf t) :
    v &&& b = v' &&& b := by
  have hm := align_mod f h (by omega)
  rcases align_pow t with e | ⟨k, e, _⟩
  · omega
  · rw [e] at hm hb
    have hb2 : (2 ^ k - 1) &&& b = b := by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb]
    rw [← hb2, ← Nat.and_assoc, ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, hm]

theorem add_or {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x &&& y = 0) : x + y = x ||| y := by
  have mx : x % 2 ^ 65 = x := Nat.mod_eq_of_lt (by omega)
  have my : y % 2 ^ 65 = y := Nat.mod_eq_of_lt (by omega)
  have e := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero (BitVec.ofNat 65 x) (BitVec.ofNat 65 y) (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mx, my, h]
    rfl))
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, mx, my] at e
  omega

theorem and_split (a b : Nat) (ha : a < 2 ^ 64) : (a &&& b) + (a &&& ((2 ^ 64 - 1) ^^^ b)) = a := by
  have hd : (a &&& b) &&& (a &&& ((2 ^ 64 - 1) ^^^ b)) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hi : i < 64
    · simp only [hi, decide_true]
      cases a.testBit i <;> cases b.testBit i <;> rfl
    · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  have ho : (a &&& b) ||| (a &&& ((2 ^ 64 - 1) ^^^ b)) = a := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases hi : i < 64
    · simp only [hi, decide_true]
      cases a.testBit i <;> cases b.testBit i <;> rfl
    · have : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [this]
  rw [add_or (Nat.lt_of_le_of_lt Nat.and_le_left ha) (Nat.lt_of_le_of_lt Nat.and_le_left ha) hd, ho]

theorem and_high {w : World} {p : Prog} (f : Facts w p) {t v v' b : Nat} (h : VR w t v v') (ht : t < 4)
    (hb : m64 ^^^ b < alignOf t) : VR w t (v &&& b) (v' &&& b) := by
  have e := and_low f h hb
  have s1 := and_split v b h.1
  have s2 := and_split v' b h.2.1
  simp only [m64] at e
  simp only [Nat.reducePow, Nat.reduceSub] at s1 s2
  unfold VR at *
  omega

theorem alu_sound {w : World} {p : Prog} {m : Bool} (f : Facts w p) {op : Alu} {n t : Nat} {ok : Bool} {a b : V} {a' b' : Nat}
    (ha : VR w a.2 a.1 a') (hb : VR w b.2 b.1 b') (hc : aluTag p m op n a b = some (t, ok)) :
    (isCmp op = false → VR w t (alu op n a.1 b.1).1 (alu op n a' b').1) ∧
    (ok = true → (alu op n a.1 b.1).2 = (alu op n a' b').2) := by
  obtain ⟨a, ta⟩ := a
  obtain ⟨b, tb⟩ := b
  simp only at ha hb
  simp only [aluTag] at hc
  split at hc
  · cases hc
  rename_i hn
  simp only [Bool.not_eq_true', Bool.not_eq_false, Nat.ble_eq] at hn
  split at hc
  · rename_i h0
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨h1, h2⟩ := h0
    subst h1; subst h2
    cases hc
    rw [vr_eq ha, vr_eq hb]
    exact ⟨fun _ => vr_num (alu_lt hn ha.1 hb.1), fun _ => rfl⟩
  · split at hc
    case isFalse => cases hc
    rename_i h8
    simp only [beq_iff_eq] at h8
    subst h8
    split at hc
    · split at hc
      · cases hc
      · rename_i u hu
        cases hc
        refine ⟨fun _ => ?_, fun h => by cases h⟩
        simp only [alu, mw]
        have e := and_m64 (a + b)
        have e' := and_m64 (a' + b')
        simp only [m64] at e e'
        rw [e, e']
        simp only [addTag] at hu
        split at hu
        · rename_i h0
          simp only [beq_iff_eq] at h0
          subst h0
          cases hu
          rw [vr_eq hb]
          unfold VR at *; omega
        · split at hu
          · rename_i h0
            simp only [beq_iff_eq] at h0
            subst h0
            cases hu
            rw [vr_eq ha]
            unfold VR at *; omega
          · cases hu
    · split at hc
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨⟨hg, h1⟩, h2⟩ := hg
        subst hg
        cases hc
        have i1 := inside_spec f ha h1
        have i2 := inside_spec f hb h2
        simp only at i1 i2
        obtain ⟨s1, _, s3⟩ := sub_flags i1.1 i2.1 i1.2.1 i2.2.1 (by omega)
        rw [s1] at s3 ⊢
        exact ⟨fun _ => vr_num s3, fun _ => rfl⟩
      · split at hc
        · rename_i h0
          simp only [beq_iff_eq] at h0
          subst h0
          cases hc
          refine ⟨fun _ => ?_, fun h => by cases h⟩
          rw [vr_eq hb]
          simp only [alu, mw]
          have e := and_m64 (a + 18446744073709551615 + 1 - b)
          have e' := and_m64 (a' + 18446744073709551615 + 1 - b)
          simp only [m64] at e e'
          rw [e, e']
          unfold VR at *; omega
        · cases hc
    · refine ⟨fun h => by simp [isCmp] at h, ?_⟩
      intro _
      split at hc
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨⟨hg, h1⟩, h2⟩ := hg
        subst hg
        have i1 := inside_spec f ha h1
        have i2 := inside_spec f hb h2
        simp only at i1 i2
        exact (sub_flags i1.1 i2.1 i1.2.1 i2.2.1 (by omega)).2.1
      · split at hc
        · rename_i hg
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Nat.blt_eq] at hg
          obtain ⟨⟨h0, h1⟩, h2⟩ := hg
          subst h0
          have i1 := inside_spec f ha h2
          simp only at i1
          rw [vr_eq hb]
          have := hb.1
          exact cmp_small i1.1 i1.2.1 i1.2.2.1 i1.2.2.2.1 (by omega)
        · cases hc
    · split at hc
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hg
        obtain ⟨h0, h1⟩ := hg
        subst h0
        cases hc
        rw [vr_eq hb]
        simp only [alu, and_low f ha h1]
        exact ⟨fun _ => vr_num (Nat.lt_of_le_of_lt Nat.and_le_left ha.2.1), fun _ => by first | rfl | trivial⟩
      · split at hc
        · rename_i hg
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hg
          obtain ⟨h0, h1⟩ := hg
          subst h0
          cases hc
          rw [vr_eq hb]
          have ht : t < 4 := by
            unfold alignOf at h1
            split at h1 <;> omega
          exact ⟨fun _ => and_high f ha ht h1, fun h => by cases h⟩
        · cases hc
    · cases hc

theorem test_sound {w : World} {p : Prog} {m : Bool} (f : Facts w p) {n : Nat} {a b : V} {a' b' : Nat}
    (ha : VR w a.2 a.1 a') (hb : VR w b.2 b.1 b') (hc : testOk p m n a b = true) :
    flagsLogic n (a' &&& b') = flagsLogic n (a.1 &&& b.1) := by
  obtain ⟨a, ta⟩ := a
  obtain ⟨b, tb⟩ := b
  simp only at ha hb
  simp only [testOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h8, h⟩
  · subst h1; subst h2
    rw [vr_eq ha, vr_eq hb]
  · subst h8
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      have i1 := inside_spec f ha h3
      have i2 := inside_spec f hb h3
      simp only at i1 i2
      have e : b' = a' := by omega
      subst e
      rw [Nat.and_self, Nat.and_self]
      have key : ∀ x, x < 2 ^ 47 → 0x10000 ≤ x → flagsLogic 8 x = ⟨false, false, false, false⟩ := by
        intro x h1 h2
        have e1 : (x == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
        have e2 : Nat.ble (mh 8) x = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; simp only [mh]; omega
        simp only [flagsLogic, e1, e2]
      rw [key _ i1.1 i1.2.2.1, key _ i1.2.1 i1.2.2.2.1]
    · subst h1
      rw [vr_eq hb, and_low f ha h2]

theorem cond_sound {c : CSt} {s : Fl} {cc : Cc} (h : FR c.flOk c.ofOk c.fl s) (hc : ccOk c cc = true) :
    cond s cc = cond c.fl cc := by
  cases cc <;> simp only [ccOk, Bool.and_eq_true] at hc <;> simp only [cond]
  case l | g | le | ge =>
    obtain ⟨_, h2, h3, h4⟩ := h hc.1
    simp [h2, h3, h4 hc.2]
  all_goals
    obtain ⟨h1, h2, _, _⟩ := h hc
    simp [h1, h2]

end OutputCheck
