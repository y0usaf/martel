import OutputCheck.Store

namespace OutputCheck

theorem forceNat_eq (n : Nat) : forceNat n = n := by cases n <;> rfl

theorem pageFind_alter (m : Mem) (k off w v k' : Nat) :
    pageFind (pageAlter m k off w v) k' =
      if k' = k then
        ((pageFind m k).1 ^^^ ((((pageFind m k).1 >>> (8 * off)) &&& wmask w ^^^ (v &&& wmask w)) <<< (8 * off)),
          (pageFind m k).2 ||| (bmask w <<< off))
      else pageFind m k' := by
  induction m with
  | nil =>
    by_cases h : k' = k <;> simp [pageAlter, pageFind, forceNat_eq, h]
  | cons p rest ih =>
    by_cases hp : k = p.key
    · by_cases h : k' = k
      · simp [pageAlter, pageFind, forceNat_eq, hp, h]
      · have h2 : ¬ k' = p.key := by rw [← hp]; exact h
        simp [pageAlter, pageFind, forceNat_eq, hp, h2]
    · by_cases h : k' = p.key
      · have h3 : ¬ p.key = k := fun e => hp e.symm
        simp [pageAlter, pageFind, hp, h, h3]
      · simp [pageAlter, pageFind, hp, h, ih]

theorem bit_and_one (x o : Nat) : ((x >>> o) &&& 1 == 0) = !x.testBit o := by
  simp only [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x >>> o) with h | h <;> rw [h] <;> rfl

theorem bmask_bit (w j : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    (bmask w).testBit j = decide (j < w) := by
  rcases hw with h | h | h | h <;> subst h
  · exact Nat.testBit_two_pow_sub_one 1 j
  · exact Nat.testBit_two_pow_sub_one 2 j
  · exact Nat.testBit_two_pow_sub_one 4 j
  · exact Nat.testBit_two_pow_sub_one 8 j

theorem wmask_bit (w j : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    (wmask w).testBit j = decide (j < 8 * w) := by
  rcases hw with h | h | h | h <;> subst h
  · exact Nat.testBit_two_pow_sub_one 8 j
  · exact Nat.testBit_two_pow_sub_one 16 j
  · exact Nat.testBit_two_pow_sub_one 32 j
  · exact Nat.testBit_two_pow_sub_one 64 j

theorem byte_bit (x o i : Nat) :
    ((x >>> (8 * o)) &&& 0xff).testBit i = (x.testBit (8 * o + i) && decide (i < 8)) := by
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  rw [show (0xff : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem memGet_pageAlter (m : Mem) (k off w v a : Nat) (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) :
    memGet (pageAlter m k off w v) a =
      if a >>> 10 = k ∧ off ≤ a &&& 1023 ∧ a &&& 1023 < off + w then
        (v >>> (8 * ((a &&& 1023) - off))) &&& 0xff
      else memGet m a := by
  unfold memGet
  simp only [pageFind_alter, bit_and_one]
  by_cases hk : a >>> 10 = k
  · subst hk
    generalize a &&& 1023 = o
    simp only [ite_true, true_and, Nat.testBit_or, Nat.testBit_shiftLeft, bmask_bit _ _ hw]
    by_cases hin : off ≤ o ∧ o < off + w
    · have h2 : o - off < w := by omega
      simp only [hin, h2, decide_true, Bool.and_self, Bool.or_true, Bool.not_true,
        Bool.false_eq_true, ite_false, and_self, ite_true]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [byte_bit, byte_bit]
      by_cases hi : i < 8
      · have e1 : 8 * off ≤ 8 * o + i := by omega
        have e2 : 8 * o + i - 8 * off < 8 * w := by omega
        have e3 : 8 * off + (8 * o + i - 8 * off) = 8 * o + i := by omega
        have e4 : 8 * (o - off) + i = 8 * o + i - 8 * off := by omega
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
          wmask_bit _ _ hw, e1, e2, e3, e4, decide_true, Bool.and_true, Bool.true_and]
        cases (pageFind m (a >>> 10)).fst.testBit (8 * o + i) <;>
          cases v.testBit (8 * o + i - 8 * off) <;> rfl
      · simp [hi]
    · have hm : (decide (o ≥ off) && decide (o - off < w)) = false := by
        by_cases h1 : off ≤ o
        · have : ¬ o - off < w := by omega
          simp [this]
        · simp [h1]
      simp only [hm, hin, Bool.or_false, ite_false]
      split
      · rfl
      · apply Nat.eq_of_testBit_eq
        intro i
        rw [byte_bit, byte_bit]
        by_cases hi : i < 8
        · simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and, wmask_bit _ _ hw]
          by_cases h1 : 8 * off ≤ 8 * o + i
          · have h2 : ¬ 8 * o + i - 8 * off < 8 * w := by omega
            simp [h2]
          · simp [h1]
        · simp [hi]
  · simp [hk]

theorem memWriteWord_get (m m' : Mem) (a w v b : Nat) (h : memWriteWord m a w v = some m') :
    memGet m' b = if a ≤ b ∧ b < a + w then (v >>> (8 * (b - a))) &&& 0xff else memGet m b := by
  unfold memWriteWord at h
  have hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
    by_cases h1 : w = 1
    · exact .inl h1
    by_cases h2 : w = 2
    · exact .inr (.inl h2)
    by_cases h4 : w = 4
    · exact .inr (.inr (.inl h4))
    by_cases h8 : w = 8
    · exact .inr (.inr (.inr h8))
    have hz : wmask w = 0 := by
      unfold wmask
      split <;> first | contradiction | rfl
    simp [hz] at h
  have hz : (wmask w == 0) = false := by rcases hw with h | h | h | h <;> subst h <;> rfl
  simp only [hz, Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i hfit
    cases h
    rw [memGet_pageAlter _ _ _ _ _ _ hw]
    have ea : a &&& 1023 = a % 1024 := Nat.and_two_pow_sub_one_eq_mod a 10
    have eb : b &&& 1023 = b % 1024 := Nat.and_two_pow_sub_one_eq_mod b 10
    rw [ea] at hfit
    rw [ea, eb, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    simp only [show (2 : Nat) ^ 10 = 1024 from rfl]
    by_cases hc : a ≤ b ∧ b < a + w
    · have h1 : b / 1024 = a / 1024 ∧ a % 1024 ≤ b % 1024 ∧ b % 1024 < a % 1024 + w := by omega
      have h2 : b % 1024 - a % 1024 = b - a := by omega
      simp only [hc, h1, h2, and_self, ite_true]
    · have h1 : ¬ (b / 1024 = a / 1024 ∧ a % 1024 ≤ b % 1024 ∧ b % 1024 < a % 1024 + w) := by omega
      simp only [hc, h1, ite_false]
  · cases h

theorem memGetWord_get (m : Mem) (a w v j : Nat) (h : memGetWord m a w = some v) (hj : j < w) :
    memGet m (a + j) = (v >>> (8 * j)) &&& 0xff := by
  unfold memGetWord at h
  by_cases hz : wmask w = 0
  · simp [hz] at h
  have hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 := by
    unfold wmask at hz
    split at hz <;> simp_all
  have hz' : (wmask w == 0) = false := by simp [hz]
  simp only [hz', Bool.false_eq_true, ite_false] at h
  have ea : a &&& 1023 = a % 1024 := Nat.and_two_pow_sub_one_eq_mod a 10
  split at h
  · rename_i hfit
    split at h
    · rename_i hp
      cases h
      rw [ea] at hfit hp
      have e1 : (a + j) >>> 10 = a >>> 10 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        simp only [show (2 : Nat) ^ 10 = 1024 from rfl]
        omega
      have e2 : (a + j) &&& 1023 = a % 1024 + j := by
        rw [Nat.and_two_pow_sub_one_eq_mod (a + j) 10]
        simp only [show (2 : Nat) ^ 10 = 1024 from rfl]
        omega
      have hb : (pageFind m (a >>> 10)).2.testBit (a % 1024 + j) = true := by
        have hq := congrArg (fun x => Nat.testBit x j) (eq_of_beq hp)
        simp only [Nat.testBit_and, Nat.testBit_shiftRight, bmask_bit _ _ hw, hj, decide_true,
          Bool.and_true] at hq
        exact hq
      unfold memGet
      simp only [e1, e2, bit_and_one, hb, Bool.not_true, Bool.false_eq_true, ite_false, ea]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [byte_bit, byte_bit, Nat.testBit_and, Nat.testBit_shiftRight, wmask_bit _ _ hw]
      by_cases hi : i < 8
      · have h1 : 8 * j + i < 8 * w := by omega
        have h2 : 8 * (a % 1024) + (8 * j + i) = 8 * (a % 1024 + j) + i := by omega
        simp [h1, h2]
      · simp [hi]
    · cases h
  · cases h

end OutputCheck
