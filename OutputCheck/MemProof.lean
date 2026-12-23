import OutputCheck.Check
import OutputCheck.StoreProof

namespace OutputCheck

theorem or_shift (b r : Nat) (h : b < 256) : b ||| (r <<< 8) = b + 256 * r := by
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 8) (b := b) (by simpa using h) r
  rw [Nat.or_comm, ← this, Nat.shiftLeft_eq]
  omega

theorem low_byte (v : Nat) : v &&& 255 = v % 256 := Nat.and_two_pow_sub_one_eq_mod v 8

theorem byte_of (v j : Nat) : (v >>> (8 * (j + 1))) &&& 255 = ((v / 256) >>> (8 * j)) &&& 255 := by
  rw [show v / 256 = v >>> 8 from (Nat.shiftRight_eq_div_pow v 8).symm, ← Nat.shiftRight_add]
  congr 2
  omega

theorem slow_unique (bg : Nat → Nat) (m : Mem) : ∀ (n a v : Nat), v < 256 ^ n →
    (∀ i, i < n → readByte bg m (a + i) = (v >>> (8 * i)) &&& 255) → readBytesSlow bg m a n = v := by
  intro n
  induction n with
  | zero => intro a v h _; simp [readBytesSlow] at *; omega
  | succ k ih =>
    intro a v h hb
    have h0 := hb 0 (by omega)
    simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero, low_byte] at h0
    have hr : readBytesSlow bg m (a + 1) k = v / 256 := by
      apply ih
      · rw [Nat.pow_succ] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      · intro i hi
        have := hb (i + 1) (by omega)
        rw [show a + 1 + i = a + (i + 1) by omega, this, byte_of]
    unfold readBytesSlow
    rw [h0, hr, or_shift _ _ (Nat.mod_lt _ (by decide))]
    omega

theorem slow_congr (bg bg' : Nat → Nat) (m m' : Mem) : ∀ (n a a' : Nat),
    (∀ i, i < n → readByte bg m (a + i) = readByte bg' m' (a' + i)) →
    readBytesSlow bg m a n = readBytesSlow bg' m' a' n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ k ih =>
    intro a a' h
    unfold readBytesSlow
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, ih (a + 1) (a' + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show a + 1 + i = a + (i + 1) by omega, show a' + 1 + i = a' + (i + 1) by omega]
      exact this)]

theorem and_lt (x y : Nat) : x &&& y ≤ y := Nat.and_le_right

theorem word_lt (m : Mem) (a w v : Nat) (h : memGetWord m a w = some v) : v < 256 ^ w := by
  unfold memGetWord at h
  by_cases hz : wmask w = 0
  · simp [hz] at h
  have hz' : (wmask w == 0) = false := by simp [hz]
  simp only [hz', Bool.false_eq_true, ite_false] at h
  split at h
  · split at h
    · cases h
      refine Nat.lt_of_le_of_lt Nat.and_le_right ?_
      unfold wmask at hz ⊢
      split at hz <;> first | decide | exact absurd rfl hz
    · cases h
  · cases h

theorem memGet_byte_ne (m : Mem) (a x : Nat) (h : memGet m a = x &&& 255) : memGet m a ≠ 256 := by
  have : x &&& 255 ≤ 255 := Nat.and_le_right
  omega

theorem readByte_of_get (bg : Nat → Nat) (m : Mem) (a x : Nat) (h : memGet m a = x &&& 255) :
    readByte bg m a = x &&& 255 := by
  have h1 : (x &&& 255 == 256) = false := by
    have : x &&& 255 ≤ 255 := Nat.and_le_right
    simp only [beq_eq_false_iff_ne]
    omega
  simp only [readByte, h, h1, Bool.false_eq_true, ite_false]

theorem readBytes_slow (bg : Nat → Nat) (m : Mem) (a n : Nat) : readBytes bg m a n = readBytesSlow bg m a n := by
  unfold readBytes
  split
  · rename_i v h
    symm
    apply slow_unique
    · exact word_lt m a n v h
    · intro i hi
      exact readByte_of_get _ _ _ _ (memGetWord_get m a n v i h hi)
  · rfl

theorem alter_byte (m : Mem) (a v b : Nat) :
    memGet (pageAlter m (a >>> 10) (a &&& 1023) 1 v) b = if b = a then v &&& 255 else memGet m b := by
  have h : memWriteWord m a 1 v = some (pageAlter m (a >>> 10) (a &&& 1023) 1 v) := by
    have : a &&& 1023 ≤ 1023 := Nat.and_le_right
    have h2 : (a &&& 1023) + 1 ≤ 1024 := by omega
    simp [memWriteWord, wmask, h2]
  rw [memWriteWord_get m _ a 1 v b h]
  by_cases hb : b = a
  · subst hb
    simp
  · have : ¬ (a ≤ b ∧ b < a + 1) := by omega
    simp [hb, this]

theorem slow_get : ∀ (n : Nat) (m : Mem) (a v b : Nat), memGet (writeBytesSlow m a n v) b =
    if a ≤ b ∧ b < a + n then (v >>> (8 * (b - a))) &&& 255 else memGet m b := by
  intro n
  induction n with
  | zero => intro m a v b; simp [writeBytesSlow]; intro h1 h2; omega
  | succ k ih =>
    intro m a v b
    unfold writeBytesSlow
    rw [ih, alter_byte]
    by_cases h1 : b = a
    · subst h1
      have h2 : ¬ (b + 1 ≤ b ∧ b < b + 1 + k) := by omega
      have h3 : b ≤ b ∧ b < b + (k + 1) := by omega
      simp only [h2, h3, ite_false, ite_true, Nat.sub_self, Nat.mul_zero, Nat.shiftRight_zero, and_self]
      rw [Nat.and_assoc]
      rfl
    · by_cases h2 : a + 1 ≤ b ∧ b < a + 1 + k
      · have h3 : a ≤ b ∧ b < a + (k + 1) := by omega
        rw [ite_eq_left h2, ite_eq_left h3, show b - a = (b - (a + 1)) + 1 by omega, byte_of]
        rw [Nat.shiftRight_eq_div_pow v 8]
      · have h3 : ¬ (a ≤ b ∧ b < a + (k + 1)) := by omega
        rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h1]

theorem write_get (m : Mem) (a n v b : Nat) : memGet (writeBytes m a n v) b =
    if a ≤ b ∧ b < a + n then (v >>> (8 * (b - a))) &&& 255 else memGet m b := by
  unfold writeBytes
  split
  · rename_i m' h
    exact memWriteWord_get m m' a n v b h
  · exact slow_get n m a v b

theorem write_readByte (bg : Nat → Nat) (m : Mem) (a n v b : Nat) : readByte bg (writeBytes m a n v) b =
    if a ≤ b ∧ b < a + n then (v >>> (8 * (b - a))) &&& 255 else readByte bg m b := by
  have h := write_get m a n v b
  by_cases hc : a ≤ b ∧ b < a + n
  · rw [ite_eq_left hc] at h ⊢
    exact readByte_of_get _ _ _ _ h
  · rw [ite_eq_right hc] at h ⊢
    unfold readByte
    rw [h]

theorem write_readBytes (bg : Nat → Nat) (m : Mem) (a v : Nat) (h : v < 2 ^ 64) :
    readBytes bg (writeBytes m a 8 v) a 8 = v := by
  rw [readBytes_slow]
  apply slow_unique
  · exact h
  · intro i hi
    have hc : a ≤ a + i ∧ a + i < a + 8 := by omega
    rw [write_readByte, ite_eq_left hc, show a + i - a = i by omega]

theorem readBytes_other (bg : Nat → Nat) (m : Mem) (a n v b k : Nat) (h : b + k ≤ a ∨ a + n ≤ b) :
    readBytes bg (writeBytes m a n v) b k = readBytes bg m b k := by
  rw [readBytes_slow, readBytes_slow]
  apply slow_congr
  intro i hi
  have hc : ¬ (a ≤ b + i ∧ b + i < a + n) := by omega
  rw [write_readByte, ite_eq_right hc]

theorem slot_set (m : Mem) (a t b : Nat) (ht : t < 256) :
    slotAt (setSlot m a t) b = if b / 8 = a / 8 then t else slotAt m b := by
  have e : ∀ x, x >>> 3 = x / 8 := fun x => Nat.shiftRight_eq_div_pow x 3
  unfold setSlot
  by_cases hs : t = slotAt m a
  · have : (t == slotAt m a) = true := by simp [hs]
    rw [ite_eq_left this]
    by_cases hb : b / 8 = a / 8
    · rw [ite_eq_left hb, hs]
      simp only [slotAt, e, hb]
    · rw [ite_eq_right hb]
  · have : (t == slotAt m a) = false := by simp [hs]
    rw [this]
    simp only [Bool.false_eq_true, ite_false]
    unfold slotAt
    rw [alter_byte]
    simp only [e]
    by_cases hb : b / 8 = a / 8
    · simp only [ite_eq_left hb, low_byte, Nat.mod_eq_of_lt ht]
      have : (t == 256) = false := by simp; omega
      simp [this]
    · simp only [ite_eq_right hb]

theorem plainWord_spec (m : Mem) (a n i : Nat) (hn : n ≤ 8) (hi : i < n) (h : plainWord m a n = true) :
    slotAt m (a + i) = 0 := by
  have e : ∀ x, x >>> 3 = x / 8 := fun x => Nat.shiftRight_eq_div_pow x 3
  simp only [plainWord, Bool.and_eq_true, beq_iff_eq] at h
  have hc : (a + i) / 8 = a / 8 ∨ (a + i) / 8 = (a + n - 1) / 8 := by omega
  rcases hc with hc | hc
  · have : slotAt m (a + i) = slotAt m a := by simp only [slotAt, e, hc]
    rw [this, h.1]
  · have : slotAt m (a + i) = slotAt m (a + n - 1) := by simp only [slotAt, e, hc]
    rw [this, h.2]

theorem plain_spec (m : Mem) (a : Nat) : ∀ n i, i < n → plain m a n = true → slotAt m (a + i) = 0 := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hi h
    simp only [plain, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hk : i = k
    · subst hk; exact h.1
    · exact ih i (by omega) h.2

theorem written_spec (m : Mem) (a : Nat) : ∀ n i, i < n → written m a n = true → memGet m (a + i) ≠ 256 := by
  intro n
  induction n with
  | zero => intro i h; omega
  | succ k ih =>
    intro i hi h
    simp only [written, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    by_cases hk : i = k
    · subst hk; exact h.1
    · exact ih i (by omega) h.2

theorem writtenWord_spec (m : Mem) (a n i : Nat) (hi : i < n) (h : writtenWord m a n = true) :
    memGet m (a + i) ≠ 256 := by
  simp only [writtenWord, Bool.or_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨v, h⟩ | h
  · exact memGet_byte_ne _ _ _ (memGetWord_get m a n v i h hi)
  · exact written_spec m a n i hi h

end OutputCheck
