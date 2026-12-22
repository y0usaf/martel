namespace Leash.ArithRules

def InRange (n : Int) : Prop := -2 ^ 63 ≤ n ∧ n ≤ 2 ^ 63 - 1

instance (n : Int) : Decidable (InRange n) := inferInstanceAs (Decidable (_ ∧ _))

structure Wraps (exact v : Int) : Prop where
  range : InRange v
  same : v % 2 ^ 64 = exact % 2 ^ 64

structure Divides (a b q r : Int) : Prop where
  whole : a = b * q + r
  small : r.natAbs < b.natAbs
  sign : r = 0 ∨ (r < 0 ↔ a < 0)

inductive Op where
  | add | sub | mul | div | mod

def Gives : Op → Int → Int → Int → Prop
  | .add, a, b, v => Wraps (a + b) v
  | .sub, a, b, v => Wraps (a - b) v
  | .mul, a, b, v => Wraps (a * b) v
  | .div, a, b, v => ∃ q r, Divides a b q r ∧ Wraps q v
  | .mod, a, b, v => ∃ q, Divides a b q v

def Refuses : Op → Int → Prop
  | .div, b | .mod, b => b = 0
  | _, _ => False

theorem wraps_one {t v w : Int} (hv : Wraps t v) (hw : Wraps t w) : v = w := by
  obtain ⟨⟨_, _⟩, _⟩ := hv
  obtain ⟨⟨_, _⟩, _⟩ := hw
  omega

theorem wraps_some (t : Int) : Wraps t ((t + 2 ^ 63) % 2 ^ 64 - 2 ^ 63) :=
  ⟨⟨by omega, by omega⟩, by omega⟩

theorem divides_one {a b q r q' r' : Int} (h : Divides a b q r) (h' : Divides a b q' r') : q = q' ∧ r = r' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have e : b * (q - q') = r' - r := by rw [Int.mul_sub]; omega
  have hq : q - q' = 0 := by
    refine Decidable.byContradiction fun hne => ?_
    have hle : b.natAbs * 1 ≤ b.natAbs * (q - q').natAbs := Nat.mul_le_mul_left _ (by omega)
    rw [← Int.natAbs_mul, e] at hle
    omega
  rw [hq, Int.mul_zero] at e
  omega

theorem divides_some {a b : Int} (hb : b ≠ 0) : Divides a b (a.tdiv b) (a.tmod b) := by
  refine ⟨(Int.mul_tdiv_add_tmod a b).symm, ?_, ?_⟩
  · rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  · rcases Int.lt_or_le a 0 with ha | ha
    · have h := Int.tmod_nonneg b (show 0 ≤ -a by omega)
      rw [Int.neg_tmod] at h
      omega
    · have h := Int.tmod_nonneg b ha
      omega

theorem one_answer {op : Op} {a b v w : Int} (hv : Gives op a b v) (hw : Gives op a b w) : v = w := by
  cases op with
  | add | sub | mul => exact wraps_one hv hw
  | div =>
    obtain ⟨q, r, hd, hv⟩ := hv
    obtain ⟨q', r', hd', hw⟩ := hw
    rw [(divides_one hd hd').1] at hv
    exact wraps_one hv hw
  | mod =>
    obtain ⟨q, hd⟩ := hv
    obtain ⟨q', hd'⟩ := hw
    exact (divides_one hd hd').2

theorem refused_has_no_answer {op : Op} {a b v : Int} (h : Refuses op b) : ¬ Gives op a b v := by
  cases op with
  | add | sub | mul => exact h.elim
  | div => rintro ⟨q, r, hd, _⟩; have := hd.small; simp only [Refuses] at h; omega
  | mod => rintro ⟨q, hd⟩; have := hd.small; simp only [Refuses] at h; omega

theorem answer_in_range {op : Op} {a b v : Int} (ha : InRange a) (h : Gives op a b v) : InRange v := by
  cases op with
  | add | sub | mul => exact h.range
  | div => obtain ⟨_, _, _, h⟩ := h; exact h.range
  | mod =>
    obtain ⟨q, hd⟩ := h
    have hb : b ≠ 0 := by have := hd.small; omega
    rw [(divides_one hd (divides_some hb)).2]
    obtain ⟨h1, h2⟩ := ha
    have hle : (a.tmod b).natAbs ≤ a.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
    have hs := (divides_some (a := a) hb).sign
    unfold InRange
    omega

theorem exactly_one (op : Op) {a b : Int} (ha : InRange a) (h : ¬ Refuses op b) :
    ∃ v, InRange v ∧ Gives op a b v ∧ ∀ w, Gives op a b w → w = v := by
  have some : ∃ v, Gives op a b v := by
    cases op with
    | add | sub | mul => exact ⟨_, wraps_some _⟩
    | div => exact ⟨_, _, _, divides_some h, wraps_some _⟩
    | mod => exact ⟨_, _, divides_some h⟩
  obtain ⟨v, hv⟩ := some
  exact ⟨v, answer_in_range ha hv, hv, fun _ hw => one_answer hw hv⟩

theorem parts_make_the_whole {a b v r : Int} (hv : Gives .div a b v) (hr : Gives .mod a b r) :
    ∃ q, Wraps q v ∧ a = b * q + r := by
  obtain ⟨q, r', hd, hw⟩ := hv
  obtain ⟨q', hd'⟩ := hr
  exact ⟨q, hw, (divides_one hd hd').2 ▸ hd.whole⟩

theorem rounds_toward_zero {a b q r : Int} (h : Divides a b q r) : (b * q).natAbs ≤ a.natAbs := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases Decidable.em (q = 0) with hq | hq
  · rw [hq, Int.mul_zero]
    omega
  · have hle : b.natAbs * 1 ≤ b.natAbs * q.natAbs := Nat.mul_le_mul_left _ (by omega)
    rw [← Int.natAbs_mul] at hle
    omega

theorem smallest_by_minus_one : Gives .div (-2 ^ 63) (-1) (-2 ^ 63) :=
  ⟨2 ^ 63, 0, ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide⟩, by decide⟩

theorem remainder_by_minus_one (a : Int) : Gives .mod a (-1) 0 :=
  ⟨-a, by omega, by decide, .inl rfl⟩

end Leash.ArithRules
