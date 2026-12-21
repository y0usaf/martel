namespace LeanGrep

def nl : UInt8 := 10

def byteAt (h : ByteArray) (j : Nat) : UInt8 :=
  if hj : j < h.size then h[j] else 0

theorem byteAt_of_lt {h : ByteArray} {j : Nat} (hj : j < h.size) : byteAt h j = h[j] := by
  simp [byteAt, hj]

def OccursAt (h p : ByteArray) (i : Nat) : Prop :=
  i + p.size ≤ h.size ∧ ∀ j, j < p.size → byteAt h (i + j) = byteAt p j

def NoNewline (p : ByteArray) : Prop :=
  ∀ j, j < p.size → byteAt p j ≠ nl

def IsLineStart (h : ByteArray) (t : Nat) : Prop :=
  t < h.size ∧ (t = 0 ∨ byteAt h (t - 1) = nl)

def IsLineEnd (h : ByteArray) (t e : Nat) : Prop :=
  t ≤ e ∧ e ≤ h.size ∧ (e = h.size ∨ byteAt h e = nl) ∧ ∀ k, t ≤ k → k < e → byteAt h k ≠ nl

def MatchingLine (h p : ByteArray) (t : Nat) : Prop :=
  IsLineStart h t ∧ ∃ i, t ≤ i ∧ OccursAt h p i ∧ ∀ k, t ≤ k → k < i + p.size → byteAt h k ≠ nl

def FirstFrom (h p : ByteArray) (lo : Nat) : Option Nat → Prop
  | some c => lo ≤ c ∧ OccursAt h p c ∧ ∀ j, lo ≤ j → j < c → ¬ OccursAt h p j
  | none => ∀ j, lo ≤ j → ¬ OccursAt h p j

def FirstIn (h p : ByteArray) (lo hi : Nat) : Option Nat → Prop
  | some c => lo ≤ c ∧ c < hi ∧ OccursAt h p c ∧ ∀ j, lo ≤ j → j < c → ¬ OccursAt h p j
  | none => ∀ j, lo ≤ j → j < hi → ¬ OccursAt h p j

theorem isLineEnd_unique {h : ByteArray} {t e e' : Nat}
    (h1 : IsLineEnd h t e) (h2 : IsLineEnd h t e') : e = e' := by
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  rcases Nat.lt_trichotomy e e' with hlt | heq | hgt
  · rcases c1 with c1 | c1
    · omega
    · exact absurd c1 (d2 e a1 hlt)
  · exact heq
  · rcases c2 with c2 | c2
    · omega
    · exact absurd c2 (d1 e' a2 hgt)

theorem lineStart_unique {h : ByteArray} {t t' e e' k : Nat}
    (s1 : IsLineStart h t) (l1 : IsLineEnd h t e) (k1 : t ≤ k) (k2 : k ≤ e)
    (s2 : IsLineStart h t') (l2 : IsLineEnd h t' e') (k3 : t' ≤ k) (k4 : k ≤ e') : t = t' := by
  rcases Nat.lt_trichotomy t t' with hlt | heq | hgt
  · rcases s2.2 with z | z
    · omega
    · exact absurd z (l1.2.2.2 (t' - 1) (by omega) (by omega))
  · exact heq
  · rcases s1.2 with z | z
    · omega
    · exact absurd z (l2.2.2.2 (t - 1) (by omega) (by omega))

end LeanGrep
