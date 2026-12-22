import Cleanker.Token

namespace Cleanker.Meaning

open Cleanker.Core

def isSp (b : UInt8) : Bool := b == 32 || b == 9 || b == 10 || b == 13 || b == 11 || b == 12

def slice (d : ByteArray) (a z : Nat) : Bytes := (d.extract a z).data.toList

def allBlank (t : Bytes) : Bool := t.all isSp

def trimEnd (t : Bytes) : Bytes := (t.reverse.dropWhile isSp).reverse

def edgeSpace : Option UInt8 → Bool
  | some b => b == 32 || b == 9
  | none => false

def gap (left right : Bytes) : Bytes :=
  if allBlank left || allBlank right || edgeSpace left.getLast? || edgeSpace right.head? then [] else [32]

structure Cut where
  s : Nat
  e : Nat
  rep : ByteArray := ByteArray.empty

def Fits (d : ByteArray) : Nat → List Cut → Prop
  | _, [] => True
  | p, c :: cs => p ≤ c.s ∧ c.s < c.e ∧ c.e ≤ d.size ∧ Fits d c.e cs

instance decFits (d : ByteArray) : (p : Nat) → (cs : List Cut) → Decidable (Fits d p cs)
  | _, [] => isTrue trivial
  | p, c :: cs =>
    have := decFits d c.e cs
    inferInstanceAs (Decidable (p ≤ c.s ∧ c.s < c.e ∧ c.e ≤ d.size ∧ Fits d c.e cs))

def EndsCr (d : ByteArray) (p : Nat) (cr : Bool) : Prop :=
  ∃ e, LineEnd d p e ∧ cr = decide (e ≠ 0 ∧ byte d (e - 1) = 13)

def LooseCr (d : ByteArray) (G : Nat → Bool) (p : Nat) (cr : Bool) : Prop :=
  ∃ e, LineEnd d p e ∧ cr = decide (e ≠ 0 ∧ byte d (e - 1) = 13 ∧ G (e - 1) = false ∧ (G e = false ∨ p < e))

def firm (d : ByteArray) (G : Nat → Bool) (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if G (p + n) = true ∨ isSp (byte d (p + n)) = false then n + 1 else firm d G p n

theorem firm_covers {d G p} (n : Nat) : firm d G p n ≤ n ∧
    (∀ t, firm d G p n ≤ t → t < n → G (p + t) = false ∧ isSp (byte d (p + t)) = true) ∧
    (firm d G p n ≠ 0 → G (p + (firm d G p n - 1)) = true ∨ isSp (byte d (p + (firm d G p n - 1))) = false) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => absurd rfl h⟩
  | succ n ih =>
    unfold firm
    split
    · rename_i h; exact ⟨Nat.le_refl _, fun t h1 h2 => by omega, fun _ => h⟩
    · rename_i h
      simp only [not_or, Bool.not_eq_true, Bool.not_eq_false] at h
      refine ⟨by omega, fun t h1 h2 => ?_, ih.2.2⟩
      by_cases e : t = n
      · exact e ▸ h
      · exact ih.2.1 t h1 (by omega)

def lead (front inner back : Nat) : Nat := if back = 0 then inner else front + back

theorem lead_covers {front inner back : Nat} (h : inner ≤ front) :
    inner ≤ lead front inner back ∧ back ≤ lead front inner back - front ∧ lead front inner back ≤ front + back := by
  unfold lead; split <;> omega

structure Row where
  text : Bytes
  touched : Bool
  cr : Bool
  start : Nat
  next : Nat
  rest : List Cut
  keep : Nat
  nl : Bool

inductive RowOf (d : ByteArray) (G : Nat → Bool) : Nat → Nat → List Cut → Row → Prop where
  | stop {st p cs e cr} : LineEnd d p e → (∀ c, cs.head? = some c → e < c.s) → LooseCr d G p cr →
      RowOf d G st p cs ⟨slice d p e, decide (st ≠ p), cr, e + 1, e + 1, cs, firm d G p (e - p), G e⟩
  | replace {st p c cs e st' w cr} : LineEnd d p e → c.s ≤ e → c.rep.data.toList ≠ [] → LineOf d c.e st' → RowOf d G st' c.e cs w →
      EndsCr d p cr →
      RowOf d G st p (c :: cs) { w with
        text := slice d p c.s ++ c.rep.data.toList ++ w.text, touched := true, cr := if e < c.e ∧ w.nl = false then cr else w.cr
        keep := lead (c.s - p + c.rep.size) (lead (c.s - p) (firm d G p (c.s - p)) (firm c.rep (fun _ => false) 0 c.rep.size)) w.keep }
  | remove {st p c cs e st' w} : LineEnd d p e → c.s ≤ e → c.rep.data.toList = [] → (c.e ≤ e ∨ allBlank (slice d st c.s) = true) →
      LineOf d c.e st' → RowOf d G st' c.e cs w →
      RowOf d G st p (c :: cs) { w with
        text := slice d p c.s ++ gap (slice d st c.s) w.text ++ w.text, touched := true
        keep := lead (c.s - p + (gap (slice d st c.s) w.text).length) (firm d G p (c.s - p)) w.keep }
  | split {st p c cs e st' cr} : LineEnd d p e → c.s ≤ e → c.rep.data.toList = [] → e < c.e → allBlank (slice d st c.s) = false →
      LineOf d c.e st' → EndsCr d p cr →
      RowOf d G st p (c :: cs) ⟨slice d p c.s, true, cr, st', c.e, cs, firm d G p (c.s - p), false⟩

def Row.shown (w : Row) : Bytes :=
  if w.touched = true then w.text.take w.keep ++ (if w.cr = true then [13] else []) else w.text

def Row.holds (w : Row) : Bool := w.keep != 0 || w.nl

inductive Lines (d : ByteArray) (G : Nat → Bool) : Nat → Nat → List Cut → Bool → List (Bytes × Bool) → Prop where
  | done {st p nl} : d.size < p → Lines d G st p [] nl (if nl = true then [([], false)] else [])
  | keep {st p cs nl w ts} : p ≤ d.size → RowOf d G st p cs w → Lines d G w.start w.next w.rest w.nl ts →
      Lines d G st p cs nl ((w.shown, w.holds) :: ts)
  | dropBlank {st p cs nl w ts} : p ≤ d.size → RowOf d G st p cs w → allBlank w.text = true → w.holds = false →
      Lines d G w.start w.next w.rest nl ts → Lines d G st p cs nl ts

def joinLines : List Bytes → Bytes
  | [] => []
  | [t] => t
  | t :: ts => t ++ 10 :: joinLines ts

def Tidied (d : ByteArray) (P : Nat → Prop) (cs : List Cut) (new : ByteArray) : Prop :=
  (cs = [] ∧ new = d) ∨
    (cs ≠ [] ∧ ∃ G ts, (∀ t, G t = true ↔ P t) ∧ Lines d G 0 0 cs false ts ∧ new.data.toList = joinLines (ts.map (·.1)))

theorem ends_cr_unique {d p} : Unique (EndsCr d p) := by
  rintro a b ⟨e, h, rfl⟩ ⟨e', h', rfl⟩
  cases while_unique _ _ h h'; rfl

theorem loose_cr_unique {d G p} : Unique (LooseCr d G p) := by
  rintro a b ⟨e, h, rfl⟩ ⟨e', h', rfl⟩
  cases while_unique _ _ h h'; rfl

theorem row_unique {d G st p cs} : Unique (RowOf d G st p cs) := by
  intro a b ha
  induction ha generalizing b with
  | stop h1 h2 h3 => intro hb; cases hb with
    | stop g1 g2 g3 => cases while_unique _ _ h1 g1; cases loose_cr_unique _ _ h3 g3; rfl
    | replace g1 g2 | remove g1 g2 | split g1 g2 => cases while_unique _ _ h1 g1; have := h2 _ rfl; omega
  | replace h1 h2 h3 h4 _ h6 ih => intro hb; cases hb with
    | stop g1 g2 => cases while_unique _ _ h1 g1; have := g2 _ rfl; omega
    | replace g1 g2 g3 g4 g5 g6 => cases while_unique _ _ h1 g1; cases line_unique _ _ h4 g4; cases ends_cr_unique _ _ h6 g6; rw [ih _ g5]
    | remove _ _ g3 | split _ _ g3 => exact absurd g3 h3
  | remove h1 h2 h3 h4 h5 _ ih => intro hb; cases hb with
    | stop g1 g2 => cases while_unique _ _ h1 g1; have := g2 _ rfl; omega
    | replace _ _ g3 => exact absurd h3 g3
    | remove g1 g2 g3 g4 g5 g6 => cases line_unique _ _ h5 g5; rw [ih _ g6]
    | split g1 g2 g3 g4 g5 =>
      cases while_unique _ _ h1 g1
      rcases h4 with h4 | h4
      · omega
      · rw [h4] at g5; cases g5
  | split h1 h2 h3 h4 h5 h6 h7 => intro hb; cases hb with
    | stop g1 g2 => cases while_unique _ _ h1 g1; have := g2 _ rfl; omega
    | replace _ _ g3 => exact absurd h3 g3
    | remove g1 g2 g3 g4 =>
      cases while_unique _ _ h1 g1
      rcases g4 with g4 | g4
      · omega
      · rw [g4] at h5; cases h5
    | split _ _ _ _ _ g6 g7 => cases line_unique _ _ h6 g6; cases ends_cr_unique _ _ h7 g7; rfl

def solid (ts : List (Bytes × Bool)) : List (Bytes × Bool) := ts.filter (·.2)

theorem lines_unique {d G st p cs m n a b} (ha : Lines d G st p cs m a) (hb : Lines d G st p cs n b) : solid a = solid b := by
  induction ha generalizing n b with
  | done h => cases hb with
    | done => simp only [solid]; split <;> split <;> rfl
    | keep g | dropBlank g => omega
  | keep h1 h2 _ ih => cases hb with
    | done => omega
    | keep g1 g2 g3 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons]; rw [show List.filter _ _ = _ from ih g3]; rfl
    | dropBlank g1 g2 g3 g4 g5 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons, g4]; exact ih g5
  | dropBlank h1 h2 _ h4 _ ih => cases hb with
    | done => omega
    | keep g1 g2 g3 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons, h4]; exact ih g3
    | dropBlank g1 g2 g3 g4 g5 => cases row_unique _ _ h2 g2; exact ih g5

end Cleanker.Meaning
