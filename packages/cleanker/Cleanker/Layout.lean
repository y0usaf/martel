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

structure Row where
  text : Bytes
  touched : Bool
  cr : Bool
  start : Nat
  next : Nat
  rest : List Cut

inductive RowOf (d : ByteArray) : Nat → Nat → List Cut → Row → Prop where
  | stop {st p cs e cr} : LineEnd d p e → (∀ c, cs.head? = some c → e < c.s) → EndsCr d p cr →
      RowOf d st p cs ⟨slice d p e, decide (st ≠ p), cr, e + 1, e + 1, cs⟩
  | replace {st p c cs e st' w cr} : LineEnd d p e → c.s ≤ e → c.rep.data.toList ≠ [] → LineOf d c.e st' → RowOf d st' c.e cs w →
      EndsCr d p cr → RowOf d st p (c :: cs) { w with text := slice d p c.s ++ c.rep.data.toList ++ w.text, touched := true, cr := cr }
  | remove {st p c cs e st' w} : LineEnd d p e → c.s ≤ e → c.rep.data.toList = [] → (c.e ≤ e ∨ allBlank (slice d st c.s) = true) →
      LineOf d c.e st' → RowOf d st' c.e cs w →
      RowOf d st p (c :: cs) { w with text := slice d p c.s ++ gap (slice d st c.s) w.text ++ w.text, touched := true }
  | split {st p c cs e st' cr} : LineEnd d p e → c.s ≤ e → c.rep.data.toList = [] → e < c.e → allBlank (slice d st c.s) = false →
      LineOf d c.e st' → EndsCr d p cr →
      RowOf d st p (c :: cs) ⟨slice d p c.s, true, cr, st', c.e, cs⟩

def Row.shown (w : Row) : Bytes :=
  if w.touched = true then trimEnd w.text ++ (if w.cr = true then [13] else []) else w.text

inductive Lines (d : ByteArray) : Nat → Nat → List Cut → List Bytes → Prop where
  | done {st p} : d.size < p → Lines d st p [] []
  | keep {st p cs w ts} : p ≤ d.size → RowOf d st p cs w → Lines d w.start w.next w.rest ts → Lines d st p cs (w.shown :: ts)
  | dropBlank {st p cs w ts} : p ≤ d.size → RowOf d st p cs w → allBlank w.text = true → Lines d w.start w.next w.rest ts → Lines d st p cs ts

def joinLines : List Bytes → Bytes
  | [] => []
  | [t] => t
  | t :: ts => t ++ 10 :: joinLines ts

def Tidied (d : ByteArray) (cs : List Cut) (new : ByteArray) : Prop :=
  (cs = [] ∧ new = d) ∨ (cs ≠ [] ∧ ∃ ts, Lines d 0 0 cs ts ∧ new.data.toList = joinLines ts)

theorem ends_cr_unique {d p} : Unique (EndsCr d p) := by
  rintro a b ⟨e, h, rfl⟩ ⟨e', h', rfl⟩
  cases while_unique _ _ h h'; rfl

theorem row_unique {d st p cs} : Unique (RowOf d st p cs) := by
  intro a b ha
  induction ha generalizing b with
  | stop h1 h2 h3 => intro hb; cases hb with
    | stop g1 g2 g3 => cases while_unique _ _ h1 g1; cases ends_cr_unique _ _ h3 g3; rfl
    | replace g1 g2 | remove g1 g2 | split g1 g2 => cases while_unique _ _ h1 g1; have := h2 _ rfl; omega
  | replace h1 h2 h3 h4 _ h6 ih => intro hb; cases hb with
    | stop g1 g2 => cases while_unique _ _ h1 g1; have := g2 _ rfl; omega
    | replace g1 g2 g3 g4 g5 g6 => cases line_unique _ _ h4 g4; cases ends_cr_unique _ _ h6 g6; rw [ih _ g5]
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

theorem dropWhile_all {t : Bytes} : (∀ x ∈ t, isSp x = true) → t.dropWhile isSp = [] := by
  induction t with
  | nil => intro _; rfl
  | cons x t ih =>
    intro h
    rw [List.dropWhile_cons, ite_eq_left (h x List.mem_cons_self)]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem trimEnd_blank {t : Bytes} (h : allBlank t = true) : trimEnd t = [] := by
  unfold trimEnd
  rw [List.reverse_eq_nil_iff]
  refine dropWhile_all fun x hx => ?_
  exact List.all_eq_true.mp h x (List.mem_reverse.mp hx)

theorem shown_blank {w : Row} (h : allBlank w.text = true) : allBlank w.shown = true := by
  unfold Row.shown
  split
  · rw [trimEnd_blank h]; split <;> rfl
  · exact h

def solid (ts : List Bytes) : List Bytes := ts.filter fun t => !allBlank t

theorem lines_unique {d st p cs a b} (ha : Lines d st p cs a) (hb : Lines d st p cs b) : solid a = solid b := by
  induction ha generalizing b with
  | done h => cases hb with
    | done => rfl
    | keep g | dropBlank g => omega
  | keep h1 h2 _ ih => cases hb with
    | done => omega
    | keep g1 g2 g3 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons]; rw [show List.filter _ _ = _ from ih g3]; rfl
    | dropBlank g1 g2 g3 g4 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons, shown_blank g3]; exact ih g4
  | dropBlank h1 h2 h3 _ ih => cases hb with
    | done => omega
    | keep g1 g2 g3 => cases row_unique _ _ h2 g2; simp only [solid, List.filter_cons, shown_blank h3]; exact ih g3
    | dropBlank g1 g2 g3 g4 => cases row_unique _ _ h2 g2; exact ih g4

end Cleanker.Meaning
