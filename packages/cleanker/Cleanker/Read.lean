import Cleanker.Unique

namespace Cleanker.Read

open Cleanker.Core Cleanker.Meaning

theorem first_step {P : Nat → Prop} {i j} (h : ¬ P i) (r : First P (i + 1) j) : First P i j :=
  ⟨by have := r.1; omega, r.2.1, fun t h1 h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact h
    · exact r.2.2 t h1 h2⟩

theorem first_here {P : Nat → Prop} {i} (h : P i) : First P i i := ⟨Nat.le_refl _, h, fun _ _ _ => by omega⟩

@[specialize] def skip (p : UInt8 → Bool) (d : ByteArray) (i : Nat) : {j // While d p i j} :=
  if h : i < d.size then
    if hp : p d[i] = true then
      let r := skip p d (i + 1)
      ⟨r.1, first_step (by simp [byte_eq h, hp, h]) r.2⟩
    else ⟨i, first_here (.inr (by simpa [byte_eq h] using hp))⟩
  else ⟨i, first_here (.inl (by omega))⟩
termination_by d.size - i

def lineEnd (d : ByteArray) (i : Nat) : {j // LineEnd d i j} := skip (· != 10) d i

theorem has_in {d : ByteArray} : ∀ {p i}, Has d i p → p ≠ [] → i < d.size
  | [], _, _, h => absurd rfl h
  | _ :: _, _, h, _ => h.1

theorem has_fits {d : ByteArray} : ∀ {p i}, Has d i p → i ≤ d.size → i + p.length ≤ d.size
  | [], _, _, h => h
  | _ :: p, i, h, _ => by have := has_fits h.2.2 h.1; simp only [List.length_cons]; omega

def Found (P : Nat → Prop) (i : Nat) : Option Nat → Prop
  | some k => First P i k
  | none => ∀ k, i ≤ k → ¬ P k

theorem found_here {P : Nat → Prop} {i} (h : P i) : Found P i (some i) := first_here h

theorem found_step {P : Nat → Prop} {i o} (h : ¬ P i) (r : Found P (i + 1) o) : Found P i o := by
  cases o with
  | some k => exact first_step h r
  | none =>
    intro k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk
    · exact h
    · exact r k hk

def find (d : ByteArray) (p : Bytes) (i : Nat) : {o // Found (Has d · p) i o} :=
  if h : Has d i p then ⟨some i, found_here h⟩
  else if hi : i < d.size then
    let r := find d p (i + 1)
    ⟨r.1, found_step h r.2⟩
  else ⟨none, fun k hk hh => by
    cases p with
    | nil => exact h trivial
    | cons => exact absurd hh.1 (by omega)⟩
termination_by d.size - i

def past (d : ByteArray) (p : Bytes) (i : Nat) : {j // Past d p i j} :=
  match find d p i with
  | ⟨some k, h⟩ => ⟨k + p.length, .inl ⟨k, h, rfl⟩⟩
  | ⟨none, h⟩ => ⟨d.size, .inr ⟨h, rfl⟩⟩

@[specialize] def findLine (P : Nat → Prop) [DecidablePred P] (d : ByteArray) (i : Nat) :
    {o // Found (fun p => byte d (p - 1) = 10 ∧ P p) (i + 1) o ∨ byte d i ≠ 10 ∨ d.size ≤ i} :=
  if hi : i < d.size then
    if hp : P (i + 1) then
      ⟨some (i + 1), if h10 : byte d i = 10 then .inl (found_here ⟨by simpa using h10, hp⟩) else .inr (.inl h10)⟩
    else
      match skip (· != 10) d (i + 1) with
      | ⟨e, he⟩ =>
        if hs : e < d.size then
          have h10 : byte d e = 10 := by
            have := he.2.1; rcases this with h | h
            · omega
            · simpa using h
          have : d.size - e < d.size - i := by have := he.1; omega
          let r := findLine P d e
          ⟨r.1, .inl (by
            have hr : Found (fun p => byte d (p - 1) = 10 ∧ P p) (e + 1) r.1 := by
              rcases r.2 with h | h | h
              · exact h
              · exact absurd h10 h
              · omega
            have gap : ∀ t, i + 1 ≤ t → t < e + 1 → ¬ (byte d (t - 1) = 10 ∧ P t) := by
              rintro t h1 h2 ⟨h3, h4⟩
              rcases Nat.eq_or_lt_of_le h1 with rfl | h1
              · exact hp h4
              · have := he.2.2 (t - 1) (by omega) (by omega)
                simp only [h3] at this
                exact this (.inr (by decide))
            cases h : r.1 with
            | some k =>
              rw [h] at hr
              refine ⟨by have := hr.1; have := he.1; omega, hr.2.1, fun t h1 h2 => ?_⟩
              by_cases h3 : t < e + 1
              · exact gap t h1 h3
              · exact hr.2.2 t (by omega) h2
            | none =>
              rw [h] at hr
              intro t h1
              by_cases h3 : t < e + 1
              · exact gap t h1 h3
              · exact hr t (by omega))⟩
        else ⟨none, .inl (by
          rintro t h1 ⟨h3, h4⟩
          rcases Nat.eq_or_lt_of_le h1 with rfl | h1
          · exact hp h4
          · by_cases h5 : t - 1 < e
            · have := he.2.2 (t - 1) (by omega) h5
              simp only [h3] at this
              exact this (.inr (by decide))
            · rw [byte_out (by omega)] at h3
              exact absurd h3 (by decide))⟩
  else ⟨none, .inr (.inr (by omega))⟩
termination_by d.size - i

def strEnd (d : ByteArray) (q : StrSpec) (i : Nat) : {j // Walk (strNext d q) () i j} :=
  if h : d.size ≤ i then ⟨d.size, .stop (by grind [strNext])⟩
  else if h1 : q.multi = false ∧ (byte d i = 10 ∨ byte d i = 13) then ⟨i, .stop (by grind [strNext])⟩
  else if h2 : q.esc ≠ [] ∧ Has d i q.esc then
    let r := strEnd d q (i + 1 + q.esc.length)
    ⟨r.1, .go (by grind [strNext]) r.2⟩
  else if h3 : Has d i q.cl then
    if h4 : q.dbl = true ∧ Has d (i + q.cl.length) q.cl then
      let r := strEnd d q (i + 1 + (2 * q.cl.length - 1))
      ⟨r.1, .go (by grind [strNext]) r.2⟩
    else if h5 : tripled q.cl = true ∧ Has d (i + 1) q.cl then
      let r := strEnd d q (i + 1)
      ⟨r.1, .go (by grind [strNext]) r.2⟩
    else ⟨i + q.cl.length, .stop (by grind [strNext])⟩
  else
    let r := strEnd d q (i + 1)
    ⟨r.1, .go (by grind [strNext]) r.2⟩
termination_by d.size - i

def blockEnd (d : ByteArray) (q : BlockSpec) (depth i : Nat) : {j // Walk (blockNext d q) depth i j} :=
  if h : d.size ≤ i then ⟨d.size, .stop (by grind [blockNext])⟩
  else if h1 : q.nested = true ∧ Has d i q.op then
    let r := blockEnd d q (depth + 1) (i + 1 + (q.op.length - 1))
    ⟨r.1, .go (by grind [blockNext]) r.2⟩
  else if h2 : Has d i q.cl then
    if h3 : depth ≤ 1 then ⟨i + q.cl.length, .stop (by grind [blockNext])⟩
    else
      let r := blockEnd d q (depth - 1) (i + 1 + (q.cl.length - 1))
      ⟨r.1, .go (by grind [blockNext]) r.2⟩
  else
    let r := blockEnd d q depth (i + 1)
    ⟨r.1, .go (by grind [blockNext]) r.2⟩
termination_by d.size - i

def contEnd (d : ByteArray) (i : Nat) : {j // Walk (contNext d) () i j} :=
  if h : d.size ≤ i then ⟨d.size, .stop (by grind [contNext])⟩
  else if h1 : byte d i = 10 then ⟨i, .stop (by grind [contNext])⟩
  else if h2 : byte d i = 92 then
    let r := contEnd d (if Has d (i + 1) [13, 10] then i + 3 else i + 2)
    ⟨r.1, .go (by grind [contNext]) r.2⟩
  else
    let r := contEnd d (i + 1)
    ⟨r.1, .go (by grind [contNext]) r.2⟩
termination_by d.size - i
decreasing_by all_goals (try split) <;> omega

def parensEnd (d : ByteArray) (q : UInt8) (depth i : Nat) : {j // Walk (parensNext d) (q, depth) i j} :=
  if h : d.size ≤ i then ⟨d.size, .stop (by grind [parensNext])⟩
  else if h1 : q ≠ 0 then
    if h2 : byte d i = q then
      let r := parensEnd d 0 depth (i + 1)
      ⟨r.1, .go (by grind [parensNext]) r.2⟩
    else if h3 : byte d i = 92 then
      let r := parensEnd d q depth (i + 2)
      ⟨r.1, .go (by grind [parensNext]) r.2⟩
    else
      let r := parensEnd d q depth (i + 1)
      ⟨r.1, .go (by grind [parensNext]) r.2⟩
  else if h2 : byte d i = 34 ∨ byte d i = 39 then
    let r := parensEnd d (byte d i) depth (i + 1)
    ⟨r.1, .go (by grind [parensNext]) r.2⟩
  else if h3 : byte d i = 40 then
    let r := parensEnd d 0 (depth + 1) (i + 1)
    ⟨r.1, .go (by grind [parensNext]) r.2⟩
  else if h4 : byte d i = 41 then
    if h5 : depth ≤ 1 then ⟨i + 1, .stop (by grind [parensNext])⟩
    else
      let r := parensEnd d 0 (depth - 1) (i + 1)
      ⟨r.1, .go (by grind [parensNext]) r.2⟩
  else
    let r := parensEnd d q depth (i + 1)
    ⟨r.1, .go (by grind [parensNext]) r.2⟩
termination_by d.size - i

def regexEnd (d : ByteArray) (inClass : Bool) (i : Nat) : {j // Walk (regexNext d) inClass i j} :=
  if h : d.size ≤ i ∨ byte d i = 10 ∨ byte d i = 13 then ⟨none, .stop (by grind [regexNext])⟩
  else if h1 : byte d i = 92 then
    let r := regexEnd d inClass (i + 2)
    ⟨r.1, .go (by grind [regexNext]) r.2⟩
  else if h2 : inClass = true then
    let r := regexEnd d (byte d i != 93) (i + 1)
    ⟨r.1, .go (by grind [regexNext]) r.2⟩
  else if h3 : byte d i = 91 then
    let r := regexEnd d true (i + 1)
    ⟨r.1, .go (by grind [regexNext]) r.2⟩
  else if h4 : byte d i = 47 then ⟨some (i + 1), .stop (by grind [regexNext])⟩
  else
    let r := regexEnd d false (i + 1)
    ⟨r.1, .go (by grind [regexNext]) r.2⟩
termination_by d.size - i

def sigilBody (d : ByteArray) (close : UInt8) (i : Nat) : {j // Walk (sigilNext d close) () i j} :=
  if h : d.size ≤ i then ⟨d.size, .stop (by grind [sigilNext])⟩
  else if h1 : byte d i = 92 then
    let r := sigilBody d close (i + 2)
    ⟨r.1, .go (by grind [sigilNext]) r.2⟩
  else if h2 : byte d i = close then ⟨i + 1, .stop (by grind [sigilNext])⟩
  else
    let r := sigilBody d close (i + 1)
    ⟨r.1, .go (by grind [sigilNext]) r.2⟩
termination_by d.size - i

def holeEnd (d : ByteArray) (m : IM) (i : Nat) : {j // Walk (holeNext d m) () i j} :=
  if h : d.size ≤ i then ⟨(d.size, false), .stop (by grind [holeNext])⟩
  else match h1 : m.lits.find? (fun l => decide (Has d i l.1)) with
    | some l =>
      let r := holeEnd d m (i + 1 + (l.1.length - 1 + l.2))
      ⟨r.1, .go (by grind [holeNext]) r.2⟩
    | none => match h2 : m.opens.find? (fun o => decide (Has d i o.1)) with
      | some o => ⟨(i + o.2, true), .stop (by grind [holeNext])⟩
      | none =>
        if h3 : m.esc = true ∧ byte d i = 92 then
          let r := holeEnd d m (i + 2)
          ⟨r.1, .go (by grind [holeNext]) r.2⟩
        else if h4 : Has d i m.cl then ⟨(i + m.cl.length, false), .stop (by grind [holeNext])⟩
        else if h5 : m.multi = false ∧ byte d i = 10 then ⟨(i, false), .stop (by grind [holeNext])⟩
        else
          let r := holeEnd d m (i + 1)
          ⟨r.1, .go (by grind [holeNext]) r.2⟩
termination_by d.size - i

end Cleanker.Read
