import Cleanker.Tidy

namespace Cleanker.Rewrite

open Cleanker.Core Cleanker.Meaning

structure Node where
  s : Nat
  e : Nat
  rep : ByteArray := ByteArray.empty
  keep : Bool := false
  doc : Bool := false

def lineStarts (d : ByteArray) : Array Nat :=
  let rec go : Nat → Nat → Array Nat → Array Nat
    | 0, _, out => out
    | f + 1, i, out => go f (i + 1) (if d.get! i == 10 then out.push (i + 1) else out)
  go d.size 0 #[0]

def bisect (starts : Array Nat) (x : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | f + 1, lo, hi =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if Arr.At.ix starts mid ≤ x then go f (mid + 1) hi else go f lo mid
      else lo
  go 64 0 starts.size - 1

def braceOrSpace (b : UInt8) : Bool := isSp b || b == 123 || b == 125

def bracesOnly (d : ByteArray) (a z : Nat) : {r : Bool // r = true → ∀ t, a ≤ t → t < z → braceOrSpace (byte d t) = true} :=
  if h : a < z then
    if h1 : braceOrSpace (byte d a) = true then
      let r := bracesOnly d (a + 1) z
      ⟨r.1, fun hr t h2 h3 => by
        rcases Nat.eq_or_lt_of_le h2 with rfl | h2
        · exact h1
        · exact r.2 hr t h2 h3⟩
    else ⟨false, fun h => nomatch h⟩
  else ⟨true, fun _ _ _ _ => by omega⟩
termination_by z - a

def InSpans (spans : List (Nat × Nat)) (t : Nat) : Prop := ∃ x ∈ spans, x.1 ≤ t ∧ t < x.2

def filled (d : ByteArray) (a z : Nat) (spans : List (Nat × Nat)) (pos : Nat) :
    {r : Bool // r = true → ∀ t, pos ≤ t → t < z → braceOrSpace (byte d t) = true ∨ InSpans spans t} :=
  match spans with
  | [] =>
    let r := bracesOnly d pos z
    ⟨r.1, fun h t h1 h2 => .inl (r.2 h t h1 h2)⟩
  | x :: xs =>
    if a ≤ x.1 ∧ x.2 ≤ z then
      let r := bracesOnly d pos x.1
      let q := filled d a z xs (max pos x.2)
      ⟨r.1 && q.1, fun h t h1 h2 => by
        simp only [Bool.and_eq_true] at h
        rcases Nat.lt_or_ge t x.1 with h3 | h3
        · exact .inl (r.2 h.1 t h1 h3)
        · rcases Nat.lt_or_ge t x.2 with h4 | h4
          · exact .inr ⟨x, List.mem_cons_self, h3, h4⟩
          · exact (q.2 h.2 t (by omega) h2).imp_right fun ⟨y, hy, h5⟩ => ⟨y, List.mem_cons_of_mem _ hy, h5⟩⟩
    else
      let q := filled d a z xs pos
      ⟨q.1, fun h t h1 h2 => (q.2 h t h1 h2).imp_right fun ⟨y, hy, h5⟩ => ⟨y, List.mem_cons_of_mem _ hy, h5⟩⟩

def smallest (best : Nat × Nat) (xs : List (Nat × Nat)) : {r // r ∈ best :: xs} :=
  match xs with
  | [] => ⟨best, List.mem_cons_self⟩
  | x :: xs =>
    let r := smallest (if x.2 - x.1 < best.2 - best.1 then x else best) xs
    ⟨r.1, by
      have h := r.2
      split at h
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩

def BraceAround (d : ByteArray) (ns : List Node) (cs : List (Nat × Nat)) (s e : Nat) (r : Nat × Nat) : Prop :=
  r ∈ cs ∧ r.1 ≤ s ∧ e ≤ r.2 ∧ (∀ n ∈ ns, n.keep = true → ¬ (r.1 ≤ n.s ∧ n.e ≤ r.2)) ∧
    ∀ t, r.1 ≤ t → t < r.2 → braceOrSpace (byte d t) = true ∨ ∃ n ∈ ns, n.keep = false ∧ n.s ≤ t ∧ t < n.e

def spanOf (d : ByteArray) (ns : List Node) (cs : List (Nat × Nat)) (s e : Nat) :
    {r // r = (s, e) ∨ BraceAround d ns cs s e r} :=
  match h : cs.filter fun c => decide (c.1 ≤ s ∧ e ≤ c.2) with
  | [] => ⟨(s, e), .inl rfl⟩
  | c :: rest =>
    let b := smallest c rest
    if hk : ns.any (fun n => n.keep && decide (b.1.1 ≤ n.s ∧ n.e ≤ b.1.2)) = true then ⟨(s, e), .inl rfl⟩
    else
      let spans := ((ns.filter (!·.keep)).map fun n => (n.s, n.e)).mergeSort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 ≤ y.2)
      let f := filled d b.1.1 b.1.2 spans b.1.1
      if hf : f.1 = true then ⟨b.1, .inr (by
        have hm := List.mem_filter.mp ((congrArg (b.1 ∈ ·) h).mpr b.2)
        have hd := of_decide_eq_true hm.2
        refine ⟨hm.1, hd.1, hd.2, fun n hn hkeep hin => hk (List.any_eq_true.mpr ⟨n, hn, by simp [hkeep, hin]⟩), fun t h1 h2 => ?_⟩
        refine (f.2 hf t h1 h2).imp_right fun ⟨x, hx, hin⟩ => ?_
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hx)
        have := List.mem_filter.mp hn
        exact ⟨n, this.1, by simpa using this.2, hin⟩)⟩
      else ⟨(s, e), .inl rfl⟩

def collapses (d : ByteArray) (nodes : List Node) (c : Nat × Nat) : Bool :=
  match nodes.find? (fun n => !n.keep && decide (c.1 ≤ n.s) && decide (n.e ≤ c.2)) with
  | some n => (spanOf d nodes [c] n.s n.e).1 == c
  | none => false

def isEol (b : UInt8) : Bool := b == 10 || b == 13

def BeforeEol (d : ByteArray) (s e k : Nat) : Prop :=
  s ≤ k ∧ k ≤ e ∧ (∀ t, k ≤ t → t < e → isEol (byte d t) = true) ∧ (k = s ∨ isEol (byte d (k - 1)) = false)

def beforeEol (d : ByteArray) (s e : Nat) (h : s ≤ e) : {k // BeforeEol d s e k} :=
  if h1 : s < e ∧ isEol (byte d (e - 1)) = true then
    let r := beforeEol d s (e - 1) (by omega)
    ⟨r.1, r.2.1, by have := r.2.2.1; omega, fun t h2 h3 => by
      by_cases e : t = e - 1
      · exact e ▸ h1.2
      · exact r.2.2.2.1 t h2 (by omega), r.2.2.2.2⟩
  else ⟨e, h, Nat.le_refl _, fun _ _ _ => by omega, by
    by_cases h2 : e = s
    · exact .inl h2
    · exact .inr (by simpa using fun hh => h1 ⟨by omega, hh⟩)⟩
termination_by e

inductive Picks (d : ByteArray) (ns : List Node) (cs : List (Nat × Nat)) : Nat → List Node → List Cut → Prop where
  | done {p} : Picks d ns cs p [] []
  | keep {p n rest out} : n.keep = true → Picks d ns cs p rest out → Picks d ns cs p (n :: rest) out
  | covered {p n rest out} : n.keep = false →
      ¬ (p ≤ (spanOf d ns cs n.s n.e).1.1 ∧ (spanOf d ns cs n.s n.e).1.1 < (spanOf d ns cs n.s n.e).1.2 ∧
        (spanOf d ns cs n.s n.e).1.2 ≤ d.size) →
      Picks d ns cs p rest out → Picks d ns cs p (n :: rest) out
  | replace {p n rest out e j} : n.keep = false → n.rep.data.toList ≠ [] → p ≤ (spanOf d ns cs n.s n.e).1.1 →
      (spanOf d ns cs n.s n.e).1.1 < (spanOf d ns cs n.s n.e).1.2 → (spanOf d ns cs n.s n.e).1.2 ≤ d.size →
      LineEnd d (spanOf d ns cs n.s n.e).1.1 e → LineEnd d (spanOf d ns cs n.s n.e).1.2 j →
      Picks d ns cs (if e < (spanOf d ns cs n.s n.e).1.2 then j + 1 else (spanOf d ns cs n.s n.e).1.2) rest out →
      Picks d ns cs p (n :: rest) (⟨(spanOf d ns cs n.s n.e).1.1, (spanOf d ns cs n.s n.e).1.2, n.rep⟩ :: out)
  | remove {p n rest out k} : n.keep = false → n.rep.data.toList = [] → p ≤ (spanOf d ns cs n.s n.e).1.1 →
      (spanOf d ns cs n.s n.e).1.1 < (spanOf d ns cs n.s n.e).1.2 → (spanOf d ns cs n.s n.e).1.2 ≤ d.size →
      BeforeEol d (spanOf d ns cs n.s n.e).1.1 (spanOf d ns cs n.s n.e).1.2 k →
      Picks d ns cs (spanOf d ns cs n.s n.e).1.2 rest out →
      Picks d ns cs p (n :: rest) (if (spanOf d ns cs n.s n.e).1.1 < k then ⟨(spanOf d ns cs n.s n.e).1.1, k, ByteArray.empty⟩ :: out else out)

theorem fits_weaken {d : ByteArray} {p q cs} (hpq : p ≤ q) (h : Fits d q cs) : Fits d p cs := by
  cases cs with
  | nil => trivial
  | cons c cs => exact ⟨Nat.le_trans hpq h.1, h.2⟩

def picks (d : ByteArray) (ns : List Node) (cs : List (Nat × Nat)) (p : Nat) (rest : List Node) :
    {out // Picks d ns cs p rest out ∧ Fits d p out} :=
  match rest with
  | [] => ⟨[], .done, trivial⟩
  | n :: rest =>
    if hk : n.keep = true then
      let r := picks d ns cs p rest
      ⟨r.1, .keep hk r.2.1, r.2.2⟩
    else
      have hk : n.keep = false := by simpa using hk
      let x := spanOf d ns cs n.s n.e
      if h : p ≤ x.1.1 ∧ x.1.1 < x.1.2 ∧
          x.1.2 ≤ d.size then
        if h1 : (Read.noReps ⟨0, 0, n.rep⟩).1 = true then
          have h1 := (Read.noReps ⟨0, 0, n.rep⟩).2.mp h1
          let k := beforeEol d x.1.1 x.1.2 (by omega)
          let r := picks d ns cs x.1.2 rest
          ⟨_, .remove hk h1 h.1 h.2.1 h.2.2 k.2 r.2.1, by
            have := k.2.2.1
            split
            · exact ⟨h.1, by assumption, by simp only; omega, fits_weaken (by simp only; omega) r.2.2⟩
            · exact fits_weaken (by omega) r.2.2⟩
        else
          let e := Read.lineEnd d x.1.1
          let j := Read.lineEnd d x.1.2
          let r := picks d ns cs (if e.1 < x.1.2 then j.1 + 1 else x.1.2) rest
          ⟨_, .replace hk (fun hh => h1 ((Read.noReps ⟨0, 0, n.rep⟩).2.mpr hh)) h.1 h.2.1 h.2.2 e.2 j.2 r.2.1, h.1, h.2.1, h.2.2,
            fits_weaken (by have : x.1.2 ≤ j.1 := j.2.1; change x.1.2 ≤ _; split <;> omega) r.2.2⟩
      else
        let r := picks d ns cs p rest
        ⟨r.1, .covered hk h r.2.1, r.2.2⟩

def stripSrc {α : Type} (d : ByteArray) (P : Nat → Prop) (says : α → Nat → Bool) (guard : Unit → {a : α // ∀ t, says a t = true ↔ P t})
    (nodes : List Node) (containers : List (Nat × Nat)) : {new // ∃ cs, Picks d nodes containers 0 nodes cs ∧ Tidied d P cs new} :=
  let cs := picks d nodes containers 0 nodes
  let r := Read.tidy d P says guard cs.1 cs.2.2
  ⟨r.1, cs.1, cs.2.1, r.2⟩

end Cleanker.Rewrite
