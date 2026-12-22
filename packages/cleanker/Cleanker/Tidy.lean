import Cleanker.Layout

namespace Cleanker.Read

open Cleanker.Core Cleanker.Meaning

theorem slice_stop {d : ByteArray} {a z} (h : z ≤ a) : slice d a z = [] := by
  simp [slice, ByteArray.data_extract]; omega

theorem slice_cons {d : ByteArray} {a z} (h : a < z) (hz : z ≤ d.size) : slice d a z = byte d a :: slice d (a + 1) z := by
  have ha : a < d.data.size := Nat.lt_of_lt_of_le h hz
  have e : byte d a = d.data[a] := by rw [byte_eq ha]; rfl
  simp only [slice, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, e]
  rw [List.drop_eq_getElem_cons (by simpa using ha), show z - a = (z - (a + 1)) + 1 by omega, List.take_succ_cons]
  simp

theorem slice_snoc {d : ByteArray} {a z} (h : a ≤ z) (hz : z < d.size) : slice d a (z + 1) = slice d a z ++ [byte d z] := by
  by_cases e : a = z
  · subst e; rw [slice_cons (by omega) hz, slice_stop (Nat.le_refl _), slice_stop (Nat.le_refl _)]; rfl
  · rw [slice_cons (by omega) hz, slice_cons (z := z) (by omega) (by omega), slice_snoc (a := a + 1) (by omega) hz]; rfl
termination_by z - a

theorem slice_all (d : ByteArray) : slice d 0 d.size = d.data.toList := by
  rw [slice, ByteArray.extract_zero_size]

def blankIn (d : ByteArray) (a z : Nat) (hz : z ≤ d.size) : {r // r = allBlank (slice d a z)} :=
  if h : a < z then
    if h1 : isSp d[a] = true then
      let r := blankIn d (a + 1) z hz
      ⟨r.1, by rw [r.2, slice_cons h hz, byte_eq (by omega)]; simp [allBlank, h1]⟩
    else ⟨false, by rw [slice_cons h hz, byte_eq (by omega)]; simp [allBlank, h1]⟩
  else ⟨true, by rw [slice_stop (by omega)]; rfl⟩
termination_by z - a

def trimmed (t : ByteArray) (n : Nat) (hn : n ≤ t.size) : {k // slice t 0 k = trimEnd (slice t 0 n)} :=
  match n with
  | 0 => ⟨0, by rw [slice_stop (Nat.le_refl _)]; rfl⟩
  | n + 1 =>
    if h : isSp t[n] = true then
      let r := trimmed t n (by omega)
      ⟨r.1, by
        rw [r.2, slice_snoc (Nat.zero_le _) hn, byte_eq hn]
        simp only [trimEnd, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        rw [List.dropWhile_cons, ite_eq_left h]⟩
    else ⟨n + 1, by
      rw [slice_snoc (Nat.zero_le _) hn, byte_eq hn]
      simp only [trimEnd, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
      rw [List.dropWhile_cons, ite_eq_right h]
      simp⟩

@[inline] def firstEdge (t : ByteArray) : {r // r = edgeSpace t.data.toList.head?} :=
  if h : 0 < t.size then ⟨t[0] == 32 || t[0] == 9, by
    rw [← slice_all, slice_cons h (Nat.le_refl _), byte_eq h]; rfl⟩
  else ⟨false, by rw [← slice_all, slice_stop (by omega)]; rfl⟩

@[inline] def lastEdge (d : ByteArray) (a z : Nat) (hz : z ≤ d.size) : {r // r = edgeSpace (slice d a z).getLast?} :=
  if h : a < z then ⟨d[z - 1] == 32 || d[z - 1] == 9, by
    have := slice_snoc (d := d) (a := a) (z := z - 1) (by omega) (by omega)
    rw [show z - 1 + 1 = z by omega] at this
    rw [this, byte_eq (by omega)]; simp [edgeSpace]⟩
  else ⟨false, by rw [slice_stop (by omega)]; rfl⟩

def endsCr (d : ByteArray) (p e : Nat) (h : LineEnd d p e) : {c // EndsCr d p c} := ⟨decide (e ≠ 0 ∧ byte d (e - 1) = 13), e, h, rfl⟩

structure Built (d : ByteArray) (st p : Nat) (cs : List Cut) where
  text : ByteArray
  touched : Bool
  cr : Bool
  start : Nat
  next : Nat
  rest : List Cut
  skips : Bool
  ok : RowOf d st p cs ⟨text.data.toList, touched, cr, start, next, rest⟩
  fits : Fits d next rest
  goes : p < next

theorem fits_later {d : ByteArray} {p q cs} (h : Fits d p cs) (hq : ∀ c, cs.head? = some c → q ≤ c.s) : Fits d q cs := by
  cases cs with
  | nil => trivial
  | cons c cs => exact ⟨hq c rfl, h.2⟩

def noReps (c : Cut) : {b : Bool // b = true ↔ c.rep.data.toList = []} := ⟨c.rep.data.toList.isEmpty, List.isEmpty_iff⟩

theorem spliced {g : Bool} {a t : ByteArray} {left : Bytes}
    (hg : g = !(allBlank left || allBlank t.data.toList || edgeSpace left.getLast? || edgeSpace t.data.toList.head?)) :
    ((if g = true then a.push 32 else a) ++ t).data.toList = a.data.toList ++ gap left t.data.toList ++ t.data.toList := by
  unfold gap
  cases hh : (allBlank left || allBlank t.data.toList || edgeSpace left.getLast? || edgeSpace t.data.toList.head?) <;>
    rw [hh] at hg <;> simp [hg, ByteArray.data_append]

def row (d : ByteArray) (st p : Nat) (cs : List Cut) (hf : Fits d p cs) (hp : p ≤ d.size) : Built d st p cs :=
  let e := lineEnd d p
  have he : e.1 ≤ d.size := by
    rcases Nat.lt_or_ge d.size e.1 with h | h
    · exact absurd (.inl (Nat.le_refl _)) (e.2.2.2 d.size hp h)
    · exact h
  have hpe : p ≤ e.1 := e.2.1
  let cr := endsCr d p e.1 e.2
  let stop (h : ∀ c, cs.head? = some c → e.1 < c.s) : Built d st p cs :=
    { text := d.extract p e.1, touched := decide (st ≠ p), cr := cr.1, start := e.1 + 1, next := e.1 + 1, rest := cs, skips := false,
      ok := .stop e.2 h cr.2, fits := fits_later hf h, goes := by omega }
  match cs, hf, stop with
  | [], _, stop => stop (by simp)
  | c :: cs, hf, stop =>
    if h : c.s ≤ e.1 then
      let st' := lineStart d c.e
      have hs := hf.2.1
      have hce := hf.2.2.1
      if h1 : (noReps c).1 = true then
        have h1 := (noReps c).2.mp h1
        let b := blankIn d st c.s (by omega)
        if h2 : c.e ≤ e.1 ∨ b.1 = true then
          let w := row d st'.1 c.e cs hf.2.2.2 hce
          let g : {g : Bool // g = !(allBlank (slice d st c.s) || allBlank w.text.data.toList || edgeSpace (slice d st c.s).getLast? ||
              edgeSpace w.text.data.toList.head?)} :=
            ⟨!(b.1 || (blankIn w.text 0 w.text.size (Nat.le_refl _)).1 || (lastEdge d st c.s (by omega)).1 || (firstEdge w.text).1), by
              rw [b.2, (blankIn w.text 0 w.text.size (Nat.le_refl _)).2, slice_all, (lastEdge d st c.s (by omega)).2, (firstEdge w.text).2]⟩
          { text := (if g.1 = true then (d.extract p c.s).push 32 else d.extract p c.s) ++ w.text, touched := true, cr := w.cr, start := w.start,
            next := w.next, rest := w.rest, skips := w.skips, fits := w.fits, goes := by have := w.goes; have := hf.1; omega
            ok := by
              have k := RowOf.remove (d := d) (st := st) (p := p) (c := c) e.2 h h1 (by rw [← b.2]; exact h2) st'.2 w.ok
              rw [spliced g.2]; exact k }
        else
          { text := d.extract p c.s, touched := true, cr := cr.1, start := st'.1, next := c.e, rest := cs, skips := decide (e.1 + 1 < st'.1)
            fits := hf.2.2.2, goes := by have := hf.1; omega
            ok := .split e.2 h h1 (by omega) (by rw [← b.2]; simp only [not_or, Bool.not_eq_true] at h2; exact h2.2) st'.2 cr.2 }
      else
        let w := row d st'.1 c.e cs hf.2.2.2 hce
        { text := d.extract p c.s ++ c.rep ++ w.text, touched := true, cr := cr.1, start := w.start, next := w.next, rest := w.rest
          skips := w.skips || decide (e.1 < c.e), fits := w.fits, goes := by have := w.goes; have := hf.1; omega
          ok := by
            have k := RowOf.replace (d := d) (st := st) (p := p) (c := c) e.2 h (fun hh => h1 ((noReps c).2.mpr hh)) st'.2 w.ok cr.2
            have t : (d.extract p c.s ++ c.rep ++ w.text).data.toList = slice d p c.s ++ c.rep.data.toList ++ w.text.data.toList := by
              simp [slice, ByteArray.data_append]
            rw [t]; exact k }
    else stop (by simp; omega)
termination_by cs.length

def shown {d st p cs} (w : Built d st p cs) :
    {t : ByteArray // t.data.toList = Row.shown ⟨w.text.data.toList, w.touched, w.cr, w.start, w.next, w.rest⟩} :=
  if h : w.touched = true then
    let k := trimmed w.text w.text.size (Nat.le_refl _)
    let t := w.text.extract 0 k.1
    have ht : t.data.toList = trimEnd w.text.data.toList := by rw [← slice_all w.text, ← k.2]; rfl
    if h1 : w.cr = true then ⟨t.push 13, by simp [Row.shown, h, h1, ht]⟩
    else ⟨t, by simp [Row.shown, h, h1, ht]⟩
  else ⟨w.text, by simp [Row.shown, h]⟩

def opensDropped (d : ByteArray) (st p : Nat) : List Cut → Bool × Bool
  | [] => (false, false)
  | c :: _ =>
    if h : c.s ≤ d.size ∧ c.e ≤ d.size then
      let e := lineEnd d p
      if st = p ∧ c.s ≤ e.1 ∧ (noReps c).1 = true ∧ (blankIn d st c.s h.1).1 = true then
        let z := lineEnd d c.e
        (if hz : z.1 ≤ d.size then (blankIn d c.e z.1 hz).1 else false, decide (e.1 < c.e))
      else (false, false)
    else (false, false)

def lines (d : ByteArray) (st p : Nat) (cs : List Cut) (hf : Fits d p cs) (dropped lastBlank : Bool) (out : Array ByteArray) :
    {r : Array ByteArray // ∃ ts, Lines d st p cs ts ∧ r.toList.map (·.data.toList) = out.toList.map (·.data.toList) ++ ts} :=
  if h : p ≤ d.size then
    let w := row d st p cs hf h
    let o := opensDropped d st p cs
    let blank := blankIn w.text 0 w.text.size (Nat.le_refl _)
    have hb : blank.1 = allBlank w.text.data.toList := by rw [blank.2, slice_all]
    let before := dropped || o.2
    if h1 : blank.1 = true ∧ (o.1 = true ∨ (before = true ∧ lastBlank = true)) then
      let r := lines d w.start w.next w.rest w.fits (o.1 || w.skips) lastBlank out
      ⟨r.1, by
        obtain ⟨ts, g1, g2⟩ := r.2
        exact ⟨ts, .dropBlank h w.ok (hb ▸ h1.1) g1, g2⟩⟩
    else
      let t := shown w
      let r := lines d w.start w.next w.rest w.fits ((blank.1 && before) || w.skips) blank.1 (out.push t.1)
      ⟨r.1, by
        obtain ⟨ts, g1, g2⟩ := r.2
        exact ⟨_, .keep h w.ok g1, by rw [g2, Array.toList_push, List.map_append, List.map_cons, t.2]; simp⟩⟩
  else ⟨out, [], by
    cases cs with
    | nil => exact .done (by omega)
    | cons c cs => have := hf.1; have := hf.2.1; have := hf.2.2.1; omega, by simp⟩
termination_by d.size + 1 - p
decreasing_by all_goals (have := (row d st p cs hf h).goes; omega)

def joinFrom (ts : List ByteArray) (out : ByteArray) :
    {r : ByteArray // r.data.toList = out.data.toList ++ (ts.map (·.data.toList)).flatMap (10 :: ·)} :=
  match ts with
  | [] => ⟨out, by simp⟩
  | t :: ts =>
    let r := joinFrom ts (out.push 10 ++ t)
    ⟨r.1, by rw [r.2]; simp [ByteArray.data_append]⟩

theorem joinLines_cons (t : Bytes) (ts : List Bytes) : joinLines (t :: ts) = t ++ ts.flatMap (10 :: ·) := by
  induction ts generalizing t with
  | nil => simp [joinLines]
  | cons u ts ih => rw [joinLines, ih]; simp; simp

def joined (size : Nat) (ts : List ByteArray) : {r : ByteArray // r.data.toList = joinLines (ts.map (·.data.toList))} :=
  match ts with
  | [] => ⟨ByteArray.empty, rfl⟩
  | t :: ts =>
    let r := joinFrom ts (ByteArray.emptyWithCapacity size ++ t)
    ⟨r.1, by rw [r.2, List.map_cons, joinLines_cons]; simp only [ByteArray.data_append, Array.toList_append]; rfl⟩

def tidy (d : ByteArray) (cs : List Cut) (hf : Fits d 0 cs) : {new // Tidied d cs new} :=
  match cs with
  | [] => ⟨d, .inl ⟨rfl, rfl⟩⟩
  | c :: rest =>
    let ls := lines d 0 0 (c :: rest) hf false false #[]
    let r := joined d.size ls.1.toList
    ⟨r.1, .inr ⟨by simp, by
      obtain ⟨ts, h1, h2⟩ := ls.2
      exact ⟨ts, h1, by rw [r.2, h2]; simp⟩⟩⟩

end Cleanker.Read
