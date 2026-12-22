import Cleanker.Read

namespace Cleanker.Read

open Cleanker.Core Cleanker.Meaning

abbrev Answer (r : Rule) := {o : Option Tok // ∀ t, o = some t ↔ r t}

@[inline] def yes {r : Rule} (u : Unique r) (t : Tok) (h : r t) : Answer r :=
  ⟨some t, fun s => ⟨fun e => by cases e; exact h, fun hs => by rw [u _ _ h hs]⟩⟩

@[inline] def no {r : Rule} (h : ∀ t, ¬ r t) : Answer r :=
  ⟨none, fun t => ⟨fun e => (nomatch e), fun ht => absurd ht (h t)⟩⟩

def lineStart (d : ByteArray) (i : Nat) : {s // LineOf d i s} :=
  if h : i = 0 ∨ byte d (i - 1) = 10 then ⟨i, Nat.le_refl _, by simp only [StartsLine, before]; grind, fun _ _ _ => by omega⟩
  else
    let r := lineStart d (i - 1)
    ⟨r.1, by have := r.2.1; omega, r.2.2.1, fun t h1 h2 => by
      by_cases e : t = i - 1
      · subst e; exact fun hh => h (.inr hh)
      · exact r.2.2.2 t h1 (by omega)⟩
termination_by i

theorem skip_all {d : ByteArray} {p : UInt8 → Bool} {i j e} (h : While d p i j) :
    (∀ t, i ≤ t → t < e → p (byte d t) = true ∧ t < d.size) ↔ e ≤ j ∨ e ≤ i := by
  constructor
  · intro hh
    by_cases h1 : e ≤ j
    · exact .inl h1
    · by_cases h2 : e ≤ i
      · exact .inr h2
      · have := hh j h.1 (by omega)
        rcases h.2.1 with h3 | h3
        · omega
        · simp [h3] at this
  · intro hh t h1 h2
    have := h.2.2 t h1 (by omega)
    simp only [not_or, Nat.not_le, Bool.not_eq_false] at this
    exact ⟨this.2, this.1⟩

theorem blank_nonzero {b : UInt8} (h : isBlank b = true) : b ≠ 0 := by rintro rfl; exact absurd h (by decide)

theorem inside {d : ByteArray} {t} (h : byte d t ≠ 0) : t < d.size := by
  by_cases h1 : t < d.size
  · exact h1
  · exact absurd (byte_out (by omega)) h

instance decOnlyBlankBefore (d : ByteArray) (i : Nat) : Decidable (OnlyBlankBefore d i) :=
  let s := lineStart d i
  let j := skip isBlank d s.1
  if h : i ≤ j.1 then isTrue ⟨s.1, s.2, fun t h1 h2 => ((skip_all j.2).mpr (.inl h) t h1 h2).1⟩
  else isFalse fun ⟨s', hs', hb⟩ => by
    cases line_unique _ _ s.2 hs'
    have := (skip_all (e := i) j.2).mp fun t h1 h2 => ⟨hb t h1 h2, inside (blank_nonzero (hb t h1 h2))⟩
    have := s.2.1
    have := j.2.1
    omega

instance decDeeper (d : ByteArray) (base p : Nat) : Decidable (Deeper d base p) :=
  let e := lineEnd d p
  let j := skip isBlank d p
  if h : e.1 ≤ j.1 then isTrue (.inl ⟨e.1, e.2, fun t h1 h2 => ((skip_all j.2).mpr (.inl h) t h1 h2).1⟩)
  else
    let k := skip (· == 32) d p
    if h2 : p + base < k.1 then
      isTrue (.inr fun t h1 h3 => by simpa using ((skip_all k.2 (e := k.1)).mpr (.inl (Nat.le_refl _)) t h1 (by omega)).1)
    else isFalse fun hh => by
      rcases hh with ⟨e', he', hb⟩ | hb
      · cases while_unique _ _ e.2 he'
        have := (skip_all (e := e.1) j.2).mp fun t h1 h2 => ⟨hb t h1 h2, inside (blank_nonzero (hb t h1 h2))⟩
        have := j.2.1
        omega
      · have := (skip_all (e := p + base + 1) k.2).mp fun t h1 h3 => by
          have := hb t h1 (by omega)
          exact ⟨by simp [this], inside (by rw [this]; decide)⟩
        omega

def closesAt (d : ByteArray) (marker : Bytes) (tabs : Bool) (p : Nat) :
    {o : Option Nat // ∀ j, o = some j ↔ ClosesHere d marker tabs p j} :=
  let e := lineEnd d p
  let s : {s // if tabs = true then While d (· == 9) p s else s = p} :=
    if h : tabs = true then let r := skip (· == 9) d p; ⟨r.1, by simp only [h, ↓reduceIte]; exact r.2⟩
    else ⟨p, by simp only [h, Bool.false_eq_true, ↓reduceIte]⟩
  if h : beforeCr d p e.1 = s.1 + marker.length ∧ Has d s.1 marker then
    ⟨some (beforeCr d p e.1), fun j => ⟨fun hj => by cases hj; exact ⟨e.1, s.1, e.2, s.2, rfl, h.1, h.2⟩,
      fun ⟨_, _, he', _, hj, _⟩ => by cases while_unique _ _ e.2 he'; rw [hj]⟩⟩
  else ⟨none, fun j => ⟨fun hj => (nomatch hj), fun ⟨e', s', he', hs', hj, h1, h2⟩ => by
    cases while_unique _ _ e.2 he'
    have : s.1 = s' := by
      have hs := s.2
      by_cases ht : tabs = true
      · simp only [ht, ↓reduceIte] at hs hs'; exact while_unique _ _ hs hs'
      · simp only [ht] at hs hs'; exact hs.trans hs'.symm
    subst this
    exact absurd ⟨hj ▸ h1, h2⟩ h⟩⟩

instance decCloses (d : ByteArray) (marker : Bytes) (tabs : Bool) : DecidablePred (fun p => ∃ j, ClosesHere d marker tabs p j) :=
  fun p => match closesAt d marker tabs p with
    | ⟨some j, h⟩ => isTrue ⟨j, (h j).mp rfl⟩
    | ⟨none, h⟩ => isFalse fun ⟨j, hj⟩ => nomatch (h j).mpr hj

def tryOutsidePhp (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Answer (outsidePhp L d i m) :=
  if h : L.php = true ∧ m.php = false then
    match find d [60, 63] i with
    | ⟨some k, hk⟩ => yes outsidePhp_unique _ ⟨h.1, h.2, .inl ⟨k, hk, rfl⟩⟩
    | ⟨none, hk⟩ => yes outsidePhp_unique _ ⟨h.1, h.2, .inr ⟨hk, rfl⟩⟩
  else no fun _ ht => h ⟨ht.1, ht.2.1⟩

def tryShebang (L : Spec) (d : ByteArray) (i : Nat) : Answer (shebang L d i) :=
  if h : i = 0 ∧ L.shebang = true ∧ Has d 0 [35, 33] ∧ byte d 2 ≠ 91 then
    let e := lineEnd d 0
    yes shebang_unique (lit e.1) ⟨h.2.1, h.1, h.2.2.1, h.2.2.2, e.1, e.2, rfl⟩
  else no fun _ ht => h ⟨ht.2.1, ht.1, ht.2.2.1, ht.2.2.2.1⟩

instance (d : ByteArray) (i : Nat) : Decidable (StartsLine d i) := inferInstanceAs (Decidable (_ ∨ _))

def tryRecipe (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Answer (recipe L d i m) :=
  if h : L.tabsRecipe = true ∧ (m.recipe = true ∨ (byte d i = 9 ∧ StartsLine d i)) then
    let e := lineEnd d i
    yes recipe_unique { code (e.1 + 1) with recipe := decide (i < beforeCr d i e.1 ∧ byte d (beforeCr d i e.1 - 1) = 92) }
      ⟨h.1, h.2, e.1, e.2, rfl⟩
  else no fun _ ht => h ⟨ht.1, ht.2.1⟩

theorem first_or_end {d : ByteArray} {P : Nat → Prop} {i o} (hi : i ≤ d.size) (h : Found (fun p => byte d (p - 1) = 10 ∧ ¬ P p) i o) :
    First (fun p => d.size ≤ p ∨ (byte d (p - 1) = 10 ∧ ¬ P p)) i (min (o.getD d.size) d.size) := by
  cases o with
  | some k =>
    refine ⟨by have := h.1; simp only [Option.getD_some]; omega, ?_, fun t h1 h2 => ?_⟩
    · simp only [Option.getD_some]
      by_cases hk : k ≤ d.size
      · rw [Nat.min_eq_left hk]; exact .inr h.2.1
      · exact .inl (by omega)
    · simp only [Option.getD_some] at h2
      rintro (h3 | h3)
      · omega
      · exact h.2.2 t h1 (by omega) h3
  | none =>
    refine ⟨by simp only [Option.getD_none]; omega, .inl (by simp), fun t h1 h2 => ?_⟩
    simp only [Option.getD_none] at h2
    rintro (h3 | h3)
    · omega
    · exact h t h1 h3

def tryYamlBlock (d : ByteArray) (i : Nat) (m : Mode) : Answer (yamlBlock d i m) :=
  match hm : m.yblk with
  | none => no fun _ ht => by obtain ⟨b, hb, -⟩ := ht; rw [hm] at hb; cases hb
  | some base =>
    if h : byte d i = 10 then
      have hi : i < d.size := inside (by rw [h]; decide)
      let r := findLine (fun p => ¬ Deeper d base p) d i
      yes yamlBlock_unique { lit (min (r.1.getD d.size) d.size) with yblk := some none } ⟨base, hm, h, _, first_or_end hi (by
        rcases r.2 with h1 | h1 | h1
        · exact h1
        · exact absurd h h1
        · omega), rfl⟩
    else no fun _ ht => h ht.choose_spec.2.1

def tryPhpClose (L : Spec) (d : ByteArray) (i : Nat) : Answer (phpClose L d i) :=
  if h : L.php = true ∧ Has d i [63, 62] then yes phpClose_unique _ ⟨h.1, h.2, rfl⟩
  else no fun _ ht => h ⟨ht.1, ht.2.1⟩

theorem has_extract {d : ByteArray} : ∀ (n i : Nat), i + n ≤ d.size →
    Has d i (d.extract i (i + n)).data.toList ∧ (d.extract i (i + n)).data.toList.length = n
  | 0, i, _ => by
    have : (d.extract i (i + 0)).data.toList = [] := by simp
    rw [this]; exact ⟨trivial, rfl⟩
  | n + 1, i, h => by
    have hs : i < d.data.size := by have : d.size = d.data.size := rfl; omega
    have e : (d.extract i (i + (n + 1))).data.toList = byte d i :: (d.extract (i + 1) (i + 1 + n)).data.toList := by
      have hl : i < d.data.toList.length := by simpa using hs
      simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
      rw [show i + (n + 1) - i = n + 1 by omega, show i + 1 + n - (i + 1) = n by omega, List.drop_eq_getElem_cons hl, List.take_succ_cons]
      rw [byte_eq (by omega)]; rfl
    have ih := has_extract (d := d) n (i + 1) (by omega)
    rw [e]
    exact ⟨⟨by omega, rfl, ih.1⟩, by rw [List.length_cons, ih.2]⟩

def tryHeredoc (L : Spec) (d : ByteArray) (i : Nat) : Answer (heredoc L d i) :=
  if h : L.heredoc = true ∧ Has d i [60, 60] ∧ byte d (i + 2) ≠ 60 then
    let tabs := decide (byte d (i + 2) = 45)
    let from_ := if tabs = true then i + 3 else i + 2
    let to_ := skip notMarkerEnd d from_
    let marker := (d.extract from_ to_.1).data.toList
    if h1 : marker ≠ [] ∧ 34 ∉ marker ∧ 39 ∉ marker then
      let q := lineEnd d to_.1
      if h2 : q.1 < d.size then
        have hf : to_.1 ≤ d.size := by have := q.2.1; omega
        have hx := has_extract (d := d) (to_.1 - from_) from_ (by have := to_.2.1; omega)
        have he : from_ + (to_.1 - from_) = to_.1 := by have := to_.2.1; omega
        have hm : Has d from_ marker ∧ marker.length = to_.1 - from_ := by rw [he] at hx; exact hx
        have h10 : byte d q.1 = 10 := by
          rcases q.2.2.1 with h | h
          · omega
          · simpa using h
        match hr : findLine (fun p => ∃ j, ClosesHere d marker tabs p j) d q.1 with
        | ⟨some p, hp⟩ =>
          have hp : First (fun p => byte d (p - 1) = 10 ∧ ∃ j, ClosesHere d marker tabs p j) (q.1 + 1) p := by
            rcases hp with hp | hp | hp
            · exact hp
            · exact absurd h10 hp
            · omega
          match closesAt d marker tabs p with
          | ⟨some j, hj⟩ => yes heredoc_unique (lit j) ⟨h.1, h.2.1, h.2.2, tabs, from_, to_.1, marker, q.1, rfl, rfl, to_.2,
              by rw [hm.2, he], hm.1, h1.1, h1.2.1, h1.2.2, q.2, h2, .inl ⟨p, j, hp, (hj j).mp rfl, rfl⟩⟩
          | ⟨none, hj⟩ => False.elim (by obtain ⟨j, h⟩ := hp.2.1.2; exact nomatch (hj j).mpr h)
        | ⟨none, hp⟩ => yes heredoc_unique (lit d.size) ⟨h.1, h.2.1, h.2.2, tabs, from_, to_.1, marker, q.1, rfl, rfl, to_.2,
            by rw [hm.2, he], hm.1, h1.1, h1.2.1, h1.2.2, q.2, h2, .inr ⟨fun p j h3 h4 h5 => by
              rcases hp with hp | hp | hp
              · exact hp p h3 ⟨h4, j, h5⟩
              · exact absurd h10 hp
              · omega, rfl⟩⟩
      else no fun _ ht => by
        obtain ⟨-, -, -, tabs', f', t', mk', q', rfl, rfl, g1, -, -, -, -, -, g4, g5, -⟩ := ht
        cases while_unique _ _ to_.2 g1
        cases while_unique _ _ q.2 g4
        exact h2 g5
    else no fun _ ht => by
      obtain ⟨-, -, -, tabs', f', t', mk', q', rfl, rfl, g1, g2, g3, g6, g7, g8, g4, g5, -⟩ := ht
      cases while_unique _ _ to_.2 g1
      have hx := has_extract (d := d) (to_.1 - from_) from_ (by have := to_.2.1; have := g4.1; omega)
      have he : from_ + (to_.1 - from_) = to_.1 := by have := to_.2.1; omega
      rw [he] at hx
      have hm : marker = mk' := has_ext (hx.2.trans (by have g2 : to_.1 = from_ + mk'.length := g2; omega)) hx.1 g3
      exact h1 (hm ▸ ⟨g6, g7, g8⟩)
  else no fun _ ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩

def tryHereString (L : Spec) (d : ByteArray) (i : Nat) : Answer (hereString L d i) :=
  match hh : L.here.find? (fun h => decide (Has d i h.1 ∧ Has d (hereStart d i h) [10])) with
  | none => no fun _ ht => by obtain ⟨h, h1, -⟩ := ht; rw [hh] at h1; cases h1
  | some h =>
    have hn : Has d (hereStart d i h) [10] := by have := List.find?_some hh; simp only [decide_eq_true_eq] at this; exact this.2
    match findLine (fun p => Has d p h.2) d (hereStart d i h) with
    | ⟨some p, hp⟩ => yes hereString_unique (lit (p + h.2.length)) ⟨h, hh, .inl ⟨p, by
        rcases hp with hp | hp | hp
        · exact hp
        · exact absurd hn.2.1 hp
        · exact absurd hn.1 (by omega), rfl⟩⟩
    | ⟨none, hp⟩ => yes hereString_unique (lit d.size) ⟨h, hh, .inr ⟨fun p h1 h2 h3 => by
        rcases hp with hp | hp | hp
        · exact hp p h1 ⟨h2, h3⟩
        · exact absurd hn.2.1 hp
        · exact absurd hn.1 (by omega), rfl⟩⟩

def tryCharPrefix (L : Spec) (d : ByteArray) (i : Nat) : Answer (charPrefix L d i) :=
  match h : L.chars.find? (fun p => decide (Has d i p)) with
  | some p => yes charPrefix_unique _ ⟨p, h, rfl⟩
  | none => no fun _ ht => by obtain ⟨p, h1, -⟩ := ht; rw [h] at h1; cases h1

def tryLineString (L : Spec) (d : ByteArray) (i : Nat) : Answer (lineString L d i) :=
  if h : ∃ p ∈ L.lineStrs, Has d i p then
    let e := lineEnd d i
    yes lineString_unique (lit e.1) ⟨h, e.1, e.2, rfl⟩
  else no fun _ ht => h ht.1

def longBracket (d : ByteArray) (i : Nat) : {o : Option Nat // ∀ j, o = some j ↔ LongBracket d i j} :=
  if h : Has d i [91] then
    let k := skip (· == 61) d (i + 1)
    if h1 : Has d k.1 [91] then
      let j := past d (93 :: List.replicate (k.1 - (i + 1)) 61 ++ [93]) (k.1 + 1)
      ⟨some j.1, fun x => ⟨fun hx => by cases hx; exact ⟨h, k.1, k.2, h1, j.2⟩, fun hx => by
        rw [longBracket_unique _ _ hx ⟨h, k.1, k.2, h1, j.2⟩]⟩⟩
    else ⟨none, fun x => ⟨fun hx => (nomatch hx), fun ⟨_, k', hk', h2, _⟩ => by
      cases while_unique _ _ k.2 hk'; exact absurd h2 h1⟩⟩
  else ⟨none, fun x => ⟨fun hx => (nomatch hx), fun hx => absurd hx.1 h⟩⟩

def tryLongComment (L : Spec) (d : ByteArray) (i : Nat) : Answer (longComment L d i) :=
  if h : L.longBracket = true ∧ Has d i [45, 45] then
    match longBracket d (i + 2) with
    | ⟨some j, hj⟩ => yes longComment_unique (com j) ⟨h.1, h.2, j, (hj j).mp rfl, rfl⟩
    | ⟨none, hj⟩ => no fun _ ⟨_, _, j, h1, _⟩ => nomatch (hj j).mpr h1
  else no fun _ ht => h ⟨ht.1, ht.2.1⟩

def tryLongString (L : Spec) (d : ByteArray) (i : Nat) : Answer (longString L d i) :=
  if h : L.longBracket = true then
    match longBracket d i with
    | ⟨some j, hj⟩ => yes longString_unique (lit j) ⟨h, j, (hj j).mp rfl, rfl⟩
    | ⟨none, hj⟩ => no fun _ ⟨_, j, h1, _⟩ => nomatch (hj j).mpr h1
  else no fun _ ht => h ht.1

def tryCdata (L : Spec) (d : ByteArray) (i : Nat) : Answer (cdata L d i) :=
  match h : L.cdata.find? (fun c => decide (Has d i c.1)) with
  | some c =>
    let j := past d c.2 (i + c.1.length)
    yes cdata_unique (lit j.1) ⟨c, h, j.1, j.2, rfl⟩
  | none => no fun _ ht => by obtain ⟨p, h1, -⟩ := ht; rw [h] at h1; cases h1

def tryDollarString (L : Spec) (d : ByteArray) (i : Nat) : Answer (dollarString L d i) :=
  if h : L.dollar = true ∧ Has d i [36] ∧ (byte d (i + 1) = 95 ∨ isAlpha (byte d (i + 1)) = true ∨ byte d (i + 1) = 36) then
    let k := skip isTagByte d (i + 1)
    if h1 : Has d k.1 [36] then
      let j := past d (d.extract i (k.1 + 1)).data.toList (k.1 + 1)
      yes dollarString_unique (lit j.1) ⟨h.1, k.1 + 1, ⟨h.2.1, h.2.2, k.1, k.2, h1, rfl⟩, j.1, j.2, rfl⟩
    else no fun _ ⟨_, _, ⟨_, _, k', hk', h2, _⟩, _⟩ => by cases while_unique _ _ k.2 hk'; exact h1 h2
  else no fun _ ⟨h1, _, ⟨h2, h3, _⟩, _⟩ => h ⟨h1, h2, h3⟩

def tryUrlCall (L : Spec) (d : ByteArray) (i : Nat) : Answer (urlCall L d i) :=
  if h : L.url = true ∧ lower (byte d i) = 117 ∧ lower (byte d (i + 1)) = 114 ∧ lower (byte d (i + 2)) = 108 ∧ byte d (i + 3) = 40 then
    let j := parensEnd d 0 0 (i + 3)
    yes urlCall_unique (lit j.1) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, j.1, j.2, rfl⟩
  else no fun _ ⟨h1, h2, h3, h4, h5, _⟩ => h ⟨h1, h2, h3, h4, h5⟩

def tryEscaped (L : Spec) (d : ByteArray) (i : Nat) : Answer (escaped L d i) :=
  if h : L.escape ≠ [] ∧ Has d i L.escape then yes escaped_unique _ ⟨h.1, h.2, rfl⟩
  else no fun _ ht => h ⟨ht.1, ht.2.1⟩

def tryRubyBlock (L : Spec) (d : ByteArray) (i : Nat) : Answer (rubyBlock L d i) :=
  if h : L.rubyDoc = true ∧ Has d i [61, 98, 101, 103, 105, 110] ∧ StartsLine d i then
    match find d [10, 61, 101, 110, 100] i with
    | ⟨some k, hk⟩ =>
      let e := lineEnd d (k + 1)
      yes rubyBlock_unique (com e.1) ⟨h.1, h.2.2, h.2.1, .inl ⟨k, e.1, hk, e.2, rfl⟩⟩
    | ⟨none, hk⟩ => yes rubyBlock_unique (com d.size) ⟨h.1, h.2.2, h.2.1, .inr ⟨hk, rfl⟩⟩
  else no fun _ ht => h ⟨ht.1, ht.2.2.1, ht.2.1⟩

def charEnd (d : ByteArray) (i : Nat) : {o : Option Nat // ∀ j, o = some j ↔ CharEnd d i j} :=
  if h : byte d (i + 1) = 92 then
    let k := skip (fun b => b != 39 && b != 10) d (i + 2)
    if h1 : byte d k.1 = 39 ∧ k.1 < i + 16 then
      have hc : CharEnd d i (k.1 + 1) := .inl ⟨h, k.1, ⟨k.2.1, .inl h1.1, fun t h2 h3 => by
        have := k.2.2.2 t h2 h3; simp at this; intro hx; rcases hx with hx | hx <;> simp [hx] at this⟩, h1.1, h1.2, rfl⟩
      ⟨some (k.1 + 1), fun j => ⟨fun hj => by cases hj; exact hc, fun hj => by rw [charEnd_unique _ _ hc hj]⟩⟩
    else ⟨none, fun j => ⟨fun hj => (nomatch hj), fun hj => by
      rcases hj with ⟨-, k', hk', h2, h3, -⟩ | ⟨h2, -⟩
      · have : While d (fun b => b != 39 && b != 10) (i + 2) k' := ⟨hk'.1, .inr (by simp [h2]), fun t h4 h5 => by
          have := hk'.2.2 t h4 h5
          have hin : ¬ d.size ≤ t := by have := inside (d := d) (t := k') (by rw [h2]; decide); omega
          simp only [not_or] at this
          simp [hin, this]⟩
        cases while_unique _ _ k.2 this
        exact absurd ⟨h2, h3⟩ h1
      · exact absurd h h2⟩⟩
  else if h1 : byte d (i + 1) ≠ 10 ∧ byte d (i + 1) ≠ 39 ∧ Has d (i + 1 + utf8Len (byte d (i + 1))) [39] then
    have hc : CharEnd d i (i + 1 + utf8Len (byte d (i + 1)) + 1) := .inr ⟨h, h1.1, h1.2.1, rfl, h1.2.2⟩
    ⟨some (i + 1 + utf8Len (byte d (i + 1)) + 1), fun j => ⟨fun hj => by cases hj; exact hc, fun hj => by rw [charEnd_unique _ _ hc hj]⟩⟩
  else ⟨none, fun j => ⟨fun hj => (nomatch hj), fun hj => by
    rcases hj with ⟨h2, -⟩ | ⟨-, h2, h3, -, h4⟩
    · exact absurd h2 h
    · exact absurd ⟨h2, h3, h4⟩ h1⟩⟩

def tryCharLiteral (L : Spec) (d : ByteArray) (i : Nat) : Answer (charLiteral L d i) :=
  if h : L.charLit = true ∧ byte d i = 39 ∧
      (L.charIdent = true → isIdent (before d i) = false ∧ before d i ≠ 39 ∧ before d i ≠ 46) then
    match charEnd d i with
    | ⟨some j, hj⟩ => yes charLiteral_unique (lit j) ⟨h.1, h.2.1, h.2.2, j, (hj j).mp rfl, rfl⟩
    | ⟨none, hj⟩ => no fun _ ⟨_, _, _, j, h1, _⟩ => nomatch (hj j).mpr h1
  else no fun _ ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩

def tryRawString (L : Spec) (d : ByteArray) (i : Nat) : Answer (rawString L d i) :=
  if h : L.rawStr = true ∧ (Has d i [98, 114] ∨ Has d i [114]) ∧ isIdent (before d i) = false then
    let r := if Has d i [98, 114] then i + 2 else i + 1
    have hr : Has d i [98, 114] ∧ r = i + 2 ∨ Has d i [114] ∧ r = i + 1 := by
      by_cases hb : Has d i [98, 114]
      · exact .inl ⟨hb, ite_eq_left hb⟩
      · exact .inr ⟨h.2.1.resolve_left hb, ite_eq_right hb⟩
    let k := skip (· == 35) d r
    if h1 : Has d k.1 [34] then
      let j := past d (34 :: List.replicate (k.1 - r) 35) (k.1 + 1)
      yes rawString_unique (lit j.1) ⟨h.1, h.2.2, r, k.1, j.1, hr, k.2, h1, j.2, rfl⟩
    else no fun _ ⟨_, _, r', k', _, hr', hk', h2, _, _⟩ => by
      have : r = r' := by
        rcases hr with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases hr' with ⟨h', e'⟩ | ⟨h', e'⟩
        · omega
        · have := h.2.1.symm.trans h'.2.1; exact absurd this (by decide)
        · have := h.2.1.symm.trans h'.2.1; exact absurd this (by decide)
        · omega
      subst this
      cases while_unique _ _ k.2 hk'
      exact h1 h2
  else no fun _ ⟨h1, h2, _, _, _, hr, _⟩ => h ⟨h1, hr.imp And.left And.left, h2⟩

def tryCppRawString (L : Spec) (d : ByteArray) (i : Nat) : Answer (cppRawString L d i) :=
  if h : L.cppRaw = true ∧ Has d i [82, 34] ∧ isIdent (before d i) = false then
    let k := skip cppDelim d (i + 2)
    if h1 : k.1 ≤ i + 18 ∧ Has d k.1 [40] then
      let j := past d (41 :: (d.extract (i + 2) k.1).data.toList ++ [34]) (k.1 + 1)
      yes cppRawString_unique (lit j.1) ⟨h.1, h.2.2, h.2.1, k.1, j.1, k.2, h1.1, h1.2, j.2, rfl⟩
    else no fun _ ⟨_, _, _, k', _, hk', h2, h3, _⟩ => by cases while_unique _ _ k.2 hk'; exact h1 ⟨h2, h3⟩
  else no fun _ ht => h ⟨ht.1, ht.2.2.1, ht.2.1⟩

def tryQuestionChar (L : Spec) (d : ByteArray) (i : Nat) : Answer (questionChar L d i) :=
  if h : L.qmark = true ∧ byte d i = 63 ∧ isIdent (before d i) = false ∧ i + 1 < d.size then
    yes questionChar_unique _ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩
  else no fun _ ⟨h1, h2, h3, h4, _⟩ => h ⟨h1, h2, h3, h4⟩

def sigilEnd (d : ByteArray) (o : UInt8) (s : Nat) : {r : Option Nat // ∀ j, r = some j ↔ SigilEnd d o s j} :=
  have pack {j} (hj : SigilEnd d o s j) : ∀ x, some j = some x ↔ SigilEnd d o s x := fun x =>
    ⟨fun e => by cases e; exact hj, fun hx => by rw [sigilEnd_unique _ _ hj hx]⟩
  if h : (o = 34 ∨ o = 39) ∧ Has d s [o, o] then
    match find d [o, o, o] (s + 2) with
    | ⟨some k, hk⟩ =>
      let j := skip isAlpha d (k + 3)
      ⟨some j.1, pack (by simp only [SigilEnd, h, and_self, ↓reduceIte]; exact .inl ⟨k, hk, j.2⟩)⟩
    | ⟨none, hk⟩ => ⟨some d.size, pack (by simp only [SigilEnd, h, and_self, ↓reduceIte]; exact .inr ⟨hk, trivial⟩)⟩
  else if h1 : o ∈ ([47, 124, 34, 39, 40, 91, 123, 60] : Bytes) then
    let e := sigilBody d (sigilClose o) s
    let j := skip isAlpha d e.1
    ⟨some j.1, pack (by simp only [SigilEnd, h, ↓reduceIte]; exact ⟨h1, e.1, e.2, j.2⟩)⟩
  else ⟨none, fun x => ⟨fun e => (nomatch e), fun hx => by simp only [SigilEnd, h, ↓reduceIte] at hx; exact absurd hx.1 h1⟩⟩

def trySigil (L : Spec) (d : ByteArray) (i : Nat) : Answer (sigil L d i) :=
  if h : L.sigils = true ∧ byte d i = 126 ∧ isAlpha (byte d (i + 1)) = true then
    let k := skip isAlpha d (i + 1)
    match sigilEnd d (byte d k.1) (k.1 + 1) with
    | ⟨some j, hj⟩ => yes sigil_unique (lit j) ⟨h.1, h.2.1, h.2.2, k.1, j, k.2, (hj j).mp rfl, rfl⟩
    | ⟨none, hj⟩ => no fun _ ⟨_, _, _, k', j, hk', h1, _⟩ => by cases while_unique _ _ k.2 hk'; exact nomatch (hj j).mpr h1
  else no fun _ ⟨h1, h2, h3, _⟩ => h ⟨h1, h2, h3⟩

def tryHoleEdge (d : ByteArray) (i : Nat) (m : Mode) : Answer (holeEdge d i m) :=
  match hm : m.ip with
  | [] => no fun _ ⟨_, _, _, h, _⟩ => by rw [hm] at h; cases h
  | (depth, q) :: rest =>
    if h : byte d i = q.ob then yes holeEdge_unique _ ⟨depth, q, rest, hm, .inl ⟨h, rfl⟩⟩
    else if h1 : byte d i = q.cb then
      match depth, hm with
      | 0, hm =>
        let r := holeEnd d q (i + 1)
        yes holeEdge_unique { lit r.1.1 with ip := some (if r.1.2 = true then (0, q) :: rest else rest) }
          ⟨0, q, rest, hm, .inr ⟨h, h1, .inr ⟨rfl, r.1.1, r.1.2, r.2, rfl⟩⟩⟩
      | outer + 1, hm => yes holeEdge_unique _ ⟨outer + 1, q, rest, hm, .inr ⟨h, h1, .inl ⟨outer, rfl, rfl⟩⟩⟩
    else no fun _ ⟨_, _, _, h2, h3⟩ => by
      rw [hm] at h2; cases h2
      rcases h3 with ⟨h3, -⟩ | ⟨-, h3, -⟩
      · exact h h3
      · exact h1 h3

def tryHoleString (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Answer (holeString L d i m) :=
  match h : L.istrs.find? (fun q => decide (Has d i q.op ∧ WordFits d m q.word)) with
  | some q =>
    let r := holeEnd d q.m (i + q.op.length)
    yes holeString_unique { lit r.1.1 with ip := if r.1.2 = true then some ((0, q.m) :: m.ip) else none }
      ⟨q, h, r.1.1, r.1.2, r.2, rfl⟩
  | none => no fun _ ⟨_, h1, _⟩ => by rw [h] at h1; cases h1

def tryQuotedString (L : Spec) (d : ByteArray) (i : Nat) : Answer (quotedString L d i) :=
  if h : L.yaml = true → (byte d i = 39 ∨ byte d i = 34) → OnlyBlankBefore d i ∨ before d i ∈ ([32, 9, 58, 91, 123, 44, 45, 63] : Bytes) then
    match hq : L.strs.find? (fun q => decide (Has d i q.op)) with
    | some q =>
      let j := strEnd d q (i + q.op.length)
      yes quotedString_unique (lit j.1) ⟨h, q, hq, j.1, j.2, rfl⟩
    | none => no fun _ ⟨_, _, h1, _⟩ => by rw [hq] at h1; cases h1
  else no fun _ ht => h ht.1

def tryBlockComment (L : Spec) (d : ByteArray) (i : Nat) : Answer (blockComment L d i) :=
  match h : L.blocks.find? (fun q => decide (Has d i q.op)) with
  | some q =>
    let j := blockEnd d q 1 (i + q.op.length)
    yes blockComment_unique (com j.1) ⟨q, h, j.1, j.2, rfl⟩
  | none => no fun _ ⟨_, h1, _⟩ => by rw [h] at h1; cases h1

instance decDash (d : ByteArray) (i : Nat) : Decidable (∀ k, While d (· == 45) i k → hsSym (byte d k) = false) :=
  let k := skip (· == 45) d i
  if h : hsSym (byte d k.1) = false then isTrue fun k' hk' => by cases while_unique _ _ k.2 hk'; exact h
  else isFalse fun hh => h (hh k.1 k.2)

instance (L : Spec) (d : ByteArray) (i : Nat) (p : Bytes) : Decidable (MarkerFits L d i p) := inferInstanceAs (Decidable (_ ∧ _))

theorem find_split {α : Type} {P : α → Prop} [DecidablePred P] : ∀ {xs : List α} {x}, xs.find? (fun a => decide (P a)) = some x →
    ∃ a b, xs = a ++ x :: b ∧ P x ∧ ∀ q ∈ a, ¬ P q := by
  intro xs x h
  obtain ⟨h1, a, b, h2, h3⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨a, b, h2, by simpa using h1, fun q hq => by simpa using h3 q hq⟩

def tryLineComment (L : Spec) (d : ByteArray) (i : Nat) : Answer (lineComment L d i) :=
  match h : L.line.find? (fun p => decide (MarkerFits L d i p)) with
  | some p =>
    have hs := find_split h
    if hc : L.lineCont = true then
      let j := contEnd d (i + p.length)
      yes lineComment_unique (com j.1) (by
        obtain ⟨a, b, h1, h2, h3⟩ := hs
        exact ⟨p, a, b, h1, h2, h3, by simp only [hc, ↓reduceIte]; exact ⟨j.1, j.2, rfl⟩⟩)
    else
      let e := lineEnd d (i + p.length)
      yes lineComment_unique (com (if e.1 < d.size then beforeCr d (i + p.length) e.1 else e.1)) (by
        obtain ⟨a, b, h1, h2, h3⟩ := hs
        exact ⟨p, a, b, h1, h2, h3, by simp only [hc]; exact ⟨e.1, e.2, rfl⟩⟩)
  | none => no fun _ ⟨p, a, b, h1, h2, _⟩ => by
    have := List.find?_eq_none.mp h p (by rw [h1]; simp)
    exact this (by simpa using h2)

def regexWordList : {w : List Bytes // w = regexWords} := ⟨regexWords, rfl⟩

instance (d : ByteArray) (i : Nat) (m : Mode) : Decidable (RegexMayStart d i m) := inferInstanceAs (Decidable (_ ∧ _))

def tryRegexLiteral (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : Answer (regexLiteral L d i m) :=
  if h : L.regex = true ∧ byte d i = 47 ∧ RegexMayStart d i m then
    match regexEnd d false (i + 1) with
    | ⟨some k, hk⟩ =>
      let j := skip isAlpha d k
      yes regexLiteral_unique (lit j.1) ⟨h.1, h.2.1, h.2.2, k, j.1, hk, j.2, rfl⟩
    | ⟨none, hk⟩ => no fun _ ⟨_, _, _, _, _, h1, _⟩ => nomatch walk_unique _ _ hk h1
  else no fun _ ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩

def firstKey (d : ByteArray) (i s : Nat) (hs : s ≤ i) : {k // First (fun t => t = i ∨ (byte d t ≠ 32 ∧ byte d t ≠ 45)) s k} :=
  if h : s = i ∨ (byte d s ≠ 32 ∧ byte d s ≠ 45) then ⟨s, first_here h⟩
  else
    let r := firstKey d i (s + 1) (by omega)
    ⟨r.1, first_step h r.2⟩
termination_by i - s

def keyColumn (d : ByteArray) (i : Nat) : {c // KeyColumn d i c} :=
  let s := lineStart d i
  let k := firstKey d i s.1 s.2.1
  ⟨if k.1 = i then 0 else k.1 - s.1, s.1, k.1, s.2, k.2, rfl⟩

def tryYamlHeader (L : Spec) (d : ByteArray) (i : Nat) : Answer (yamlHeader L d i) :=
  if h : L.yaml = true ∧ (byte d i = 124 ∨ byte d i = 62) ∧ (before d i = 32 ∨ before d i = 58 ∨ before d i = 45) then
    let a := skip (fun c => c == 43 || c == 45 || isDigit c) d (i + 1)
    let k := skip (fun c => c == 32 || c == 9) d a.1
    if h1 : d.size ≤ k.1 ∨ byte d k.1 = 10 ∨ byte d k.1 = 13 ∨ byte d k.1 = 35 then
      let c := keyColumn d i
      yes yamlHeader_unique { code (i + 1) with yblk := some (some c.1) } ⟨h.1, h.2.1, h.2.2, ⟨a.1, k.1, a.2, k.2, h1⟩, c.1, c.2, rfl⟩
    else no fun _ ⟨_, _, _, ⟨a', k', ha', hk', h2⟩, _⟩ => by
      cases while_unique _ _ a.2 ha'
      cases while_unique _ _ k.2 hk'
      exact h1 h2
  else no fun _ ht => h ⟨ht.1, ht.2.1, ht.2.2.1⟩

@[macro_inline] def orNext {i : Nat} {r : Rule} {rs : List Rule} (a : Answer r) (k : {t // FirstRule i rs t}) :
    {t // FirstRule i (r :: rs) t} :=
  match a with
  | ⟨some t, h⟩ => ⟨t, .inl ((h t).mp rfl)⟩
  | ⟨none, h⟩ => ⟨k.1, .inr ⟨fun u hu => (nomatch (h u).mpr hu), k.2⟩⟩

def token (L : Spec) (d : ByteArray) (i : Nat) (m : Mode) : {t // FirstRule i (rules L d i m) t} :=
  orNext (tryOutsidePhp L d i m) <| orNext (tryShebang L d i) <| orNext (tryRecipe L d i m) <| orNext (tryYamlBlock d i m) <|
  orNext (tryPhpClose L d i) <| orNext (tryHeredoc L d i) <| orNext (tryHereString L d i) <| orNext (tryCharPrefix L d i) <|
  orNext (tryLineString L d i) <| orNext (tryLongComment L d i) <| orNext (tryLongString L d i) <| orNext (tryCdata L d i) <|
  orNext (tryDollarString L d i) <| orNext (tryUrlCall L d i) <| orNext (tryEscaped L d i) <| orNext (tryRubyBlock L d i) <|
  orNext (tryCharLiteral L d i) <| orNext (tryRawString L d i) <| orNext (tryCppRawString L d i) <|
  orNext (tryQuestionChar L d i) <| orNext (trySigil L d i) <| orNext (tryHoleEdge d i m) <| orNext (tryHoleString L d i m) <|
  orNext (tryQuotedString L d i) <| orNext (tryBlockComment L d i) <| orNext (tryLineComment L d i) <|
  orNext (tryRegexLiteral L d i m) <| orNext (tryYamlHeader L d i) ⟨code (i + 1), rfl⟩

end Cleanker.Read
