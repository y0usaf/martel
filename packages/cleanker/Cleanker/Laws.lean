import Cleanker.Clean

namespace Cleanker.Laws

open Cleanker.Core Cleanker.Meaning Cleanker.Read Cleanker.Rewrite Cleanker.Scan Cleanker.Policy Cleanker.Clean

def visible (t : Bytes) : Bytes := t.filter (!isSp ·)

def without (d : ByteArray) (p : Nat) : List Cut → Bytes
  | [] => slice d p d.size
  | c :: cs => slice d p c.s ++ c.rep.data.toList ++ without d c.e cs

@[simp] theorem visible_append {a b : Bytes} : visible (a ++ b) = visible a ++ visible b := List.filter_append ..

theorem visible_blank {t : Bytes} : allBlank t = true ↔ visible t = [] := by
  simp [allBlank, visible, List.filter_eq_nil_iff, List.all_eq_true]

theorem slice_split {d : ByteArray} {a m z} (h1 : a ≤ m) (h2 : m ≤ z) (h3 : z ≤ d.size) : slice d a z = slice d a m ++ slice d m z := by
  by_cases h : a = m
  · subst h; rw [slice_stop (Nat.le_refl _)]; rfl
  · rw [slice_cons (by omega) h3, slice_cons (z := m) (by omega) (by omega), slice_split (a := a + 1) (by omega) h2 h3]; rfl
termination_by m - a

theorem line_byte {d : ByteArray} {p e} (h : LineEnd d p e) (hs : e < d.size) : byte d e = 10 := by
  rcases h.2.1 with h | h
  · omega
  · simpa using h

theorem visible_line {d : ByteArray} {p e z} (h : LineEnd d p e) (h1 : e < z) (h2 : z ≤ d.size) :
    visible (slice d p z) = visible (slice d p e) ++ visible (slice d (e + 1) z) := by
  rw [slice_split h.1 (Nat.le_of_lt h1) h2, slice_cons h1 h2, line_byte h (by omega), visible_append]; rfl

theorem without_line {d : ByteArray} {p e cs} (h : LineEnd d p e) (hp : p ≤ d.size) (hf : Fits d p cs) (hc : ∀ c, cs.head? = some c → e < c.s) :
    visible (without d p cs) = visible (slice d p e) ++ visible (without d (e + 1) cs) := by
  cases cs with
  | nil =>
    have he : e ≤ d.size := by
      rcases Nat.lt_or_ge d.size e with h1 | h1
      · exact absurd (.inl (Nat.le_refl _)) (h.2.2 d.size hp h1)
      · exact h1
    simp only [without]
    rcases Nat.lt_or_ge e d.size with h1 | h1
    · exact visible_line h h1 (Nat.le_refl _)
    · rw [show e = d.size by omega, slice_stop (a := d.size + 1) (by omega)]; simp [visible]
  | cons c cs =>
    have := hf.2.1; have := hf.2.2.1
    simp only [without, visible_append, visible_line h (hc c rfl) (by omega), List.append_assoc]

theorem gap_visible {a b : Bytes} : visible (gap a b) = [] := by unfold gap; split <;> rfl

theorem row_text {d st p cs w} (h : RowOf d st p cs w) (hf : Fits d p cs) (hp : p ≤ d.size) :
    visible (without d p cs) = visible w.text ++ visible (without d w.next w.rest) ∧ Fits d w.next w.rest := by
  induction h with
  | stop h1 h2 => exact ⟨without_line h1 hp hf h2, fits_later hf h2⟩
  | replace _ _ _ _ _ _ ih =>
    have := ih hf.2.2.2 hf.2.2.1
    exact ⟨by simp only [without, visible_append, this.1, List.append_assoc], this.2⟩
  | remove _ _ h3 _ _ _ ih =>
    have := ih hf.2.2.2 hf.2.2.1
    exact ⟨by simp only [without, h3, visible_append, this.1, gap_visible, List.append_assoc, List.nil_append], this.2⟩
  | split _ _ h3 => exact ⟨by simp only [without, h3, visible_append, List.append_nil], hf.2.2.2⟩

theorem trimEnd_visible (t : Bytes) : visible (trimEnd t) = visible t := by
  have key : ∀ l : Bytes, visible (l.dropWhile isSp) = visible l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.dropWhile_cons]
      split
      · rename_i h; rw [ih]; simp [visible, h]
      · rfl
  unfold trimEnd visible
  rw [List.filter_reverse]
  have := key t.reverse
  unfold visible at this
  rw [this, List.filter_reverse, List.reverse_reverse]

theorem shown_visible (w : Row) : visible w.shown = visible w.text := by
  unfold Row.shown
  split
  · rw [visible_append, trimEnd_visible]; split <;> simp [visible, isSp]
  · rfl

theorem join_visible (t : Bytes) (ts : List Bytes) : visible (joinLines (t :: ts)) = visible t ++ visible (joinLines ts) := by
  cases ts with
  | nil => simp [joinLines, visible]
  | cons u ts =>
    show visible (t ++ 10 :: joinLines (u :: ts)) = _
    rw [visible_append]; rfl

theorem lines_text {d st p cs ts} (h : Lines d st p cs ts) (hf : Fits d p cs) : visible (joinLines ts) = visible (without d p cs) := by
  induction h with
  | done h => simp only [without, slice_stop (Nat.le_of_lt h)]; rfl
  | keep h1 h2 _ ih =>
    have := row_text h2 hf h1
    rw [join_visible, shown_visible, this.1, ih this.2]
  | dropBlank h1 h2 h3 _ ih =>
    have := row_text h2 hf h1
    rw [this.1, ih this.2, visible_blank.mp h3]; rfl

theorem tidied_text {d cs new} (h : Tidied d cs new) (hf : Fits d 0 cs) : visible new.data.toList = visible (without d 0 cs) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, ts, h1, h2⟩
  · rw [without, slice_all]
  · rw [h2, lines_text h1 hf]

theorem picks_fit {d ns cs p rest out} (h : Picks d ns cs p rest out) : Fits d p out := by
  induction h with
  | done => trivial
  | keep _ _ ih => exact ih
  | covered _ _ _ ih => exact ih
  | replace _ _ h3 h4 h5 _ h7 _ ih =>
    have := h7.1
    exact ⟨h3, h4, h5, fits_weaken (by simp only; split <;> omega) ih⟩
  | remove _ _ h3 h4 h5 h6 _ ih =>
    have := h6.2.1
    split
    · exact ⟨h3, by assumption, by simp only; omega, fits_weaken (by simp only; omega) ih⟩
    · exact fits_weaken (by omega) ih

theorem only_cuts_change_text {lang d new} (h : Cleaned lang d new) :
    ∃ ns cs, Scan.Found lang d ns ∧ Picks d (ns.map toRw) (containers lang d).1.toList 0 (ns.map toRw) cs ∧
      visible new.data.toList = visible (without d 0 cs) := by
  obtain ⟨ns, cs, h1, h2, h3⟩ := h
  exact ⟨ns, cs, h1, h2, tidied_text h3 (picks_fit h2)⟩

theorem eol_unique {d s e} : Unique (BeforeEol d s e) := by
  have key : ∀ {a b}, BeforeEol d s e a → BeforeEol d s e b → a < b → False := fun {a b} ha hb h => by
    rcases hb.2.2.2 with h1 | h1
    · have := ha.1; omega
    · have := ha.2.2.1 (b - 1) (by omega) (by have := hb.2.1; omega)
      rw [h1] at this; cases this
  intro a b ha hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (key ha hb h).elim
  · exact h
  · exact (key hb ha h).elim

theorem picks_unique {d ns cs p rest} : Unique (Picks d ns cs p rest) := by
  intro a b ha
  induction ha generalizing b with
  | done => intro hb; cases hb; rfl
  | keep h _ ih => intro hb; cases hb with
    | keep _ g => exact ih _ g
    | covered g | replace g | remove g => rw [h] at g; cases g
  | covered h h1 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ _ g => exact ih _ g
    | replace _ _ g1 g2 g3 | remove _ _ g1 g2 g3 => exact absurd ⟨g1, g2, g3⟩ h1
  | replace h h1 h2 h3 h4 h5 h6 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ g => exact absurd ⟨h2, h3, h4⟩ g
    | replace _ _ _ _ _ g5 g6 g7 => cases while_unique _ _ h5 g5; cases while_unique _ _ h6 g6; rw [ih _ g7]
    | remove _ g => exact absurd g h1
  | remove h h1 h2 h3 h4 h5 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ g => exact absurd ⟨h2, h3, h4⟩ g
    | replace _ g => exact absurd h1 g
    | remove _ _ _ _ _ g5 g6 => cases eol_unique _ _ h5 g5; rw [ih _ g6]

theorem found_unique {lang d} : Unique (Scan.Found lang d) := by
  rintro a b ⟨ps, h, rfl⟩ ⟨qs, g, rfl⟩
  rw [reading_unique _ _ _ _ h g]

theorem one_result_up_to_blank_lines {lang d a b} (ha : Cleaned lang d a) (hb : Cleaned lang d b) :
    ∃ ts us, a.data.toList = joinLines ts ∧ b.data.toList = joinLines us ∧ solid ts = solid us := by
  obtain ⟨ns, cs, h1, h2, h3⟩ := ha
  obtain ⟨ms, es, g1, g2, g3⟩ := hb
  cases found_unique _ _ h1 g1
  cases picks_unique _ _ h2 g2
  rcases h3 with ⟨h, rfl⟩ | ⟨h, ts, h4, h5⟩ <;> rcases g3 with ⟨g, rfl⟩ | ⟨g, us, g4, g5⟩
  · exact ⟨[_], [_], rfl, rfl, rfl⟩
  · exact absurd h g
  · exact absurd g h
  · exact ⟨ts, us, h5, g5, lines_unique h4 g4⟩

def Plain (lang : String) : Prop := lang ≠ "Html" ∧ lang ≠ "Python" ∧ lang ≠ "Tsx"

def removable (d : ByteArray) (x : Nat × Nat) : Bool := !isKeep (nodeAt d 0 x).text

def Ordered (d : ByteArray) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | p, x :: xs => p ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ d.size ∧ Ordered d x.2 xs

theorem ordered_weaken {d p q xs} (h : p ≤ q) (hx : Ordered d q xs) : Ordered d p xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.le_trans h hx.1, hx.2⟩

theorem reads_ordered {L d i m ps} (h : Reads L d i m ps) : Ordered d i (comments ps) := by
  induction h with
  | done => trivial
  | piece h1 _ h3 _ ih =>
    unfold comments
    rw [List.filter_cons]
    split
    · exact ⟨Nat.le_refl _, by simp only; omega, by simp only; omega, ih⟩
    · exact ordered_weaken (by omega) ih

def CutsAre (d : ByteArray) (xs : List (Nat × Nat)) (cs : List Cut) : Prop :=
  (∀ x ∈ xs, visible (slice d x.1 x.2) ≠ [] → ∃ c ∈ cs, c.s = x.1 ∧ BeforeEol d x.1 x.2 c.e) ∧
    ∀ c ∈ cs, c.rep = ByteArray.empty ∧ ∃ x ∈ xs, c.s = x.1 ∧ BeforeEol d x.1 x.2 c.e

theorem eol_blank {d : ByteArray} {a z} (hz : z ≤ d.size) (h : ∀ t, a ≤ t → t < z → isEol (byte d t) = true) : visible (slice d a z) = [] := by
  by_cases e : a < z
  · rw [slice_cons e hz]
    have h1 := h a (Nat.le_refl _) e
    have h2 : isSp (byte d a) = true := by simp only [isEol, Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> rw [h1] <;> rfl
    have := eol_blank (a := a + 1) hz fun t h3 h4 => h t (by omega) h4
    simp only [visible, List.filter_cons, h2] at this ⊢; exact this
  · rw [slice_stop (by omega)]; rfl
termination_by z - a

theorem picks_exact {d ns} : ∀ {xs p cs}, Picks d ns [] p (xs.map fun x => toRw (nodeAt d 0 x)) cs → Ordered d p xs →
    CutsAre d (xs.filter (removable d)) cs
  | [], _, _, h, _ => by cases h; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | x :: xs, p, cs, h, ho => by
    have sp : (spanOf d ns [] (toRw (nodeAt d 0 x)).s (toRw (nodeAt d 0 x)).e).1 = x := by
      show (0 + x.1, 0 + x.2) = x
      rw [Nat.zero_add, Nat.zero_add]
    have hr : removable d x = !(toRw (nodeAt d 0 x)).keep := by simp only [removable, toRw]
    cases h with
    | keep h1 h2 =>
      rw [List.filter_cons, hr, h1]
      exact picks_exact h2 (ordered_weaken (by have := ho.1; have := ho.2.1; omega) ho.2.2.2)
    | covered h1 h2 =>
      rw [sp] at h2
      exact absurd ⟨ho.1, ho.2.1, ho.2.2.1⟩ h2
    | replace h1 h2 => exact absurd (congrArg (·.data.toList) (show (toRw (nodeAt d 0 x)).rep = ByteArray.empty from rfl)) (by simpa using h2)
    | @remove _ _ _ out k h1 h2 h3 h4 h5 h6 h7 =>
      rw [sp] at h6 h7
      have ih := picks_exact h7 ho.2.2.2
      rw [List.filter_cons, hr, h1, sp]
      simp only [Bool.not_false, ↓reduceIte]
      split
      · refine ⟨fun y hy hv => ?_, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨_, List.mem_cons_self, rfl, h6⟩
          · obtain ⟨c, h8, h9⟩ := ih.1 y hy hv
            exact ⟨c, List.mem_cons_of_mem _ h8, h9⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨rfl, x, List.mem_cons_self, rfl, h6⟩
          · obtain ⟨h8, y, h9, h10⟩ := ih.2 c hc
            exact ⟨h8, y, List.mem_cons_of_mem _ h9, h10⟩
      · refine ⟨fun y hy hv => ?_, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · refine absurd (eol_blank ho.2.2.1 fun t h8 h9 => h6.2.2.1 t (by omega) h9) hv
          · exact ih.1 y hy hv
        · obtain ⟨h8, y, h9, h10⟩ := ih.2 c hc
          exact ⟨h8, y, List.mem_cons_of_mem _ h9, h10⟩

theorem exactly_the_comments {lang d new} (hl : Plain lang) (h : Cleaned lang d new) :
    ∃ ps cs, Reading (specOf lang) d ps ∧ CutsAre d ((comments ps).filter (removable d)) cs ∧ Fits d 0 cs ∧ Tidied d cs new ∧
      visible new.data.toList = visible (without d 0 cs) := by
  obtain ⟨ns, cs, ⟨ps, h1, h2⟩, h3, h4⟩ := h
  have hm : ¬ mixed lang := fun hm => hm.elim hl.1 hl.2.1
  have hc : (containers lang d).1.toList = [] := by simp [containers, hl.2.2]
  rw [ite_eq_right hm] at h2
  rw [hc, h2, List.map_map] at h3
  exact ⟨ps, cs, h1, picks_exact h3 (reads_ordered h1), picks_fit h3, h4, tidied_text h4 (picks_fit h3)⟩

theorem count_removed {d : ByteArray} : ∀ {cs p}, p ≤ d.size → Fits d p cs → (∀ c ∈ cs, c.rep = ByteArray.empty) →
    (visible (slice d p d.size)).length = (visible (without d p cs)).length + (visible (cs.flatMap fun c => slice d c.s c.e)).length
  | [], _, _, _, _ => by simp [without, visible]
  | c :: cs, p, _, hf, hr => by
    have h1 := hf.1; have h2 := hf.2.1; have h3 := hf.2.2.1
    have ih := count_removed h3 hf.2.2.2 fun x hx => hr x (List.mem_cons_of_mem _ hx)
    rw [slice_split h1 (by omega) (Nat.le_refl _), slice_split (a := c.s) (m := c.e) (by omega) h3 (Nat.le_refl _)]
    simp only [without, hr c List.mem_cons_self, visible_append, List.flatMap_cons, List.length_append]
    simp only [visible] at ih ⊢
    simp; omega

theorem doing_nothing_fails {lang d ps x} (hl : Plain lang) (hp : Reading (specOf lang) d ps) (hx : x ∈ comments ps)
    (hk : removable d x = true) (hv : visible (slice d x.1 x.2) ≠ []) : ¬ Cleaned lang d d := by
  intro h
  obtain ⟨qs, cs, h1, h2, h3, -, h4⟩ := exactly_the_comments hl h
  cases reading_unique _ _ _ _ hp h1
  obtain ⟨c, h5, h6, h7⟩ := h2.1 x (List.mem_filter.mpr ⟨hx, hk⟩) hv
  have h8 := count_removed (Nat.zero_le _) h3 fun c hc => (h2.2 c hc).1
  rw [slice_all, h4] at h8
  have h9 : visible (cs.flatMap fun c => slice d c.s c.e) = [] := List.length_eq_zero_iff.mp (by omega)
  have h10 : visible (slice d c.s c.e) = [] := by
    rw [← visible_blank, allBlank, List.all_eq_true] at h9 ⊢
    exact fun b hb => h9 b (List.mem_flatMap.mpr ⟨c, h5, hb⟩)
  have h11 : x.2 ≤ d.size := by
    have : ∀ {xs p}, Ordered d p xs → x ∈ xs → x.2 ≤ d.size := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
        intro p ho h
        rcases List.mem_cons.mp h with rfl | h
        · exact ho.2.2.1
        · exact ih ho.2.2.2 h
    exact this (reads_ordered hp) hx
  rw [slice_split h7.1 h7.2.1 h11, visible_append, ← h6, h10, eol_blank h11 h7.2.2.1] at hv
  exact hv rfl

theorem first_line_kept {L : Spec} {d ps j} (h1 : L.shebang = true) (h2 : L.php = false) (h3 : Has d 0 [35, 33]) (h4 : byte d 2 ≠ 91)
    (h5 : LineEnd d 0 j) (h : Reading L d ps) : ∃ rest, ps = ⟨.lit, 0, min (max j 1) d.size⟩ :: rest := by
  cases h with
  | done h => have := h3.1; omega
  | piece h6 h7 h8 =>
    have : FirstRule 0 (rules L d 0 {}) (lit j) := .inr ⟨fun _ h => (by have := h.1; rw [h2] at this; cases this), .inl ⟨h1, rfl, h3, h4, j, h5, rfl⟩⟩
    cases firstRule_unique rules_unique _ _ h7 this
    exact ⟨_, by rw [h8]; rfl⟩

end Cleanker.Laws
