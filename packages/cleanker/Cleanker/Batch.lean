import Cleanker.Saver

namespace Cleanker.Save

theorem fits_less {l : Limit} {a b : List Edit} (h : Fits l (a ++ b)) : Fits l a := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [weight, List.length_append, List.map_append, List.eraseDups_append, List.sum_append] at h1 h2 h3
  exact ⟨by omega, by omega, by simp only [weight]; omega⟩

theorem last_pair {α : Type} {d xs ys : List α} {z a b : α} (h : d ++ [z] = xs ++ a :: b :: ys) :
    (d = xs ++ [a] ∧ z = b) ∨ ∃ zs, d = xs ++ a :: b :: zs := by
  rcases List.eq_nil_or_concat ys with rfl | ⟨zs, y, rfl⟩
  · have := List.append_inj' (show d ++ [z] = (xs ++ [a]) ++ [b] by simpa using h) rfl
    exact .inl ⟨this.1, by simpa using this.2⟩
  · exact .inr ⟨zs, (List.append_inj' (show d ++ [z] = (xs ++ a :: b :: zs) ++ [y] by simpa using h) rfl).1⟩

theorem Cut.grow {l : Limit} {es c : List Edit} {d : List (List Edit)} {e : Edit} (h : Cut l es (d ++ [c])) (fit : Fits l (c ++ [e])) :
    Cut l (es ++ [e]) (d ++ [c ++ [e]]) where
  all := by simp [← h.all]
  small b hb := by
    rcases List.mem_append.1 hb with hb | hb
    · exact h.small b (List.mem_append_left _ hb)
    · exact .inl (List.mem_singleton.1 hb ▸ fit)
  full xs a b ys eq := by
    rcases last_pair eq with ⟨rfl, rfl⟩ | ⟨zs, rfl⟩
    · exact ⟨by simp, fun f => (h.full xs a c [] (by simp)).2 (fits_less (b := [e]) (by simpa using f))⟩
    · exact h.full xs a b (zs ++ [c]) (by simp)

theorem Cut.start {l : Limit} {es c : List Edit} {d : List (List Edit)} {e : Edit} (h : Cut l es (d ++ [c])) (no : ¬ Fits l (c ++ [e])) :
    Cut l (es ++ [e]) (d ++ [c] ++ [[e]]) where
  all := by simp [← h.all]
  small b hb := by
    rcases List.mem_append.1 hb with hb | hb
    · exact h.small b hb
    · exact .inr (by simp [List.mem_singleton.1 hb])
  full xs a b ys eq := by
    rcases last_pair eq with ⟨q, rfl⟩ | ⟨zs, q⟩
    · have := (List.append_inj' q rfl).2
      exact ⟨by simp, by simpa [← List.singleton_inj.1 this] using no⟩
    · exact h.full xs a b zs q

structure Tally (cur : List Edit) where
  files : Nat
  folders : Nat
  bytes : Nat
  seen : List String
  right : files = cur.length ∧ folders = seen.length ∧ bytes = weight cur.reverse ∧ seen.reverse = (cur.reverse.map (·.folder)).eraseDups

def Tally.push {cur : List Edit} (t : Tally cur) (e : Edit) : Tally (e :: cur) :=
  have bytes : t.bytes + (e.old.size + e.new.size) = weight (e :: cur).reverse := by simp [t.right.2.2.1, weight]
  if h : e.folder ∈ t.seen then ⟨t.files + 1, t.folders, _, t.seen, by simp [t.right.1], t.right.2.1, bytes, by
    have : e.folder ∈ (cur.reverse.map (·.folder)).eraseDups := t.right.2.2.2 ▸ List.mem_reverse.2 h
    rw [List.mem_eraseDups] at this
    rw [t.right.2.2.2, List.reverse_cons, List.map_append, List.eraseDups_append]
    have : [e.folder].removeAll (cur.reverse.map (·.folder)) = [] := by
      simp only [List.removeAll, List.filter_cons, List.elem_eq_mem, this, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, List.filter_nil]
    simp only [List.map_cons, List.map_nil, this]; exact (List.append_nil _).symm⟩
  else ⟨t.files + 1, t.folders + 1, _, e.folder :: t.seen, by simp [t.right.1], by simp [t.right.2.1], bytes, by
    have : e.folder ∉ (cur.reverse.map (·.folder)).eraseDups := t.right.2.2.2 ▸ fun g => h (List.mem_reverse.1 g)
    rw [List.mem_eraseDups] at this
    rw [List.reverse_cons, t.right.2.2.2, List.reverse_cons, List.map_append, List.eraseDups_append]
    have : [e.folder].removeAll (cur.reverse.map (·.folder)) = [e.folder] := by simpa [List.removeAll] using this
    simp only [List.map_cons, List.map_nil, this]; rfl⟩

def Tally.fits {cur : List Edit} (t : Tally cur) (l : Limit) : Decidable (Fits l cur.reverse) :=
  decidable_of_iff (t.files ≤ l.files ∧ t.folders ≤ l.folders ∧ t.bytes ≤ l.bytes) (by
    obtain ⟨h1, h2, h3, h4⟩ := t.right
    rw [Fits, ← h4, ← h3, h1, h2, List.length_reverse, List.length_reverse])

def Tally.one (e : Edit) : Tally [e] := ⟨1, 1, e.old.size + e.new.size, [e.folder], rfl, rfl, by simp [weight], rfl⟩

def cutRest (l : Limit) {all : List Edit} : (es cur : List Edit) → Tally cur → (done : List (List Edit)) →
    (∃ past, past ++ es = all ∧ Cut l past (done.reverse ++ [cur.reverse])) → { out : List (List Edit) // Cut l all out }
  | [], cur, _, done, h => ⟨(cur.reverse :: done).reverse, by obtain ⟨_, rfl, h⟩ := h; simpa using h⟩
  | e :: es, cur, t, done, h =>
    let more := t.push e
    match more.fits l with
    | .isTrue fit => cutRest l es (e :: cur) more done (by
        obtain ⟨past, rfl, h⟩ := h
        exact ⟨past ++ [e], by simp, by simpa using h.grow (by simpa using fit)⟩)
    | .isFalse no => cutRest l es [e] (.one e) (cur.reverse :: done) (by
        obtain ⟨past, rfl, h⟩ := h
        exact ⟨past ++ [e], by simp, by simpa using h.start (by simpa using no)⟩)

def cutter : Cutter
  | _, [] => ⟨[], rfl, by simp, by simp⟩
  | l, e :: es => cutRest l es [e] (.one e) [] ⟨[e], rfl, rfl, by simp, fun xs a b ys eq => by
      have := congrArg List.length eq
      simp at this; omega⟩

def reporter : Reporter := fun saves code => ⟨(saves.flatMap linesFor, if ∀ x ∈ saves, x.2 = .saved then code else 1), rfl⟩

theorem cleanker_saves_batches_safely : CleankerSavesBatchesSafely := ⟨⟨saver⟩, ⟨cutter⟩, ⟨reporter⟩⟩

def saveEach (hands : Hands) {all : List Edit} : (batches : List (List Edit)) →
    { r : List (Job × Outcome) // r.map (·.1.edit) ++ batches.flatten = all } → BaseIO { r : List (Job × Outcome) // r.map (·.1.edit) = all }
  | [], done => pure ⟨done.1, by simpa using done.2⟩
  | b :: rest, done => do
    let r ← saveBatch saver hands b
    saveEach hands rest ⟨done.1 ++ r.1, by rw [List.map_append, r.2, List.append_assoc]; exact done.2⟩

def saveAll (hands : Hands) (l : Limit) (edits : List Edit) : BaseIO { r : List (Job × Outcome) // r.map (·.1.edit) = edits } :=
  let cut := cutter l edits
  saveEach hands cut.1 ⟨[], cut.2.all⟩

def EachBatch (h : Hands) : List (List Edit) → Moment → List (Job × Outcome) → Moment → Prop
  | [], s, out, e => out = [] ∧ e = s
  | b :: rest, s, out, e => ∃ r m more, saveBatch saver h b s = .mk r m ∧ out = r.1 ++ more ∧ EachBatch h rest m more e

theorem saveEach_keeps_each_outcome (h : Hands) {all : List Edit} (batches : List (List Edit)) : ∀ done s,
    ∃ more, (saveEach h (all := all) batches done s).val.1 = done.1 ++ more ∧ EachBatch h batches s more (saveEach h (all := all) batches done s).state := by
  induction batches with
  | nil => exact fun done _ => ⟨[], (List.append_nil _).symm, rfl, rfl⟩
  | cons b rest ih =>
    intro done s
    obtain ⟨more, same, did⟩ := ih ⟨done.1 ++ (saveBatch saver h b s).val.1, by
      rw [List.map_append, (saveBatch saver h b s).val.2, List.append_assoc]; exact done.2⟩ (saveBatch saver h b s).state
    exact ⟨_, same.trans (List.append_assoc _ _ _), _, _, more, rfl, rfl, did⟩

theorem saveAll_reports_every_batch (h : Hands) (l : Limit) (edits : List Edit) (s : Moment) :
    EachBatch h (cutter l edits).1 s (saveAll h l edits s).val.1 (saveAll h l edits s).state := by
  obtain ⟨more, same, did⟩ := saveEach_keeps_each_outcome h (cutter l edits).1 ⟨[], (cutter l edits).2.all⟩ s
  have same : (saveAll h l edits s).val.1 = more := same
  rw [same]
  exact did

end Cleanker.Save
