namespace Leash.Patch

def dropPrefixChars : List Char → List Char → Option (List Char)
  | [], hay => some hay
  | _ :: _, [] => none
  | p :: ps, h :: hs =>
    if p == h then dropPrefixChars ps hs else none

theorem dropPrefixChars_spec (needle hay rest : List Char)
    (h : dropPrefixChars needle hay = some rest) :
    hay = needle ++ rest := by
  induction needle generalizing hay with
  | nil =>
    simp [dropPrefixChars] at h
    exact h
  | cons p ps ih =>
    cases hay with
    | nil => simp [dropPrefixChars] at h
    | cons c cs =>
      simp [dropPrefixChars] at h
      obtain ⟨heq, hrest⟩ := h
      subst heq
      simp [ih cs hrest]

theorem dropPrefixChars_self (needle rest : List Char) :
    dropPrefixChars needle (needle ++ rest) = some rest := by
  induction needle with
  | nil => rfl
  | cons p ps ih =>
    simp [dropPrefixChars, ih]

def findFirst (needle : List Char) : List Char → Option (List Char × List Char)
  | [] =>
    match dropPrefixChars needle [] with
    | some after => some ([], after)
    | none => none
  | c :: rest =>
    match dropPrefixChars needle (c :: rest) with
    | some after => some ([], after)
    | none => (findFirst needle rest).map (fun (b, a) => (c :: b, a))

theorem findFirst_spec (needle hay b a : List Char)
    (h : findFirst needle hay = some (b, a)) :
    hay = b ++ needle ++ a := by
  induction hay generalizing b a with
  | nil =>
    unfold findFirst at h
    cases hd : dropPrefixChars needle [] with
    | none => simp [hd] at h
    | some after =>
      simp [hd] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using dropPrefixChars_spec needle [] after hd
  | cons c rest ih =>
    unfold findFirst at h
    cases hd : dropPrefixChars needle (c :: rest) with
    | some after =>
      simp [hd] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa using dropPrefixChars_spec needle (c :: rest) after hd
    | none =>
      simp [hd] at h
      cases hf : findFirst needle rest with
      | none => simp [hf] at h
      | some p =>
        rcases p with ⟨b', a'⟩
        rw [hf] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨w, ⟨rfl, rfl⟩, rfl⟩ := h
        have hrec := ih b' a' hf
        simpa [List.cons_append] using congrArg (c :: ·) hrec

theorem findFirst_some_of_eq (needle b a : List Char) :
    ∃ b' a', findFirst needle (b ++ needle ++ a) = some (b', a') ∧ b'.length ≤ b.length := by
  induction b with
  | nil =>
    simp only [List.nil_append]
    cases hna : needle ++ a with
    | nil =>
      have ⟨hn, ha⟩ := List.append_eq_nil_iff.mp hna
      subst hn; subst ha
      exact ⟨[], [], by simp [findFirst, dropPrefixChars], Nat.le_refl 0⟩
    | cons c rest =>
      refine ⟨[], a, ?_, Nat.le_refl 0⟩
      have hdp : dropPrefixChars needle (c :: rest) = some a := by
        rw [← hna]; exact dropPrefixChars_self needle a
      simp [findFirst, hdp]
  | cons c rest ih =>
    simp only [List.cons_append]
    unfold findFirst
    cases hd : dropPrefixChars needle (c :: (rest ++ needle ++ a)) with
    | some after =>
      exact ⟨[], after, rfl, Nat.zero_le _⟩
    | none =>
      obtain ⟨b', a', hfind, hle⟩ := ih
      refine ⟨c :: b', a', ?_, Nat.succ_le_succ hle⟩
      simp only [List.append_assoc] at hfind ⊢
      simp [hfind]

def applyPatchChars (content old new : List Char) : Except String (List Char) :=
  if old.isEmpty then
    .error "pattern must not be empty"
  else
    match findFirst old content with
    | none => .error "pattern not found"
    | some (before, after) =>
      match findFirst old (content.drop (before.length + 1)) with
      | some _ => .error "pattern matches multiple locations"
      | none => .ok (before ++ new ++ after)

theorem applyPatchChars_empty_err (content new : List Char) :
    applyPatchChars content [] new = .error "pattern must not be empty" := by
  simp [applyPatchChars]

theorem applyPatchChars_missing_err (content old new : List Char)
    (hne : old.isEmpty = false)
    (hmiss : findFirst old content = none) :
    applyPatchChars content old new = .error "pattern not found" := by
  simp [applyPatchChars, hne, hmiss]

theorem applyPatchChars_ambiguous_err (content old new b a b2 a2 : List Char)
    (hne : old.isEmpty = false)
    (hf : findFirst old content = some (b, a))
    (hf2 : findFirst old (content.drop (b.length + 1)) = some (b2, a2)) :
    applyPatchChars content old new = .error "pattern matches multiple locations" := by
  simp [applyPatchChars, hne, hf, hf2]

theorem drop_append_of_lt (xs ys : List Char) (k : Nat) (h : k ≤ xs.length) :
    (xs ++ ys).drop k = xs.drop k ++ ys := by
  induction xs generalizing k with
  | nil =>
    have : k = 0 := Nat.eq_zero_of_le_zero h
    subst this; simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp [List.drop_succ_cons, ih k' (Nat.le_of_succ_le_succ h)]

theorem append_eq_of_len_eq {α : Type} {a1 a2 b1 b2 : List α}
    (heq : a1 ++ b1 = a2 ++ b2) (hlen : a1.length = a2.length) :
    a1 = a2 ∧ b1 = b2 := by
  exact List.append_inj heq hlen

theorem applyPatchChars_replaces_exact (a old b new res : List Char)
    (h : applyPatchChars (a ++ old ++ b) old new = .ok res) :
    res = a ++ new ++ b := by
  unfold applyPatchChars at h
  by_cases hempty : old.isEmpty = true
  · simp [hempty] at h
  · rw [ite_eq_right hempty] at h
    cases hf : findFirst old (a ++ old ++ b) with
    | none => simp only [hf] at h; cases h
    | some p =>
      rcases p with ⟨b0, a0⟩
      simp only [hf] at h
      cases hdup : findFirst old ((a ++ old ++ b).drop (b0.length + 1)) with
      | some _ => simp only [hdup] at h; cases h
      | none =>
        simp only [hdup] at h
        injection h with h
        have hspec : a ++ old ++ b = b0 ++ old ++ a0 := findFirst_spec old (a ++ old ++ b) b0 a0 hf
        obtain ⟨b', a', hfind_a, hle_a⟩ := findFirst_some_of_eq old a b
        have hb0_le : b0.length ≤ b'.length := by
          rw [hf] at hfind_a
          injection hfind_a with hp
          have : b0 = b' := congrArg Prod.fst hp
          rw [this]; exact Nat.le_refl _
        have hle : b0.length ≤ a.length := Nat.le_trans hb0_le hle_a
        have hlen_eq : b0.length = a.length := by
          exact Nat.le_antisymm hle (by
            cases Nat.lt_or_ge a.length b0.length with
            | inl hlt => omega
            | inr hge =>
              cases Nat.lt_or_eq_of_le hle with
              | inr heq => omega
              | inl hlt2 =>
                have hdrop_le : b0.length + 1 ≤ a.length := hlt2
                have hdrop_eq : (a ++ old ++ b).drop (b0.length + 1) = a.drop (b0.length + 1) ++ old ++ b := by
                  rw [List.append_assoc, drop_append_of_lt a (old ++ b) (b0.length + 1) hdrop_le, List.append_assoc]
                rw [hdrop_eq] at hdup
                obtain ⟨_, _, hsome, _⟩ := findFirst_some_of_eq old (a.drop (b0.length + 1)) b
                rw [hsome] at hdup
                cases hdup)
        have ⟨hb_eq, hrest_eq⟩ := List.append_inj (by simpa [List.append_assoc] using hspec.symm : b0 ++ (old ++ a0) = a ++ (old ++ b)) hlen_eq
        have ⟨_, ha_eq⟩ := List.append_inj hrest_eq rfl
        rw [← h, hb_eq, ha_eq]

def applyPatch (content old new : String) : Except String String :=
  (applyPatchChars content.toList old.toList new.toList).map String.ofList

def applyPatchOrKeep (content old new : String) : String × Except String String :=
  match applyPatch content old new with
  | .ok res => (res, .ok res)
  | .error e => (content, .error e)

theorem applyPatch_empty_err (content new : String) :
    applyPatch content "" new = .error "pattern must not be empty" := by
  simp [applyPatch, applyPatchChars, Except.map]

theorem applyPatch_unchanged_on_err (content old new e : String)
    (h : applyPatch content old new = .error e) :
    (applyPatchOrKeep content old new).1 = content := by
  simp [applyPatchOrKeep, h]

theorem applyPatch_replaces_exact (a old b new res : String)
    (h : applyPatch (a ++ old ++ b) old new = .ok res) :
    res = a ++ new ++ b := by
  unfold applyPatch at h
  have hlist : (a ++ old ++ b).toList = a.toList ++ old.toList ++ b.toList := by
    simp [String.toList_append]
  rw [hlist] at h
  cases hc : applyPatchChars (a.toList ++ old.toList ++ b.toList) old.toList new.toList with
  | error e => rw [hc] at h; cases h
  | ok cs =>
    rw [hc] at h
    simp [Except.map] at h
    have hres := applyPatchChars_replaces_exact a.toList old.toList b.toList new.toList cs hc
    rw [← h, hres]
    simp [← String.toList_append, String.ofList_toList]

end Leash.Patch
