namespace Leash.Path

def hasNul (s : String) : Bool :=
  s.toList.any (fun c => c == '\x00')

def isAbs (p : String) : Bool :=
  p.startsWith "/"

def normStep (abs : Bool) (acc : List String) (seg : String) : List String :=
  if seg == "" || seg == "." then
    acc
  else if seg == ".." then
    match acc with
    | [] => if abs then [] else [".."]
    | ".." :: rest => ".." :: ".." :: rest
    | _ :: rest => rest
  else
    seg :: acc

def normFold (abs : Bool) (segs : List String) : List String :=
  segs.foldl (normStep abs) []

def normSegments (abs : Bool) (segs : List String) : List String :=
  (normFold abs segs).reverse

def joinSegments (abs : Bool) (segs : List String) : String :=
  match segs with
  | [] => if abs then "/" else "."
  | _ =>
    let body := String.intercalate "/" segs
    if abs then "/" ++ body else body

def splitSlash (p : String) : List String :=
  p.splitOn "/"

def normalizePath (p : String) : String :=
  let abs := isAbs p
  joinSegments abs (normSegments abs (splitSlash p))

def isPrefixList {α : Type} [BEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && isPrefixList xs ys

def normSegsAbs (p : String) : List String :=
  normSegments true (splitSlash p)

def insideRoot (root path : String) : Bool :=
  if root.isEmpty || hasNul root || hasNul path then
    false
  else if !isAbs root || !isAbs path then
    false
  else
    isPrefixList (normSegsAbs root) (normSegsAbs path)

def resolvePath (cwd path : String) : String :=
  if path.isEmpty then
    normalizePath cwd
  else if isAbs path then
    normalizePath path
  else
    normalizePath (cwd ++ "/" ++ path)

def resolveInsideRoot (root cwd path : String) : Option String :=
  let full := resolvePath cwd path
  if hasNul path || hasNul cwd || !insideRoot root full then
    none
  else
    some full

def checkSandboxTarget (root target : String) : Except String String :=
  if root.isEmpty then
    .error "sandbox root is empty"
  else if hasNul root || hasNul target then
    .error "sandbox path contains NUL byte"
  else if !isAbs root then
    .error "sandbox root must be absolute"
  else if !isAbs target then
    .error "sandbox target must be absolute"
  else
    let norm := normalizePath target
    if !insideRoot root target || !insideRoot root norm then
      .error s!"sandbox violation: '{target}' resolves outside '{root}'"
    else
      .ok norm

theorem normStep_no_empty_dot (abs : Bool) (acc : List String) (seg : String)
    (hacc : ∀ s ∈ acc, s ≠ "" ∧ s ≠ ".") :
    ∀ s ∈ normStep abs acc seg, s ≠ "" ∧ s ≠ "." := by
  unfold normStep
  by_cases h1 : (seg == "" || seg == ".") = true
  · simp [h1]
    exact hacc
  · simp [h1]
    have ⟨hne, hnd⟩ : seg ≠ "" ∧ seg ≠ "." := by
      simp [Bool.or_eq_true, beq_iff_eq] at h1
      exact h1
    by_cases h2 : seg = ".."
    · simp only [h2, ite_true]
      cases acc with
      | nil =>
        cases abs <;> simp
      | cons hd tl =>
        by_cases hhd : hd = ".."
        · subst hhd
          intro s hs
          simp only [List.mem_cons] at hs
          rcases hs with rfl | rfl | hs'
          · exact ⟨by decide, by decide⟩
          · exact ⟨by decide, by decide⟩
          · exact hacc s (List.mem_cons_of_mem _ hs')
        · have : (match hd :: tl with | [] => if abs then [] else [".."] | ".." :: rest => ".." :: ".." :: rest | _ :: rest => rest) = tl := by
            split
            · contradiction
            · rename_i h; injection h with heq; exact absurd heq hhd
            · rename_i heq; injection heq with _ htl; exact htl.symm
          rw [this]
          intro s hs
          exact hacc s (List.mem_cons_of_mem _ hs)
    · simp only [h2, ite_false]
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ⟨hne, hnd⟩
      · exact hacc s hs'

theorem normFold_no_empty_dot (abs : Bool) (segs acc : List String)
    (hacc : ∀ s ∈ acc, s ≠ "" ∧ s ≠ ".") :
    ∀ s ∈ segs.foldl (normStep abs) acc, s ≠ "" ∧ s ≠ "." := by
  induction segs generalizing acc with
  | nil => exact hacc
  | cons seg _ ih =>
    exact ih (normStep abs acc seg) (normStep_no_empty_dot abs acc seg hacc)

theorem normSegments_no_dot (abs : Bool) (segs : List String) :
    ∀ s ∈ normSegments abs segs, s ≠ "." := by
  intro s hs
  have hmem : s ∈ normFold abs segs := by
    unfold normSegments at hs
    exact List.mem_reverse.mp hs
  exact (normFold_no_empty_dot abs segs [] (by simp) s hmem).2

theorem normSegments_no_empty (abs : Bool) (segs : List String) :
    ∀ s ∈ normSegments abs segs, s ≠ "" := by
  intro s hs
  have hmem : s ∈ normFold abs segs := by
    unfold normSegments at hs
    exact List.mem_reverse.mp hs
  exact (normFold_no_empty_dot abs segs [] (by simp) s hmem).1

theorem normStep_abs_no_dotdot (acc : List String) (seg : String)
    (hacc : ∀ s ∈ acc, s ≠ "..") :
    ∀ s ∈ normStep true acc seg, s ≠ ".." := by
  unfold normStep
  by_cases h1 : (seg == "" || seg == ".") = true
  · simp [h1]
    exact hacc
  · simp [h1]
    by_cases h2 : seg = ".."
    · simp only [h2, ite_true]
      cases acc with
      | nil => simp
      | cons hd tl =>
        have hhd : hd ≠ ".." := hacc hd (List.mem_cons_self ..)
        have : (match hd :: tl with | [] => [] | ".." :: rest => ".." :: ".." :: rest | _ :: rest => rest) = tl := by
          split
          · contradiction
          · rename_i h; injection h with heq; exact absurd heq hhd
          · rename_i heq; injection heq with _ htl; exact htl.symm
        rw [this]
        intro s hs
        exact hacc s (List.mem_cons_of_mem _ hs)
    · simp only [h2, ite_false]
      have hndd : seg ≠ ".." := h2
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact hndd
      · exact hacc s hs'

theorem normFold_abs_no_dotdot (segs acc : List String)
    (hacc : ∀ s ∈ acc, s ≠ "..") :
    ∀ s ∈ segs.foldl (normStep true) acc, s ≠ ".." := by
  induction segs generalizing acc with
  | nil => exact hacc
  | cons seg _ ih =>
    exact ih (normStep true acc seg) (normStep_abs_no_dotdot acc seg hacc)

theorem normSegsAbs_no_dotdot (p : String) :
    ∀ s ∈ normSegsAbs p, s ≠ ".." := by
  intro s hs
  have hmem : s ∈ normFold true (splitSlash p) := by
    unfold normSegsAbs normSegments at hs
    exact List.mem_reverse.mp hs
  exact normFold_abs_no_dotdot (splitSlash p) [] (by simp) s hmem

theorem foldl_normStep_clean_abs (segs acc : List String)
    (hsegs : ∀ s ∈ segs, s ≠ "" ∧ s ≠ "." ∧ s ≠ "..") :
    segs.foldl (normStep true) acc = segs.reverse ++ acc := by
  induction segs generalizing acc with
  | nil => simp
  | cons seg rest ih =>
    have ⟨hne, hnd, hndd⟩ := hsegs seg (List.mem_cons_self ..)
    have hstep : normStep true acc seg = seg :: acc := by
      unfold normStep
      simp [hne, hnd, hndd]
    simp only [List.foldl_cons, hstep]
    rw [ih (seg :: acc) (fun s hs => hsegs s (List.mem_cons_of_mem _ hs))]
    simp [List.reverse_cons, List.append_assoc]

theorem normSegments_abs_idempotent (segs : List String) :
    normSegments true (normSegments true segs) = normSegments true segs := by
  unfold normSegments
  have hclean : ∀ s ∈ (normFold true segs).reverse, s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." := by
    intro s hs
    have hmem : s ∈ normFold true segs := List.mem_reverse.mp hs
    have h12 := normFold_no_empty_dot true segs [] (by simp) s hmem
    have h3 := normFold_abs_no_dotdot segs [] (by simp) s hmem
    exact ⟨h12.1, h12.2, h3⟩
  change ((normFold true segs).reverse.foldl (normStep true) []).reverse = (normFold true segs).reverse
  rw [foldl_normStep_clean_abs (normFold true segs).reverse [] hclean]
  simp

theorem isPrefixList_refl {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    isPrefixList xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isPrefixList, ih]

theorem isPrefixList_cons_ne {α : Type} [BEq α] (a b : α) (xs ys : List α)
    (h : (a == b) = false) :
    isPrefixList (a :: xs) (b :: ys) = false := by
  simp [isPrefixList, h]

theorem isPrefixList_append_divergence {α : Type} [BEq α] [LawfulBEq α]
    (pfx : List α) (a b : α) (ta tb : List α) (hne : (a == b) = false) :
    isPrefixList (pfx ++ a :: ta) (pfx ++ b :: tb) = false := by
  induction pfx with
  | nil => exact isPrefixList_cons_ne a b ta tb hne
  | cons x xs ih => simp [isPrefixList, ih]

theorem insideRoot_rejects_empty_root (path : String) :
    insideRoot "" path = false := by
  simp [insideRoot]

theorem insideRoot_rejects_nul_root (root path : String) (h : hasNul root = true) :
    insideRoot root path = false := by
  simp [insideRoot, h]

theorem insideRoot_rejects_nul_path (root path : String) (h : hasNul path = true) :
    insideRoot root path = false := by
  simp [insideRoot, h]

theorem insideRoot_rejects_nul (root path : String)
    (h : hasNul root = true ∨ hasNul path = true) :
    insideRoot root path = false := by
  rcases h with hr | hp
  · exact insideRoot_rejects_nul_root root path hr
  · exact insideRoot_rejects_nul_path root path hp

theorem insideRoot_rejects_rel_root (root path : String) (h : isAbs root = false) :
    insideRoot root path = false := by
  simp [insideRoot, h]

theorem insideRoot_rejects_rel_path (root path : String) (h : isAbs path = false) :
    insideRoot root path = false := by
  simp [insideRoot, h]

theorem insideRoot_rejects_escape (root path : String)
    (h : isPrefixList (normSegsAbs root) (normSegsAbs path) = false) :
    insideRoot root path = false := by
  unfold insideRoot
  split <;> try rfl
  split <;> try rfl
  exact h

theorem insideRoot_rejects_sibling (pfx : List String) (a b : String) (ta tb : List String)
    (root path : String)
    (hr : normSegsAbs root = pfx ++ a :: ta)
    (hp : normSegsAbs path = pfx ++ b :: tb)
    (hne : (a == b) = false) :
    insideRoot root path = false := by
  apply insideRoot_rejects_escape
  rw [hr, hp]
  exact isPrefixList_append_divergence pfx a b ta tb hne

theorem insideRoot_self (root : String)
    (hne : root.isEmpty = false) (hnul : hasNul root = false) (habs : isAbs root = true) :
    insideRoot root root = true := by
  simp [insideRoot, hne, hnul, habs, isPrefixList_refl]

theorem resolveInsideRoot_rejects_empty_root (cwd path : String) :
    resolveInsideRoot "" cwd path = none := by
  simp [resolveInsideRoot, insideRoot_rejects_empty_root]

theorem resolveInsideRoot_rejects_nul_root (root cwd path : String) (h : hasNul root = true) :
    resolveInsideRoot root cwd path = none := by
  simp [resolveInsideRoot, insideRoot_rejects_nul_root _ _ h]

theorem resolveInsideRoot_rejects_nul_cwd (root cwd path : String) (h : hasNul cwd = true) :
    resolveInsideRoot root cwd path = none := by
  simp [resolveInsideRoot, h]

theorem resolveInsideRoot_rejects_nul_path (root cwd path : String) (h : hasNul path = true) :
    resolveInsideRoot root cwd path = none := by
  simp [resolveInsideRoot, h]

theorem resolvePath_safe (root cwd path res : String)
    (h : resolveInsideRoot root cwd path = some res) :
    res = resolvePath cwd path ∧ insideRoot root res = true ∧ hasNul path = false := by
  unfold resolveInsideRoot at h
  by_cases hbad : (hasNul path || hasNul cwd || !insideRoot root (resolvePath cwd path)) = true
  · simp [hbad] at h
  · simp [hbad] at h
    have ⟨⟨hn1, _⟩, hin⟩ : (hasNul path = false ∧ hasNul cwd = false) ∧ insideRoot root (resolvePath cwd path) = true := by
      simpa [Bool.or_eq_true, Bool.not_eq_true'] using hbad
    subst h
    exact ⟨rfl, hin, hn1⟩

theorem checkSandboxTarget_rejects_empty_root (target : String) :
    ∃ e, checkSandboxTarget "" target = .error e := by
  exact ⟨"sandbox root is empty", by simp [checkSandboxTarget]⟩

theorem checkSandboxTarget_rejects_nul_root (root target : String) (h : hasNul root = true) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;> simp [h1, h]

theorem checkSandboxTarget_rejects_nul_target (root target : String) (h : hasNul target = true) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;> simp [h1, h]

theorem checkSandboxTarget_rejects_rel_root (root target : String) (h : isAbs root = false) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;> by_cases h2 : (hasNul root || hasNul target) = true <;> simp [h1, h2, h]

theorem checkSandboxTarget_rejects_rel_target (root target : String) (h : isAbs target = false) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;>
    by_cases h2 : (hasNul root || hasNul target) = true <;>
    by_cases h3 : isAbs root = false <;>
    simp [h1, h2, h3, h]

theorem checkSandboxTarget_rejects_outside (root target : String)
    (h : insideRoot root target = false) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;>
    by_cases h2 : (hasNul root || hasNul target) = true <;>
    by_cases h3 : isAbs root = false <;>
    by_cases h4 : isAbs target = false <;>
    simp [h1, h2, h3, h4, h]

theorem checkSandboxTarget_rejects_norm_outside (root target : String)
    (h : insideRoot root (normalizePath target) = false) :
    ∃ e, checkSandboxTarget root target = .error e := by
  unfold checkSandboxTarget
  by_cases h1 : root.isEmpty = true <;>
    by_cases h2 : (hasNul root || hasNul target) = true <;>
    by_cases h3 : isAbs root = false <;>
    by_cases h4 : isAbs target = false <;>
    simp [h1, h2, h3, h4, h]

theorem checkSandboxTarget_rejects_sibling (pfx : List String) (a b : String) (ta tb : List String)
    (root target : String)
    (hr : normSegsAbs root = pfx ++ a :: ta)
    (hp : normSegsAbs target = pfx ++ b :: tb)
    (hne : (a == b) = false) :
    ∃ e, checkSandboxTarget root target = .error e :=
  checkSandboxTarget_rejects_outside root target (insideRoot_rejects_sibling pfx a b ta tb root target hr hp hne)

theorem checkSandboxTarget_ok_inside (root target res : String)
    (h : checkSandboxTarget root target = .ok res) :
    res = normalizePath target ∧
    insideRoot root target = true ∧
    insideRoot root res = true ∧
    root.isEmpty = false ∧
    hasNul root = false ∧
    hasNul target = false ∧
    isAbs root = true ∧
    isAbs target = true := by
  unfold checkSandboxTarget at h
  by_cases h1 : root.isEmpty = true
  · simp [h1] at h
  · by_cases h2 : (hasNul root || hasNul target) = true
    · simp [h1, h2] at h
    · by_cases h3 : isAbs root = false
      · simp [h1, h2, h3] at h
      · by_cases h4 : isAbs target = false
        · simp [h1, h2, h3, h4] at h
        · by_cases h5 : (!insideRoot root target || !insideRoot root (normalizePath target)) = true
          · simp [h1, h2, h3, h4, h5] at h
          · simp [h1, h2, h3, h4, h5] at h
            rcases h with ⟨_, rfl⟩
            have ⟨hi1, hi2⟩ : insideRoot root target = true ∧ insideRoot root (normalizePath target) = true := by
              simpa [Bool.or_eq_true, Bool.not_eq_true'] using h5
            have ⟨hnr, hnt⟩ : hasNul root = false ∧ hasNul target = false := by
              simpa [Bool.or_eq_true] using h2
            have hne' : root.isEmpty = false := by simpa using h1
            have hra' : isAbs root = true := by simpa using h3
            have hta' : isAbs target = true := by simpa using h4
            exact ⟨rfl, hi1, hi2, hne', hnr, hnt, hra', hta'⟩

theorem checkSandboxTarget_ok_idempotent (root target res : String)
    (h : checkSandboxTarget root target = .ok res)
    (hnorm : normalizePath res = res)
    (habs : isAbs res = true)
    (hnul : hasNul res = false) :
    checkSandboxTarget root res = .ok res := by
  have ⟨_, _, hi2, hne, hnr, _, hra, _⟩ := checkSandboxTarget_ok_inside root target res h
  simp [checkSandboxTarget, hne, hnr, hnul, hra, habs, hnorm, hi2]

theorem normSegs_sibling_prefix :
    isPrefixList (normSegments true ["", "tmp", "box"]) (normSegments true ["", "tmp", "box2", "secret"]) = false := by
  decide

theorem normSegs_dotdot_escape :
    isPrefixList (normSegments true ["", "tmp", "box"]) (normSegments true ["", "tmp", "box", "..", "secret"]) = false := by
  decide

theorem normSegs_nested_dotdot_escape :
    isPrefixList (normSegments true ["", "tmp", "box"]) (normSegments true ["", "tmp", "box", "a", "..", "..", "box2", "x"]) = false := by
  decide

theorem normSegs_accepts_child :
    isPrefixList (normSegments true ["", "tmp", "box"]) (normSegments true ["", "tmp", "box", "sub", "file"]) = true := by
  decide

theorem normSegs_accepts_self :
    isPrefixList (normSegments true ["", "tmp", "box"]) (normSegments true ["", "tmp", "box"]) = true := by
  decide

theorem normSegs_accepts_child_idempotent :
    normSegments true (normSegments true ["", "tmp", "box", "a", "..", "b"]) = ["tmp", "box", "b"] ∧
    normSegments true ["tmp", "box", "b"] = ["tmp", "box", "b"] := by
  decide

end Leash.Path
