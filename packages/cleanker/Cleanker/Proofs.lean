import Cleanker.Policy

namespace Cleanker.Proofs

open Cleanker.Core Cleanker.Policy

theorem stripComments_eq (sp : Spec) (s : Bytes) :
    stripComments sp s = if hasCom (classify sp s) = true then stripComments sp (strip1 s (classify sp s)) else s := by
  rw [stripComments]

theorem stripComments_noCom (sp : Spec) (s : Bytes) : hasCom (classify sp (stripComments sp s)) = false := by
  induction s using stripComments.induct sp with
  | case1 s h ih => rw [stripComments_eq]; simp only [h, ↓reduceIte]; exact ih
  | case2 s h => rw [stripComments_eq]; simp only [h]; simpa using h

theorem stripComments_id (sp : Spec) (s : Bytes) (h : hasCom (classify sp s) = false) : stripComments sp s = s := by
  rw [stripComments_eq]; simp [h]

theorem stripComments_idem (sp : Spec) (s : Bytes) :
    stripComments sp (stripComments sp s) = stripComments sp s :=
  stripComments_id sp _ (stripComments_noCom sp s)

theorem stripComments_all_code_or_lit (sp : Spec) (s : Bytes) :
    ∀ c ∈ classify sp (stripComments sp s), c = .code ∨ c = .lit := by
  intro c hc
  have h := stripComments_noCom sp s
  simp only [hasCom, List.any_eq_false] at h
  have := h c hc
  cases c <;> simp_all [isCom]

theorem tokenAt_shebang (sp : Spec) (hphp : sp.php = false) (hsb : sp.shebang = true) (c : Ctx) (hc : c.start = true)
    (x : UInt8) (l : Bytes) (hx : x ≠ 91) :
    tokenAt sp c (35 :: 33 :: x :: l) = mk .lit (untilNl (35 :: 33 :: x :: l)) := by
  simp [tokenAt, opt, hphp, hsb, hc, at?, hx, lineRest, HOrElse.hOrElse, OrElse.orElse, Option.orElse]

theorem run_lit_take (sp : Spec) (hot : Bytes) :
    ∀ (s : Bytes) (c : Ctx) (n m : Nat), m ≤ n → (run sp hot c n .lit s).take m = (s.take m).map (fun _ => Cls.lit)
  | [], _, _, _, _ => by simp [run]
  | _ :: _, _, _, 0, _ => by simp
  | b :: t, c, n + 1, m + 1, h => by
    simp only [run, bodyCls, List.take_succ_cons, List.map_cons]
    rw [run_lit_take sp hot t _ n m (by omega)]

theorem untilNl_append : ∀ (p r : Bytes), 10 ∉ p → untilNl (p ++ r) = p.length + untilNl r
  | [], _, _ => by simp
  | b :: t, r, h => by
    have hb : b ≠ 10 := fun e => h (e ▸ List.mem_cons_self)
    have ht : 10 ∉ t := fun e => h (List.mem_cons_of_mem _ e)
    simp only [List.cons_append, untilNl, beq_iff_eq, hb, ↓reduceIte, untilNl_append t r ht, List.length_cons]
    omega

theorem strip1_lit_prefix : ∀ (p s : Bytes) (cs : List Cls), strip1 (p ++ s) (p.map (fun _ => Cls.lit) ++ cs) = p ++ strip1 s cs
  | [], _, _ => by simp
  | _ :: t, s, cs => by
    simp only [List.cons_append, List.map_cons, strip1]
    rw [strip1_lit_prefix t s cs]

theorem classify_shebang (sp : Spec) (hphp : sp.php = false) (hsb : sp.shebang = true) (x : UInt8) (l r : Bytes)
    (hx : x ≠ 91) (hnl : 10 ∉ x :: l) :
    (classify sp (35 :: 33 :: x :: l ++ r)).take (l.length + 3) = (35 :: 33 :: x :: l).map (fun _ => Cls.lit) := by
  have hfast : fast sp (hotOf sp) {} 35 = false := by simp [fast]
  have ht := tokenAt_shebang sp hphp hsb {} rfl x (l ++ r) hx
  have hn : 10 ∉ (35 :: 33 :: x :: l : Bytes) := by
    intro e
    simp only [List.mem_cons] at e hnl
    rcases e with e | e | e <;> first | exact absurd e (by decide) | exact hnl e
  have hu := untilNl_append (35 :: 33 :: x :: l) r hn
  simp only [List.cons_append] at hu
  simp only [classify, List.cons_append, run, hfast, Bool.false_eq_true, ↓reduceIte, ht, mk, headCls,
    List.take_succ_cons, List.map_cons]
  rw [run_lit_take sp _ _ _ _ (l.length + 2) (by simp only [List.length_cons] at hu; omega)]
  simp

theorem strip1_shebang (sp : Spec) (hphp : sp.php = false) (hsb : sp.shebang = true) (x : UInt8) (l r : Bytes)
    (hx : x ≠ 91) (hnl : 10 ∉ x :: l) :
    ∃ r', strip1 (35 :: 33 :: x :: l ++ r) (classify sp (35 :: 33 :: x :: l ++ r)) = 35 :: 33 :: x :: l ++ r' := by
  have h := classify_shebang sp hphp hsb x l r hx hnl
  have hs : classify sp (35 :: 33 :: x :: l ++ r)
      = (35 :: 33 :: x :: l).map (fun _ => Cls.lit) ++ (classify sp (35 :: 33 :: x :: l ++ r)).drop (l.length + 3) := by
    rw [← h, List.take_append_drop]
  refine ⟨strip1 r ((classify sp (35 :: 33 :: x :: l ++ r)).drop (l.length + 3)), ?_⟩
  rw [hs]
  have := strip1_lit_prefix (35 :: 33 :: x :: l) r ((classify sp (35 :: 33 :: x :: l ++ r)).drop (l.length + 3))
  simpa using this

theorem shebang_preserved (sp : Spec) (hphp : sp.php = false) (hsb : sp.shebang = true) (x : UInt8) (l : Bytes)
    (hx : x ≠ 91) (hnl : 10 ∉ x :: l) (s : Bytes) (hs : ∃ r, s = 35 :: 33 :: x :: l ++ r) :
    ∃ r', stripComments sp s = 35 :: 33 :: x :: l ++ r' := by
  induction s using stripComments.induct sp with
  | case1 s hc ih =>
    rw [stripComments_eq]
    simp only [hc, ↓reduceIte]
    obtain ⟨r, rfl⟩ := hs
    exact ih (by simpa using strip1_shebang sp hphp hsb x l r hx hnl)
  | case2 s hc =>
    rw [stripComments_eq]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    simpa using hs

theorem pre_self : ∀ (p r : Bytes), pre p (p ++ r) = true
  | [], _ => by simp [pre]
  | _ :: t, r => by simp [pre, pre_self t r]

theorem pre_head_ne (x y : UInt8) (p t : Bytes) (h : x ≠ y) : pre (y :: p) (x :: t) = false := by
  simp [pre, Ne.symm h]

theorem blockBody_skip (bs : BlockSpec) : ∀ (k d : Nat) (ys : Bytes), k ≤ ys.length →
    blockBody bs k d ys = k + blockBody bs 0 d (ys.drop k)
  | 0, _, _, _ => by simp
  | k + 1, d, y :: t, h => by
    simp only [blockBody, List.drop_succ_cons]
    rw [blockBody_skip bs k d t (by simp at h; omega)]
    omega

theorem blockBody_clean (bs : BlockSpec) (o c : UInt8) (op cl : Bytes) (hop : bs.op = o :: op) (hcl : bs.cl = c :: cl) :
    ∀ (inner ys : Bytes) (d : Nat), (∀ x ∈ inner, x ≠ o ∧ x ≠ c) →
      blockBody bs 0 d (inner ++ ys) = inner.length + blockBody bs 0 d ys
  | [], _, _, _ => by simp
  | x :: t, ys, d, h => by
    have hx := h x List.mem_cons_self
    have ht : ∀ y ∈ t, y ≠ o ∧ y ≠ c := fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.cons_append, blockBody, hop, hcl, pre_head_ne x o _ _ hx.1, pre_head_ne x c _ _ hx.2,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, blockBody_clean bs o c op cl hop hcl t ys d ht, List.length_cons]
    omega

theorem blockBody_open (bs : BlockSpec) (hn : bs.nested = true) (o : UInt8) (op : Bytes) (hop : bs.op = o :: op)
    (d : Nat) (r : Bytes) : blockBody bs 0 d (bs.op ++ r) = bs.op.length + blockBody bs 0 (d + 1) r := by
  have hp := pre_self (o :: op) r
  simp only [List.cons_append] at hp
  rw [hop]
  simp only [List.cons_append, blockBody]
  rw [hop, hp, hn]
  simp only [Bool.and_self, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
  rw [blockBody_skip bs op.length (d + 1) (op ++ r) (by simp)]
  simp only [List.drop_left]
  omega

theorem blockBody_close (bs : BlockSpec) (o c : UInt8) (op cl : Bytes) (hop : bs.op = o :: op) (hcl : bs.cl = c :: cl)
    (hoc : o ≠ c) (d : Nat) (r : Bytes) :
    blockBody bs 0 d (bs.cl ++ r) = if d ≤ 1 then bs.cl.length else bs.cl.length + blockBody bs 0 (d - 1) r := by
  have hp := pre_self (c :: cl) r
  simp only [List.cons_append] at hp
  rw [hcl]
  simp only [List.cons_append, blockBody]
  rw [hop, hcl, hp, pre_head_ne c o _ _ (Ne.symm hoc)]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel]
  split
  · rfl
  · rw [blockBody_skip bs cl.length (d - 1) (cl ++ r) (by simp)]
    simp only [List.drop_left]
    omega

theorem nested_pair_balanced (bs : BlockSpec) (hn : bs.nested = true) (o c : UInt8) (op cl : Bytes)
    (hop : bs.op = o :: op) (hcl : bs.cl = c :: cl) (hoc : o ≠ c) (inner rest : Bytes)
    (hin : ∀ x ∈ inner, x ≠ o ∧ x ≠ c) (d : Nat) (hd : 1 ≤ d) :
    blockBody bs 0 d (bs.op ++ inner ++ bs.cl ++ rest)
      = bs.op.length + inner.length + bs.cl.length + blockBody bs 0 d rest := by
  rw [List.append_assoc, List.append_assoc, blockBody_open bs hn o op hop,
    blockBody_clean bs o c op cl hop hcl inner _ _ hin, blockBody_close bs o c op cl hop hcl hoc]
  have : ¬ (d + 1 ≤ 1) := by omega
  simp only [this, ↓reduceIte, Nat.add_sub_cancel]
  omega

theorem nested_close_at_depth_one (bs : BlockSpec) (o c : UInt8) (op cl : Bytes)
    (hop : bs.op = o :: op) (hcl : bs.cl = c :: cl) (hoc : o ≠ c) (inner rest : Bytes)
    (hin : ∀ x ∈ inner, x ≠ o ∧ x ≠ c) :
    blockBody bs 0 1 (inner ++ bs.cl ++ rest) = inner.length + bs.cl.length := by
  rw [List.append_assoc, blockBody_clean bs o c op cl hop hcl inner _ _ hin, blockBody_close bs o c op cl hop hcl hoc]
  simp

def litBytes : Bytes → List Cls → Bytes
  | b :: t, .lit :: cs => b :: litBytes t cs
  | _ :: t, _ :: cs => litBytes t cs
  | _, _ => []

theorem litBytes_sublist_strip1 : ∀ (s : Bytes) (cs : List Cls), (litBytes s cs).Sublist (strip1 s cs)
  | [], _ => by simp [litBytes]
  | _ :: _, [] => by simp [litBytes, strip1]
  | _ :: t, .lit :: cs => by simpa [litBytes, strip1] using litBytes_sublist_strip1 t cs
  | _ :: t, .code :: cs => by simpa [litBytes, strip1] using (litBytes_sublist_strip1 t cs).cons _
  | _ :: t, .cb :: cs => by simpa [litBytes, strip1] using litBytes_sublist_strip1 t cs
  | _ :: t, .cs :: cs => by
    cases cs with
    | nil => simp [litBytes, strip1]
    | cons c rest =>
      cases c <;> simp only [litBytes, strip1] <;>
        first
        | exact litBytes_sublist_strip1 _ _
        | exact (litBytes_sublist_strip1 _ _).cons _

theorem string_token_lit (sp : Spec) (hot : Bytes) (c : Ctx) (k : Kind) (b : UInt8) (t : Bytes)
    (hf : fast sp hot c b = false) (hk : (tokenAt sp c (b :: t)).kind = .lit) :
    (run sp hot c 0 k (b :: t)).take (tokenAt sp c (b :: t)).len
      = ((b :: t).take (tokenAt sp c (b :: t)).len).map (fun _ => Cls.lit) := by
  have hr : ∀ (s : Bytes) (c : Ctx) (n m : Nat), m ≤ n →
      (run sp hot c n .lit s).take m = (s.take m).map (fun _ => Cls.lit) := by
    intro s
    induction s with
    | nil => intros; simp [run]
    | cons x xs ih =>
      intro c n m h
      cases m with
      | zero => simp
      | succ m =>
        cases n with
        | zero => omega
        | succ n => simp only [run, bodyCls, List.take_succ_cons, List.map_cons, ih _ n m (by omega)]
  simp only [run, hf, Bool.false_eq_true, ↓reduceIte, hk, headCls]
  cases h : (tokenAt sp c (b :: t)).len with
  | zero => simp
  | succ n => simp only [List.take_succ_cons, List.map_cons, Nat.add_sub_cancel, hr _ _ n n (Nat.le_refl n)]

theorem baseChars_path (dir base : List Char) (h : '/' ∉ base) : baseChars (dir ++ '/' :: base) = base := by
  have hp : ∀ a ∈ base.reverse, (fun c => c != '/') a = true := by
    intro x hx
    simp only [bne_iff_ne, ne_eq]
    exact fun e => h (e ▸ List.mem_reverse.mp hx)
  simp only [baseChars, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.takeWhile_append_of_pos hp]
  simp

theorem readme_allowed (dir : List Char) : isAllowedMarkdown (dir ++ "/README.md".toList) = true := by
  have := baseChars_path dir "README.md".toList (by decide)
  simp only [isAllowedMarkdown]
  rw [show dir ++ "/README.md".toList = dir ++ '/' :: "README.md".toList by rfl, this]
  decide

theorem agents_allowed (dir : List Char) : isAllowedMarkdown (dir ++ "/AGENTS.md".toList) = true := by
  have := baseChars_path dir "AGENTS.md".toList (by decide)
  simp only [isAllowedMarkdown]
  rw [show dir ++ "/AGENTS.md".toList = dir ++ '/' :: "AGENTS.md".toList by rfl, this]
  decide

theorem stray_md_rejected (dir base : List Char) (h : '/' ∉ base) (h1 : startsWithL "README".toList base = false)
    (h2 : base ≠ "AGENTS.md".toList) : isAllowedMarkdown (dir ++ '/' :: base) = false := by
  simp only [isAllowedMarkdown, baseChars_path dir base h, h1, Bool.false_and, Bool.false_or]
  exact beq_eq_false_iff_ne.mpr h2

theorem notes_rejected : isAllowedMarkdown "NOTES.md".toList = false := by decide
theorem docs_foo_rejected : isAllowedMarkdown "docs/foo.md".toList = false := by decide
theorem readme_bare : isAllowedMarkdown "README.md".toList = true := by decide
theorem agents_bare : isAllowedMarkdown "AGENTS.md".toList = true := by decide
theorem readme_policy (dir : String) : mdPolicy (dir ++ "/README.md") = "keep" := by
  simp only [mdPolicy, String.toList_append, readme_allowed, ↓reduceIte]

theorem stripComments_once (sp : Spec) (s : Bytes) (h1 : hasCom (classify sp s) = true)
    (h2 : hasCom (classify sp (strip1 s (classify sp s))) = false) :
    stripComments sp s = strip1 s (classify sp s) := by
  rw [stripComments_eq]; simp only [h1, ↓reduceIte]; exact stripComments_id sp _ h2

theorem python_hash_in_string :
    stripComments pythonSpec (b "x = \"# no\" # yes") = b "x = \"# no\"  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem js_url_in_string :
    stripComments jsSpec (b "u = \"https://x.io\" // c") = b "u = \"https://x.io\"  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem c_block_in_string :
    stripComments cSpec (b "s = \"/* no */\"; /* yes */ t") = b "s = \"/* no */\";   t" := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem rust_slashes_in_string :
    stripComments rustSpec (b "let s = \"// no\"; // yes") = b "let s = \"// no\";  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lean_markers_in_string :
    stripComments leanSpec (b "def s := \"-- /- no\" -- yes") = b "def s := \"-- /- no\"  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lean_char_literal :
    stripComments leanSpec (b "def c := '-' -- x") = b "def c := '-'  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lean_nested_block :
    stripComments leanSpec (b "/- outer /- inner -/ still comment -/ code") = b "  code" := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lean_shebang :
    stripComments leanSpec (b "#!/usr/bin/env lean\n-- c\ndef x := 1") = b "#!/usr/bin/env lean\n \ndef x := 1" := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lisp_semicolon_in_string :
    stripComments lispSpec (b "(s \"; no\") ; yes") = b "(s \"; no\")  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem bash_shebang_and_hash_in_string :
    stripComments bashSpec (b "#!/bin/bash\necho \"# no\" # yes") = b "#!/bin/bash\necho \"# no\"  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem nix_hash_in_string :
    stripComments nixSpec (b "{ a = \"# no\"; } # yes") = b "{ a = \"# no\"; }  " := by
  rw [stripComments_once _ _ (by decide +kernel) (by decide +kernel)]; decide +kernel

theorem lean_nested_classify : classify leanSpec (b "/- a /- b -/ c -/ d") =
    [.cs] ++ List.replicate 16 .cb ++ [.code, .code] := by decide +kernel

theorem lean_block_nested_pair (inner rest : Bytes) (hin : ∀ x ∈ inner, x ≠ 47 ∧ x ≠ 45) (d : Nat) (hd : 1 ≤ d) :
    blockBody (blk "/-" "-/" true) 0 d ((blk "/-" "-/" true).op ++ inner ++ (blk "/-" "-/" true).cl ++ rest)
      = 2 + inner.length + 2 + blockBody (blk "/-" "-/" true) 0 d rest :=
  nested_pair_balanced _ (by decide) 47 45 [45] [47] (by decide) (by decide) (by decide) inner rest hin d hd

theorem lean_block_closes_at_depth_one (inner rest : Bytes) (hin : ∀ x ∈ inner, x ≠ 47 ∧ x ≠ 45) :
    blockBody (blk "/-" "-/" true) 0 1 (inner ++ (blk "/-" "-/" true).cl ++ rest) = inner.length + 2 :=
  nested_close_at_depth_one _ 47 45 [45] [47] (by decide) (by decide) (by decide) inner rest hin

theorem lean_shebang_preserved (x : UInt8) (l r : Bytes) (hx : x ≠ 91) (hnl : 10 ∉ x :: l) :
    ∃ r', stripComments leanSpec (35 :: 33 :: x :: l ++ r) = 35 :: 33 :: x :: l ++ r' :=
  shebang_preserved leanSpec (by decide) (by decide) x l hx hnl _ ⟨r, rfl⟩


theorem ba_drop_cons (d : ByteArray) (i : Nat) (h : i < d.size) :
    d.data.toList.drop i = d[i] :: d.data.toList.drop (i + 1) := by
  have hlen : i < d.data.toList.length := h
  rw [List.drop_eq_getElem_cons hlen]; rfl

theorem ba_drop_nil (d : ByteArray) (i : Nat) (h : ¬ i < d.size) :
    d.data.toList.drop i = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt h)

theorem baAt_eq (d : ByteArray) (i : Nat) : baAt d i = at? d.data.toList i := by
  unfold baAt at?
  by_cases h : i < d.size <;> simp [h, ba_drop_cons, ba_drop_nil]

theorem baPre_eq : ∀ (p : Bytes) (d : ByteArray) (i : Nat), baPre p d i = pre p (d.data.toList.drop i)
  | [], _, _ => by simp [baPre, pre]
  | c :: cs, d, i => by
    unfold baPre
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceDIte, pre]
      by_cases he : d[i] == c
      · have hce : (c == d[i]) = true := by simp only [beq_iff_eq] at he ⊢; exact he.symm
        simp [he, hce, baPre_eq cs d (i + 1)]
      · have hne : d[i] ≠ c := by simpa using he
        have hce : (c == d[i]) = false := beq_false_of_ne (fun hc => hne hc.symm)
        simp [he, hce]
    · simp [h, ba_drop_nil d i h, pre]

theorem baTakeEqA_eq (x : UInt8) (d : ByteArray) :
    ∀ (f a i : Nat), d.size - i ≤ f → baTakeEqA x d f a i = a + ((d.data.toList.drop i).takeWhile (· == x)).length
  | 0, a, i, hf => by simp [baTakeEqA, ba_drop_nil d i (by omega)]
  | f + 1, a, i, hf => by
    unfold baTakeEqA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceDIte, List.takeWhile_cons]
      by_cases he : d[i] == x
      · simp only [he, ↓reduceIte, List.length_cons]; rw [baTakeEqA_eq x d f (a + 1) (i + 1) (by omega)]; omega
      · simp [he]
    · simp [h, ba_drop_nil d i h]

theorem baTakeEq_eq (x : UInt8) (d : ByteArray) (i : Nat) :
    baTakeEq x d i = ((d.data.toList.drop i).takeWhile (· == x)).length := by
  simp [baTakeEq, baTakeEqA_eq x d (d.size - i) 0 i (Nat.le_refl _)]

theorem baUntilNlA_eq (d : ByteArray) :
    ∀ (f a i : Nat), d.size - i ≤ f → baUntilNlA d f a i = a + untilNl (d.data.toList.drop i)
  | 0, a, i, hf => by simp [baUntilNlA, ba_drop_nil d i (by omega), untilNl]
  | f + 1, a, i, hf => by
    unfold baUntilNlA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceDIte, untilNl]
      by_cases he : d[i] == 10
      · simp [he]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]; rw [baUntilNlA_eq d f (a + 1) (i + 1) (by omega)]; omega
    · simp [h, ba_drop_nil d i h, untilNl]

theorem baUntilNl_eq (d : ByteArray) (i : Nat) : baUntilNl d i = untilNl (d.data.toList.drop i) := by
  simp [baUntilNl, baUntilNlA_eq d (d.size - i) 0 i (Nat.le_refl _)]

theorem baFindSubA_eq (p : Bytes) (d : ByteArray) :
    ∀ (f a i : Nat), d.size - i < f → baFindSubA p d f a i = (findSub p (d.data.toList.drop i)).map (· + a)
  | 0, _, _, hf => by omega
  | f + 1, a, i, hf => by
    unfold baFindSubA
    by_cases h : i < d.size
    · have hge : ¬ i ≥ d.size := by omega
      rw [ba_drop_cons d i h]; simp only [hge, ↓reduceIte, findSub]
      rw [baPre_eq p d i, ba_drop_cons d i h]
      by_cases hp : pre p (d[i] :: d.data.toList.drop (i + 1))
      · simp [hp]
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        rw [baFindSubA_eq p d f (a + 1) (i + 1) (by omega), Option.map_map]
        congr 1; funext x; simp only [Function.comp]; omega
    · have hge : i ≥ d.size := Nat.le_of_not_lt h
      rw [ba_drop_nil d i h]; simp only [hge, ↓reduceIte, findSub]; split <;> simp

theorem baFindSub_eq (p : Bytes) (d : ByteArray) (i : Nat) :
    baFindSub p d i = findSub p (d.data.toList.drop i) := by
  simp [baFindSub, baFindSubA_eq p d (d.size - i + 1) 0 i (by omega)]

theorem baStrBodyA_eq (sp : StrSpec) (d : ByteArray) :
    ∀ (f a k i : Nat), d.size - i ≤ f → baStrBodyA sp d f a k i = a + strBody sp k (d.data.toList.drop i)
  | 0, a, k, i, hf => by rw [ba_drop_nil d i (by omega)]; simp [baStrBodyA, strBody]
  | f + 1, a, k + 1, i, hf => by
    unfold baStrBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceIte, strBody]; rw [baStrBodyA_eq sp d f (a + 1) k (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, strBody]
  | f + 1, a, 0, i, hf => by
    unfold baStrBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceDIte, strBody]
      rw [baPre_eq sp.esc d i, ba_drop_cons d i h, baPre_eq sp.cl d i, ba_drop_cons d i h]
      have hdrop : (d[i] :: d.data.toList.drop (i + 1)).drop sp.cl.length = d.data.toList.drop (i + sp.cl.length) := by
        rw [← ba_drop_cons d i h, List.drop_drop, Nat.add_comm]
      rw [baPre_eq sp.cl d (i + sp.cl.length), ← hdrop]
      by_cases h1 : (!sp.multi && (d[i] == 10 || d[i] == 13)) = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (!sp.esc.isEmpty && pre sp.esc (d[i] :: d.data.toList.drop (i + 1))) = true
        · simp only [h2, ↓reduceIte]; rw [baStrBodyA_eq sp d f (a + 1) sp.esc.length (i + 1) (by omega)]; omega
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : pre sp.cl (d[i] :: d.data.toList.drop (i + 1)) = true
          · simp only [h3, ↓reduceIte]
            by_cases h4 : (sp.dbl && pre sp.cl ((d[i] :: d.data.toList.drop (i + 1)).drop sp.cl.length)) = true
            · simp only [h4, ↓reduceIte]; rw [baStrBodyA_eq sp d f (a + 1) (2 * sp.cl.length - 1) (i + 1) (by omega)]; omega
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              rcases sp.cl with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> simp [baTakeEq_eq, ba_drop_cons d i h]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]; rw [baStrBodyA_eq sp d f (a + 1) 0 (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, strBody]

theorem baStrBody_eq (sp : StrSpec) (d : ByteArray) (i : Nat) :
    baStrBody sp d i = strBody sp 0 (d.data.toList.drop i) := by
  simp [baStrBody, baStrBodyA_eq sp d (d.size - i) 0 0 i (Nat.le_refl _)]

theorem baBlockBodyA_eq (bs : BlockSpec) (d : ByteArray) :
    ∀ (f a k dep i : Nat), d.size - i ≤ f → baBlockBodyA bs d f a k dep i = a + blockBody bs k dep (d.data.toList.drop i)
  | 0, a, k, dep, i, hf => by rw [ba_drop_nil d i (by omega)]; simp [baBlockBodyA, blockBody]
  | f + 1, a, k + 1, dep, i, hf => by
    unfold baBlockBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceIte, blockBody]; rw [baBlockBodyA_eq bs d f (a + 1) k dep (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, blockBody]
  | f + 1, a, 0, dep, i, hf => by
    unfold baBlockBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceIte, blockBody]
      rw [baPre_eq bs.op d i, ba_drop_cons d i h, baPre_eq bs.cl d i, ba_drop_cons d i h]
      by_cases h1 : (bs.nested && pre bs.op (d[i] :: d.data.toList.drop (i + 1))) = true
      · simp only [h1, ↓reduceIte]; rw [baBlockBodyA_eq bs d f (a + 1) (bs.op.length - 1) (dep + 1) (i + 1) (by omega)]; omega
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : pre bs.cl (d[i] :: d.data.toList.drop (i + 1)) = true
        · simp only [h2, ↓reduceIte]
          by_cases hd : dep ≤ 1
          · simp [hd]
          · simp only [hd, ↓reduceIte]; rw [baBlockBodyA_eq bs d f (a + 1) (bs.cl.length - 1) (dep - 1) (i + 1) (by omega)]; omega
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [baBlockBodyA_eq bs d f (a + 1) 0 dep (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, blockBody]

theorem baBlockBody_eq (bs : BlockSpec) (d : ByteArray) (i : Nat) :
    baBlockBody bs d i = blockBody bs 0 1 (d.data.toList.drop i) := by
  simp [baBlockBody, baBlockBodyA_eq bs d (d.size - i) 0 0 1 i (Nat.le_refl _)]

theorem baContBodyA_eq (d : ByteArray) :
    ∀ (f a k i : Nat), d.size - i ≤ f → baContBodyA d f a k i = a + contBody k (d.data.toList.drop i)
  | 0, a, k, i, hf => by rw [ba_drop_nil d i (by omega)]; simp [baContBodyA, contBody]
  | f + 1, a, k + 1, i, hf => by
    unfold baContBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceIte, contBody]; rw [baContBodyA_eq d f (a + 1) k (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, contBody]
  | f + 1, a, 0, i, hf => by
    unfold baContBodyA
    by_cases h : i < d.size
    · rw [ba_drop_cons d i h]; simp only [h, ↓reduceDIte, contBody]
      by_cases h1 : d[i] == 10
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : d[i] == 92
        · simp only [h2, ↓reduceIte]; rw [baAt_eq d (i + 1), baAt_eq d (i + 2)]
          have hdrop2 : d.data.toList.drop (i + 2) = (d.data.toList.drop (i + 1)).drop 1 := by rw [List.drop_drop]
          cases hrest : d.data.toList.drop (i + 1) with
          | nil =>
            have h0 : ((0 : UInt8) == 13 && (0 : UInt8) == 10) = false := by decide
            simp only [at?, hrest, hdrop2, List.drop_nil, List.head?_nil, Option.getD_none, h0, Bool.false_eq_true, ↓reduceIte]
            rw [baContBodyA_eq d f (a + 1) 1 (i + 1) (by omega), hrest]; omega
          | cons b1 rest1 =>
            cases rest1 with
            | nil =>
              have h10 : ((0 : UInt8) == 10) = false := by decide
              simp only [at?, hrest, hdrop2, List.drop_succ_cons, List.drop_zero, List.head?_cons, List.head?_nil, Option.getD_some, Option.getD_none, h10, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [baContBodyA_eq d f (a + 1) 1 (i + 1) (by omega), hrest]; omega
            | cons b2 rest2 =>
              simp only [at?, hrest, hdrop2, List.drop_succ_cons, List.drop_zero, List.head?_cons, Option.getD_some]
              by_cases hb : b1 == 13 && b2 == 10
              · have ⟨hb1, hb2⟩ : b1 = 13 ∧ b2 = 10 := by simpa only [Bool.and_eq_true, beq_iff_eq] using hb
                subst hb1; subst hb2; simp only [hb, ↓reduceIte]
                rw [baContBodyA_eq d f (a + 1) 2 (i + 1) (by omega), hrest]; omega
              · have hne : ¬ (b1 = 13 ∧ b2 = 10) := fun ⟨h13, h10⟩ => by subst h13; subst h10; exact hb (by decide)
                simp only [hb, Bool.false_eq_true, ↓reduceIte]
                rw [baContBodyA_eq d f (a + 1) 1 (i + 1) (by omega), hrest]
                split
                · rename_i hm; cases hm; exact False.elim (hne ⟨rfl, rfl⟩)
                · omega
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]; rw [baContBodyA_eq d f (a + 1) 0 (i + 1) (by omega)]; omega
    · rw [ba_drop_nil d i h]; simp [h, contBody]

theorem baContBody_eq (d : ByteArray) (i : Nat) : baContBody d i = contBody 0 (d.data.toList.drop i) := by
  simp [baContBody, baContBodyA_eq d (d.size - i) 0 0 i (Nat.le_refl _)]

theorem baFastSkip_sound (sp : Spec) (hot d : ByteArray)
    (hhot : ∀ b : UInt8, hot.get! b.toNat = 0 → (hotOf sp).contains b = false) (hphp : sp.php = false) :
    ∀ (f i : Nat) (c : Ctx), c.start = false → c.recipe = false → c.ip = [] →
      i ≤ baFastSkip hot d f i ∧
      (run sp (hotOf sp) c 0 .code (d.data.toList.drop i)).take (baFastSkip hot d f i - i)
        = List.replicate (baFastSkip hot d f i - i) .code
  | 0, i, _, _, _, _ => by simp [baFastSkip]
  | f + 1, i, c, hst, hrec, hip => by
    unfold baFastSkip
    by_cases h : i < d.size
    · simp only [h, ↓reduceDIte]
      by_cases h0 : hot.get! d[i].toNat == 0
      · simp only [h0, ↓reduceIte]
        have hnh : (hotOf sp).contains d[i] = false := hhot d[i] (beq_iff_eq.mp h0)
        have hfast : fast sp (hotOf sp) c d[i] = true := by
          simp [fast, hst, hrec, hphp, hip]
          intro hm; rw [List.contains_iff_mem.mpr hm] at hnh; cases hnh
        have ih := baFastSkip_sound sp hot d hhot hphp f (i + 1) (c.adv d[i] .code)
          (by simp [Ctx.adv]) (by simp [Ctx.adv, hrec]) (by simp [Ctx.adv, hip])
        refine ⟨by omega, ?_⟩
        rw [ba_drop_cons d i h]; simp only [run, hfast, ↓reduceIte]
        have hsub : baFastSkip hot d f (i + 1) - i = (baFastSkip hot d f (i + 1) - (i + 1)) + 1 := by omega
        rw [hsub, List.take_succ_cons, List.replicate_succ]
        exact congrArg (Cls.code :: ·) ih.2
      · simp [h0]
    · simp [h]

end Cleanker.Proofs
