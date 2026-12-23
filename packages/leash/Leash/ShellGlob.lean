namespace Leash.ShellGlob

def isGlobMeta (c : Char) : Bool :=
  c == '*' || c == '?' || c == '[' || c == '\\'

def classMatches (cls : String) (c : Char) : Bool :=
  match cls with
  | "alpha" => c.isAlpha
  | "digit" => c.isDigit
  | "alnum" => c.isAlphanum
  | "upper" => c.isUpper
  | "lower" => c.isLower
  | "space" => c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
  | "blank" => c == ' ' || c == '\t'
  | "punct" => c.toNat > 32 && c.toNat < 127 && !c.isAlphanum
  | "xdigit" => c.isDigit || (c.toLower.toNat ≥ 'a'.toNat && c.toLower.toNat ≤ 'f'.toNat)
  | "print" => c.toNat ≥ 32 && c.toNat != 127
  | "graph" => c.toNat > 32 && c.toNat != 127
  | "cntrl" => c.toNat < 32 || c.toNat == 127
  | _ => false

def takeClassName : List Char → Option (List Char × List Char)
  | [] => none
  | ':' :: ']' :: rest => some ([], rest)
  | c :: rest =>
    match takeClassName rest with
    | none => none
    | some (n, tl) => some (c :: n, tl)

def bracketItemsF (c : Char) : Nat → List Char → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | f + 1, '[' :: ':' :: rest =>
    match takeClassName rest with
    | some (n, tl) => classMatches (String.ofList n) c || bracketItemsF c f tl
    | none => c == '[' || bracketItemsF c f (':' :: rest)
  | f + 1, a :: '-' :: b :: rest =>
    if b == ']' then a == c || c == '-' || bracketItemsF c f (b :: rest)
    else (a.toNat ≤ c.toNat && c.toNat ≤ b.toNat) || bracketItemsF c f rest
  | f + 1, '\\' :: a :: rest => a == c || bracketItemsF c f rest
  | f + 1, a :: rest => a == c || bracketItemsF c f rest

def bracketItems (c : Char) (body : List Char) : Bool :=
  bracketItemsF c (body.length + 1) body

def splitBracketAux : Nat → List Char → List Char → Option (List Char × List Char)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | _ + 1, acc, ']' :: rest => some (acc.reverse, rest)
  | f + 1, acc, '[' :: ':' :: rest =>
    match takeClassName rest with
    | some (n, tl) => splitBracketAux f (']' :: ':' :: (n.reverse ++ ':' :: '[' :: acc)) tl
    | none => splitBracketAux f ('[' :: acc) (':' :: rest)
  | f + 1, acc, '\\' :: a :: rest => splitBracketAux f (a :: '\\' :: acc) rest
  | f + 1, acc, c :: rest => splitBracketAux f (c :: acc) rest

def splitBracket (ps : List Char) : Option (Bool × List Char × List Char) :=
  let (neg, ps1) :=
    match ps with
    | '!' :: r => (true, r)
    | '^' :: r => (true, r)
    | r => (false, r)
  match ps1 with
  | ']' :: r =>
    match splitBracketAux (r.length + 1) [']'] r with
    | some (body, rest) => some (neg, body, rest)
    | none => none
  | r =>
    match splitBracketAux (r.length + 1) [] r with
    | some (body, rest) => some (neg, body, rest)
    | none => none

def extSplitF : Nat → Nat → List Char → List Char → List (List Char) → Option (List (List Char) × List Char)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], _ => none
  | _ + 1, 0, cur, ')' :: rest, acc => some ((cur.reverse :: acc).reverse, rest)
  | f + 1, 0, cur, '|' :: rest, acc => extSplitF f 0 [] rest (cur.reverse :: acc)
  | f + 1, d, cur, '(' :: rest, acc => extSplitF f (d + 1) ('(' :: cur) rest acc
  | f + 1, d + 1, cur, ')' :: rest, acc => extSplitF f d (')' :: cur) rest acc
  | f + 1, d, cur, '\\' :: c :: rest, acc => extSplitF f d (c :: '\\' :: cur) rest acc
  | f + 1, d, cur, c :: rest, acc => extSplitF f d (c :: cur) rest acc

def isExtOp (c : Char) : Bool :=
  c == '@' || c == '!' || c == '+' || c == '*' || c == '?'

def hasExtOp : List Char → Bool
  | [] => false
  | '\\' :: _ :: rest => hasExtOp rest
  | c :: '(' :: rest => isExtOp c || hasExtOp ('(' :: rest)
  | _ :: rest => hasExtOp rest

def globFuel (ext : Bool) : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _ + 1, [], ts => ts.isEmpty
  | f + 1, p :: ps, ts =>
    let extRes : Option Bool :=
      if ext && isExtOp p && ps.head? == some '(' then
        match extSplitF (ps.length + 1) 0 [] (ps.drop 1) [] with
        | none => none
        | some (alts, rest) =>
          let ks := List.range (ts.length + 1)
          let alt := fun (sub : List Char) => alts.any (fun a => globFuel ext f a sub)
          some (
            if p == '@' then ks.any (fun k => alt (ts.take k) && globFuel ext f rest (ts.drop k))
            else if p == '?' then globFuel ext f rest ts || ks.any (fun k => alt (ts.take k) && globFuel ext f rest (ts.drop k))
            else if p == '*' then globFuel ext f rest ts || ks.any (fun k => k > 0 && alt (ts.take k) && globFuel ext f (p :: ps) (ts.drop k))
            else if p == '+' then ks.any (fun k => k > 0 && alt (ts.take k) && globFuel ext f ('*' :: ps) (ts.drop k))
            else ks.any (fun k => !alt (ts.take k) && globFuel ext f rest (ts.drop k)))
      else none
    match extRes with
    | some r => r
    | none =>
    if p == '*' then
      globFuel ext f ps ts ||
        (match ts with
         | [] => false
         | _ :: ts' => globFuel ext f (p :: ps) ts')
    else
      match ts with
      | [] => false
      | t :: ts' =>
        if p == '?' then globFuel ext f ps ts'
        else if p == '[' then
          match splitBracket ps with
          | some (neg, body, rest) => (bracketItems t body != neg) && globFuel ext f rest ts'
          | none => t == '[' && globFuel ext f ps ts'
        else if p == '\\' then
          match ps with
          | [] => t == '\\' && globFuel ext f [] ts'
          | q :: qs => q == t && globFuel ext f qs ts'
        else p == t && globFuel ext f ps ts'

def globMatchChars (p t : List Char) (ext : Bool := false) : Bool :=
  globFuel ext (p.length + t.length + 1) p t

def globMatch (p t : String) (ext : Bool := false) : Bool :=
  globMatchChars p.toList t.toList ext

def hasUnescapedMeta : List Char → Bool
  | [] => false
  | '\\' :: _ :: rest => hasUnescapedMeta rest
  | c :: rest => c == '*' || c == '?' || c == '[' || hasUnescapedMeta rest

def hasGlobMeta : List Char → Bool
  | [] => false
  | '\\' :: _ :: rest => hasGlobMeta rest
  | '[' :: rest => (splitBracket rest).isSome || hasGlobMeta rest
  | c :: rest => c == '*' || c == '?' || hasGlobMeta rest

def unescapePat : List Char → List Char
  | [] => []
  | '\\' :: c :: rest => c :: unescapePat rest
  | c :: rest => c :: unescapePat rest

def escapeLit (s : String) : String :=
  String.ofList (s.toList.flatMap (fun c => if isGlobMeta c then ['\\', c] else [c]))

def splitSlash (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) (acc : List (List Char)) : List Char → List (List Char)
    | [] => (cur.reverse :: acc).reverse
    | '/' :: rest => go [] (cur.reverse :: acc) rest
    | '\\' :: c :: rest => go (c :: '\\' :: cur) acc rest
    | c :: rest => go (c :: cur) acc rest
  go [] [] cs

def trimSuffixChars (longest : Bool) (pat v : List Char) (ext : Bool := false) : List Char :=
  let n := v.length
  let ks := List.range (n + 1)
  let order := if longest then ks.reverse else ks
  match order.find? (fun k => globMatchChars pat (v.drop (n - k)) ext) with
  | some k => v.take (n - k)
  | none => v

def trimPrefixChars (longest : Bool) (pat v : List Char) (ext : Bool := false) : List Char :=
  let n := v.length
  let ks := List.range (n + 1)
  let order := if longest then ks.reverse else ks
  match order.find? (fun k => globMatchChars pat (v.take k) ext) with
  | some k => v.drop k
  | none => v

def replaceChars (all : Bool) (pat : List Char) (rep : List Char → List Char) (v : List Char) (ext : Bool := false) (anyCase : Bool := false) : List Char :=
  let folded := fun (cs : List Char) => if anyCase then cs.map Char.toLower else cs
  let pat := folded pat
  let lit := if hasUnescapedMeta pat || (ext && hasExtOp pat) then none else some (unescapePat pat)
  let atGap := lit.isNone && globMatchChars pat [] ext
  let rec go (fuel : Nat) (cs : List Char) (acc : List Char) (done : Bool) : List Char :=
    match fuel with
    | 0 => acc.reverse ++ cs
    | f + 1 =>
      match cs with
      | [] => acc.reverse
      | c :: rest =>
        if done then acc.reverse ++ cs
        else
          let hit := match lit with
            | some l => if l.isPrefixOf (if anyCase then folded (cs.take l.length) else cs) then some l.length else none
            | none => ((List.range cs.length).reverse.map (· + 1)).find? (fun k => globMatchChars pat (folded (cs.take k)) ext)
          match hit with
          | some k => go f (cs.drop k) ((rep (cs.take k)).reverseAux acc) (!all)
          | none => if atGap then go f rest (c :: (rep []).reverseAux acc) (!all) else go f rest (c :: acc) false
  if pat.isEmpty then v else go (v.length + 1) v [] false

theorem globFuel_star_all (t : List Char) (f : Nat) (hf : t.length + 2 ≤ f) :
    globFuel false f ['*'] t = true := by
  induction t generalizing f with
  | nil =>
    cases f with
    | zero => omega
    | succ f' =>
      cases f' with
      | zero => omega
      | succ f'' => simp [globFuel]
  | cons c cs ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have h' : cs.length + 2 ≤ f' := by simp at hf; omega
      simp [globFuel, ih f' h']

theorem globMatch_star_all (t : String) : globMatch "*" t = true := by
  unfold globMatch globMatchChars
  have h : "*".toList = ['*'] := by decide
  rw [h]
  exact globFuel_star_all t.toList _ (by simp; omega)

theorem globFuel_lit_exact (s : List Char) (f : Nat) (hf : s.length + 1 ≤ f)
    (h : ∀ c ∈ s, isGlobMeta c = false) : globFuel false f s s = true := by
  induction s generalizing f with
  | nil =>
    cases f with
    | zero => omega
    | succ f' => simp [globFuel]
  | cons c cs ih =>
    cases f with
    | zero => omega
    | succ f' =>
      have hc := h c (by simp)
      have hcs : ∀ d ∈ cs, isGlobMeta d = false := fun d hd => h d (by simp [hd])
      have h' : cs.length + 1 ≤ f' := by simp at hf; omega
      simp only [isGlobMeta, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      simp [globFuel, h1, h2, h3, h4, ih f' h' hcs]

theorem globMatch_lit_exact (s : String) (h : ∀ c ∈ s.toList, isGlobMeta c = false) :
    globMatch s s = true := by
  unfold globMatch globMatchChars
  exact globFuel_lit_exact s.toList _ (by omega) h

def replaceModeChars (mode : Nat) (all : Bool) (pat : List Char) (rep : List Char → List Char) (v : List Char) (ext : Bool := false) (anyCase : Bool := false) : List Char :=
  let folded := fun (cs : List Char) => if anyCase then cs.map Char.toLower else cs
  if mode == 1 then
    if pat.isEmpty then rep [] ++ v
    else
      let n := v.length
      match ((List.range n).reverse.map (· + 1)).find? (fun k => globMatchChars (folded pat) (folded (v.take k)) ext) with
      | some k => rep (v.take k) ++ v.drop k
      | none =>
        if (n != 0 || pat.head? == some '*') && globMatchChars (folded pat) [] ext then rep [] ++ v else v
  else if mode == 2 then
    if pat.isEmpty then v ++ rep []
    else
      let n := v.length
      match (List.range n).find? (fun k => globMatchChars (folded pat) (folded (v.drop k)) ext) with
      | some k => v.take k ++ rep (v.drop k)
      | none =>
        if globMatchChars (folded pat) [] ext then v ++ rep [] else v
  else if v.isEmpty && pat.head? == some '*' && globMatchChars (folded pat) [] ext then rep []
  else
    replaceChars all pat rep v ext anyCase

def caseModStr (op : String) (v : String) (pat : String := "")
    (shift : Bool → Char → Char := fun up c => if up then c.toUpper else c.toLower) : String :=
  let cs := v.toList
  let p := if pat.isEmpty then "?" else pat
  let matchC := fun (c : Char) => globMatch p (String.singleton c)
  match op with
  | "^" =>
    match cs with
    | [] => ""
    | c :: rest => String.ofList ((if matchC c then shift true c else c) :: rest)
  | "^^" =>
    String.ofList (cs.map (fun c => if matchC c then shift true c else c))
  | "," =>
    match cs with
    | [] => ""
    | c :: rest => String.ofList ((if matchC c then shift false c else c) :: rest)
  | ",," =>
    String.ofList (cs.map (fun c => if matchC c then shift false c else c))
  | _ => v

theorem caseModStr_lower_all : caseModStr ",," "HeLLo" = "hello" := by decide

theorem caseModStr_upper_all : caseModStr "^^" "HeLLo" = "HELLO" := by decide

theorem caseModStr_upper_first : caseModStr "^" "hello" = "Hello" := by decide

theorem caseModStr_lower_first : caseModStr "," "HELLO" = "hELLO" := by decide

theorem replaceModeChars_prefix_empty (rep : List Char → List Char) (v : List Char) :
    replaceModeChars 1 false [] rep v = rep [] ++ v := by
  simp [replaceModeChars]

theorem replaceModeChars_suffix_empty (rep : List Char → List Char) (v : List Char) :
    replaceModeChars 2 false [] rep v = v ++ rep [] := by
  simp [replaceModeChars]

theorem replaceChars_lit_first :
    String.ofList (replaceChars false "foo".toList (fun _ => "bar".toList) "foo_foo".toList) = "bar_foo" := by
  decide

theorem replaceChars_lit_all :
    String.ofList (replaceChars true "foo".toList (fun _ => "bar".toList) "foo_foo".toList) = "bar_bar" := by
  decide

theorem globMatch_empty_empty : globMatch "" "" = true := by
  decide

end Leash.ShellGlob
