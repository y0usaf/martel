namespace Cleanker.Glob

def setItems : List Char → List (Char × Char) → Bool → Option (List (Char × Char) × List Char)
  | [], _, _ => none
  | ']' :: rest, acc, first => if first then setItems rest ((']', ']') :: acc) false else some (acc, rest)
  | c :: '-' :: ']' :: rest, acc, _ => some (('-', '-') :: (c, c) :: acc, rest)
  | c :: '-' :: d :: rest, acc, _ => setItems rest ((c, d) :: acc) false
  | c :: rest, acc, _ => setItems rest ((c, c) :: acc) false

def gm : Nat → List Char → List Char → Bool
  | 0, _, _ => false
  | _ + 1, [], s => s.isEmpty
  | f + 1, '*' :: ps, s => (List.range (s.length + 1)).any (fun k => gm f ps (s.drop k))
  | _ + 1, _ :: _, [] => false
  | f + 1, '?' :: ps, _ :: s => gm f ps s
  | f + 1, '[' :: ps, c :: s =>
    let (neg, body) := match ps with
      | '!' :: r => (true, r)
      | r => (false, r)
    match setItems body [] true with
    | some (items, rest) => (items.any (fun (a, z) => a ≤ c && c ≤ z) != neg) && gm f rest s
    | none => c == '[' && gm f ps s
  | f + 1, p :: ps, c :: s => p == c && gm f ps s

def fnmatch (s pat : String) : Bool := gm (pat.length + 1) pat.toList s.toList

end Cleanker.Glob
