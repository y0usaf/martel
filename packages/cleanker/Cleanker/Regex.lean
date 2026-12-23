namespace Cleanker.Regex

inductive Item where
  | rng (a z : Char)
  | cls (c : Char)

inductive Node where
  | empty
  | chr (c : Char)
  | any
  | set (neg : Bool) (items : List Item)
  | bol
  | eol
  | wb
  | cat (a z : Node)
  | alt (a z : Node)
  | rep (r : Node) (lo : Nat) (hi : Option Nat) (lz : Bool)
  | grp (n : Nat) (r : Node)
  | ci (on : Bool) (r : Node)
  | look (behind neg : Bool) (r : Node)

structure Flags where
  ci : Bool := false
  ml : Bool := false
  dot : Bool := false

structure P where
  cs : Array Char
  i : Nat := 0
  g : Nat := 0
  fl : Flags := {}

def P.peek (p : P) : Option Char := p.cs[p.i]?
def P.peekAt (p : P) (k : Nat) : Option Char := p.cs[p.i + k]?
def P.adv (p : P) (k : Nat := 1) : P := { p with i := p.i + k }

def escItem (c : Char) : Item :=
  match c with
  | 'd' | 'w' | 's' | 'D' | 'W' | 'S' => .cls c
  | 'n' => .rng '\n' '\n'
  | 't' => .rng '\t' '\t'
  | 'r' => .rng '\r' '\r'
  | 'f' => .rng (Char.ofNat 12) (Char.ofNat 12)
  | 'v' => .rng (Char.ofNat 11) (Char.ofNat 11)
  | x => .rng x x

def itemChar : Item → Option Char
  | .rng a z => if a == z then some a else none
  | .cls _ => none

def parseSet : Nat → P → List Item → P × List Item
  | 0, p, acc => (p, acc.reverse)
  | f + 1, p, acc =>
    match p.peek with
    | none => (p, acc.reverse)
    | some ']' => if acc.isEmpty then parseSet f p.adv (.rng ']' ']' :: acc) else (p.adv, acc.reverse)
    | some c =>
      let (it, p') := if c == '\\' then (escItem ((p.peekAt 1).getD '\\'), p.adv 2) else (.rng c c, p.adv)
      match p'.peek, p'.peekAt 1, itemChar it with
      | some '-', some e, some a =>
        if e == ']' then parseSet f p' (it :: acc)
        else
          let (z, p'') := if e == '\\' then (match escItem ((p'.peekAt 2).getD '\\') with | .rng x _ => x | .cls _ => a, p'.adv 3) else (e, p'.adv 2)
          parseSet f p'' (.rng a z :: acc)
      | _, _, _ => parseSet f p' (it :: acc)

def mkCat : Node → Node → Node
  | .empty, z => z
  | a, .empty => a
  | a, z => .cat a z

def readNum : Nat → P → Nat → Bool → P × Nat × Bool
  | 0, p, n, any => (p, n, any)
  | f + 1, p, n, any =>
    match p.peek with
    | some c => if c.isDigit then readNum f p.adv (n * 10 + (c.toNat - 48)) true else (p, n, any)
    | none => (p, n, any)

def quant (p : P) (a : Node) : P × Node :=
  let mkR (p0 : P) (lo : Nat) (hi : Option Nat) : P × Node :=
    if p0.peek == some '?' then (p0.adv, .rep a lo hi true) else (p0, .rep a lo hi false)
  match p.peek with
  | some '*' => mkR p.adv 0 none
  | some '+' => mkR p.adv 1 none
  | some '?' => mkR p.adv 0 (some 1)
  | some '{' =>
    let (p1, lo, ok) := readNum 8 p.adv 0 false
    if !ok then (p, a)
    else match p1.peek with
      | some '}' => mkR p1.adv lo (some lo)
      | some ',' =>
        let (p2, hi, ok2) := readNum 8 p1.adv 0 false
        if p2.peek == some '}' then mkR p2.adv lo (if ok2 then some hi else none) else (p, a)
      | _ => (p, a)
  | _ => (p, a)

mutual
def parseAlt : Nat → P → P × Node
  | 0, p => (p, .empty)
  | f + 1, p =>
    let (p1, a) := parseSeq f p .empty
    if p1.peek == some '|' then let (p2, z) := parseAlt f p1.adv; (p2, .alt a z) else (p1, a)

def parseSeq : Nat → P → Node → P × Node
  | 0, p, acc => (p, acc)
  | f + 1, p, acc =>
    match p.peek with
    | none | some '|' | some ')' => (p, acc)
    | some _ =>
      let (p1, a) := parseAtom f p
      let (p2, q) := quant p1 a
      parseSeq f p2 (mkCat acc q)

def parseAtom : Nat → P → P × Node
  | 0, p => (p, .empty)
  | f + 1, p =>
    match p.peek with
    | some '(' =>
      if p.peekAt 1 == some '?' then
        let c2 := p.peekAt 2
        if c2 == some ':' then let (p', r) := parseAlt f (p.adv 3); (p'.adv, r)
        else if c2 == some '!' then let (p', r) := parseAlt f (p.adv 3); (p'.adv, .look false true r)
        else if c2 == some '<' && p.peekAt 3 == some '!' then let (p', r) := parseAlt f (p.adv 4); (p'.adv, .look true true r)
        else
          let fl := (p.cs.toList.drop (p.i + 2)).takeWhile (fun c => c == 'i' || c == 'm' || c == 's')
          let fi := fl.contains 'i'
          if p.peekAt (2 + fl.length) == some ')' then
            let p' := { p with fl := { ci := p.fl.ci || fi, ml := p.fl.ml || fl.contains 'm', dot := p.fl.dot || fl.contains 's' } }
            (p'.adv (3 + fl.length), .empty)
          else
            let (p', r) := parseAlt f (p.adv (3 + fl.length))
            (p'.adv, if fi then .ci true r else r)
      else
        let g := p.g + 1
        let (p', r) := parseAlt f { p with i := p.i + 1, g := g }
        (p'.adv, .grp g r)
    | some '[' =>
      let neg := p.peekAt 1 == some '^'
      let (p', items) := parseSet 256 (p.adv (if neg then 2 else 1)) []
      (p', .set neg items)
    | some '.' => (p.adv, .any)
    | some '^' => (p.adv, .bol)
    | some '$' => (p.adv, .eol)
    | some '\\' =>
      match p.peekAt 1 with
      | some 'b' => (p.adv 2, .wb)
      | some c => match escItem c with | .cls k => (p.adv 2, .set false [.cls k]) | .rng x _ => (p.adv 2, .chr x)
      | none => (p.adv, .chr '\\')
    | some c => (p.adv, .chr c)
    | none => (p, .empty)
end

def isW (c : Char) : Bool := c.isAlphanum || c == '_' || c.toNat ≥ 128
def isS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12

def itemHit (ci : Bool) (c : Char) : Item → Bool
  | .rng a z => (a ≤ c && c ≤ z) || (ci && ((a ≤ c.toLower && c.toLower ≤ z) || (a ≤ c.toUpper && c.toUpper ≤ z)))
  | .cls k => match k with | 'd' => c.isDigit | 'w' => isW c | 's' => isS c | 'D' => !c.isDigit | 'W' => !isW c | _ => !isS c

abbrev Caps := List (Nat × Nat × Nat)

structure Env where
  s : Array Char
  ml : Bool
  dot : Bool

def wAt (e : Env) (i : Nat) : Bool := match e.s[i]? with | some c => isW c | none => false

def m (e : Env) : Nat → Node → Bool → Nat → Caps → (Nat → Caps → Option Caps) → Option Caps
  | 0, _, _, _, _, _ => none
  | f + 1, node, ci, i, cp, k =>
    match node with
    | .empty => k i cp
    | .chr c => match e.s[i]? with | some x => if x == c || (ci && x.toLower == c.toLower) then k (i + 1) cp else none | none => none
    | .any => match e.s[i]? with | some x => if e.dot || x != '\n' then k (i + 1) cp else none | none => none
    | .set neg items => match e.s[i]? with | some x => if items.any (itemHit ci x) != neg then k (i + 1) cp else none | none => none
    | .bol => if i == 0 || (e.ml && e.s[i - 1]? == some '\n') then k i cp else none
    | .eol => if i == e.s.size || (e.s[i]? == some '\n' && (e.ml || i + 1 == e.s.size)) then k i cp else none
    | .wb => if (i > 0 && wAt e (i - 1)) != wAt e i then k i cp else none
    | .cat a z => m e f a ci i cp (fun j cp' => m e f z ci j cp' k)
    | .alt a z => m e f a ci i cp k <|> m e f z ci i cp k
    | .rep r lo hi lz =>
      let more : Unit → Option Caps := fun _ =>
        if hi == some 0 then none
        else m e f r ci i cp (fun j cp' =>
          if j == i && lo == 0 then none else m e f (.rep r (lo - 1) (hi.map (· - 1)) lz) ci j cp' k)
      let stop : Unit → Option Caps := fun _ => if lo == 0 then k i cp else none
      if lz then stop () <|> more () else more () <|> stop ()
    | .grp n r => m e f r ci i cp (fun j cp' => k j ((n, i, j) :: cp'))
    | .ci on r => m e f r on i cp k
    | .look behind neg r =>
      let hit : Bool :=
        if behind then
          (List.range (min i 64 + 1)).any (fun d => (m e f r ci (i - d) cp (fun x c2 => if x == i then some c2 else none)).isSome)
        else (m e f r ci i cp (fun _ c2 => some c2)).isSome
      if hit != neg then k i cp else none

def flatAlt : Node → List Node
  | .alt a z => a :: flatAlt z
  | n => [n]

def firstOf : Nat → Bool → Node → Option (List Char) × Bool
  | 0, _, _ => (none, true)
  | f + 1, ci, n =>
    match n with
    | .empty | .bol | .eol | .wb | .look .. => (some [], true)
    | .chr c => (some (if ci then [c.toLower, c.toUpper] else [c]), false)
    | .set false items =>
      if items.all (fun it => (itemChar it).isSome) then
        (some ((items.filterMap itemChar).flatMap (fun c => if ci then [c.toLower, c.toUpper] else [c])), false)
      else (none, false)
    | .cat a z =>
      let (fa, na) := firstOf f ci a
      if na then
        let (fz, nz) := firstOf f ci z
        (match fa, fz with | some x, some y => some (x ++ y) | _, _ => none, nz)
      else (fa, false)
    | .alt a z =>
      let (fa, na) := firstOf f ci a
      let (fz, nz) := firstOf f ci z
      (match fa, fz with | some x, some y => some (x ++ y) | _, _ => none, na || nz)
    | .rep r lo _ _ => let (fr, nr) := firstOf f ci r; (fr, nr || lo == 0)
    | .grp _ r => firstOf f ci r
    | .ci on r => firstOf f on r
    | _ => (none, false)

structure Alt where
  node : Node
  first : Option (List Char)

structure Re where
  alts : List Alt
  fl : Flags

def compile (pat : String) (ci : Bool := false) (ml : Bool := false) (dot : Bool := false) : Re :=
  let (p1, n) := parseAlt 100000 { cs := pat.toList.toArray, fl := { ci := ci, ml := ml, dot := dot } }
  let fl := p1.fl
  let alts := (flatAlt n).map fun a =>
    let (f, nul) := firstOf 64 fl.ci a
    { node := a, first := if nul then none else f }
  { alts := alts, fl := fl }

def tryAt (re : Re) (e : Env) (i : Nat) : Option Caps :=
  let c := e.s[i]?
  re.alts.findSome? fun a =>
    let ok := match a.first, c with | some fs, some x => fs.contains x | some _, none => false | none, _ => true
    if ok then m e (4096 + 64 * e.s.size) a.node re.fl.ci i [] (fun j cp => some ((0, i, j) :: cp)) else none

def scanFrom (re : Re) (e : Env) : Nat → Nat → Option Caps
  | 0, _ => none
  | f + 1, i => if i > e.s.size then none else (tryAt re e i).orElse (fun _ => scanFrom re e f (i + 1))

def envOf (re : Re) (s : Array Char) : Env := { s := s, ml := re.fl.ml, dot := re.fl.dot }
def searchArr (re : Re) (s : Array Char) (st : Nat := 0) : Option Caps := scanFrom re (envOf re s) (s.size + 2 - st) st
def test (re : Re) (s : String) : Bool := (searchArr re s.toList.toArray).isSome

def begins (a : Alt) (x : Char) : Bool := match a.first with | some fs => fs.contains x | none => true

theorem tryAt_filter {re e i x} (h : e.s[i]? = some x) : tryAt re e i = (re.alts.filter (begins · x)).findSome? fun a =>
    m e (4096 + 64 * e.s.size) a.node re.fl.ci i [] (fun j cp => some ((0, i, j) :: cp)) := by
  have go : ∀ (as : List Alt) (f : Alt → Option Caps),
      (as.findSome? fun a => if begins a x = true then f a else none) = (as.filter (begins · x)).findSome? f := by
    intro as f
    induction as with
    | nil => rfl
    | cons a as ih => by_cases hb : begins a x = true <;> simp [List.findSome?_cons, hb, ih]
  rw [← go]
  simp only [tryAt, h]
  congr 1
  funext a
  rcases hf : a.first with _ | fs <;> simp [begins, hf]

abbrev Index (re : Re) := {t : Array (List Alt) // ∀ (x : Char) l, t[x.toNat]? = some l → l = re.alts.filter (begins · x)}

def index (re : Re) : Index re := ⟨Array.ofFn (n := 128) fun k => re.alts.filter (begins · (Char.ofNat k)), fun x l h => by
  rw [Array.getElem?_ofFn] at h
  split at h
  · simpa using h.symm
  · cases h⟩

def tryIndexed {re : Re} (t : Index re) (e : Env) (i : Nat) : {r // r = tryAt re e i} :=
  match h : e.s[i]? with
  | none => ⟨tryAt re e i, rfl⟩
  | some x => match h1 : t.1[x.toNat]? with
    | none => ⟨tryAt re e i, rfl⟩
    | some [] => ⟨none, by rw [tryAt_filter h, ← t.2 x _ h1]; rfl⟩
    | some (a :: as) => ⟨(a :: as).findSome? fun a => m e (4096 + 64 * e.s.size) a.node re.fl.ci i [] (fun j cp => some ((0, i, j) :: cp)), by
      rw [tryAt_filter h, ← t.2 x _ h1]⟩

def scanIndexed {re : Re} (t : Index re) (e : Env) (f i : Nat) : {r // r = scanFrom re e f i} :=
  match f with
  | 0 => ⟨none, rfl⟩
  | f + 1 =>
    if h : i > e.s.size then ⟨none, by simp [scanFrom, h]⟩
    else match h1 : (tryIndexed t e i).1 with
      | some cp => ⟨some cp, by simp [scanFrom, h, ← (tryIndexed t e i).2, h1]⟩
      | none =>
        let r := scanIndexed t e f (i + 1)
        ⟨r.1, by simp [scanFrom, h, ← (tryIndexed t e i).2, h1, r.2]⟩

def testIndexed {re : Re} (t : Index re) (s : String) : {b // b = test re s} :=
  let a := s.toList.toArray
  ⟨(scanIndexed t (envOf re a) (a.size + 2) 0).1.isSome, by rw [(scanIndexed t _ _ _).2]; rfl⟩

def matchAt (re : Re) (s : Array Char) (i : Nat := 0) : Option Caps := tryAt re (envOf re s) i
def grp (s : Array Char) (cp : Caps) (n : Nat) : Option String :=
  (cp.find? (·.1 == n)).map fun (_, a, z) => String.ofList ((s.toList.drop a).take (z - a))
def span0 (cp : Caps) : Nat × Nat := match cp.find? (·.1 == 0) with | some (_, a, z) => (a, z) | none => (0, 0)

def findAllArr (re : Re) (s : Array Char) : List Caps :=
  let rec go : Nat → Nat → List Caps
    | 0, _ => []
    | f + 1, st =>
      match searchArr re s st with
      | none => []
      | some cp => let (a, z) := span0 cp; cp :: go f (if z > a then z else a + 1)
  go (s.size + 2) 0

def subArr (re : Re) (s : Array Char) (f : Caps → List Char) : List Char :=
  let rec go : List Caps → Nat → List Char
    | [], pos => s.toList.drop pos
    | cp :: rest, pos => let (a, z) := span0 cp; ((s.toList.drop pos).take (a - pos)) ++ f cp ++ go rest z
  go (findAllArr re s) 0

end Cleanker.Regex
