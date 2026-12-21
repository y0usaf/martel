import Cleanker.Repo
import Cleanker.TestPats
import Cleanker.Arr

namespace Cleanker.Tests

open Cleanker.Policy Cleanker.Sys Cleanker.Repo Cleanker.TestPats

def rx (p : String) (ci : Bool := false) (ml : Bool := false) : Regex.Re := Regex.compile p ci ml
def hit (r : Regex.Re) (s : String) : Bool := Regex.test r s
def reEscape (s : String) : String :=
  String.ofList (s.toList.flatMap (fun c => if c.isAlphanum || c == '_' then [c] else ['\\', c]))

def e2eRe : Regex.Re := rx e2eNamePat true
def testStemRe : Regex.Re := rx testStemPat true
def testProjRe : Regex.Re := rx testProjPat true
def testsSuffixRe : Regex.Re := rx "^[A-Za-z0-9_.-]*Tests?$"
def strRe : Regex.Re := rx strPat
def commentRe : Regex.Re := rx commentPat
def defHeadRe : Regex.Re := rx defHeadPat
def callRe : Regex.Re := rx callPat
def funcRe : Regex.Re := rx funcPat
def rustAttrRe : Regex.Re := rx rustAttrPat
def rustCfgTestRe : Regex.Re := rx rustCfgTestPat
def rustTestAttrRe : Regex.Re := rx rustTestAttrPat
def zigTestRe : Regex.Re := rx zigTestPat

def extLangOf (e : String) : String :=
  (Arr.lookupWord " jsx:js ts:js tsx:js mjs:js cjs:js bash:sh zsh:sh pyi:py fs:cs " e).getD e

def segs (rel : String) : List String := splitOn '/' rel
def dirsOf (rel : String) : List String := (segs rel).dropLast
def testStem (stem : String) : Bool := hit testStemRe stem || hit testsSuffixRe stem

def isTestDir (s : String) : Bool := Arr.inWords testDirNames (lowerStr s) || hit testProjRe s

def hasFixtureUnder : List String → Bool
  | [] => false
  | seg :: rest => (isTestDir seg && rest.any (fun s => Arr.inWords fixtureDirNames (lowerStr s))) || hasFixtureUnder rest

def testCandidate (rel : String) : Bool :=
  let e := extOf rel
  let isCode := Arr.inWords codeExts e
  if !isCode && !Arr.inWords dataExts e then false
  else
    let deep := dirsOf rel
    let last := deep.getLast?
    hasFixtureUnder deep
      || (e == "rs" && last.map lowerStr == some "tests")
      || (isCode && (last.any isTestDir || deep.any (fun s => lowerStr s == "__tests__") || testStem (stemOf rel)))

def e2eNamed (rel : String) : String :=
  if (dirsOf rel).any (hit e2eRe) then "end-to-end path"
  else if hit e2eRe (stemOf rel) then "end-to-end name" else ""

def spawnRes : List (String × Regex.Re) := spawnPats.map (fun (k, p) => (k, rx p true))

def spawnHit (rel text : String) : String :=
  match spawnRes.find? (·.1 == extLangOf (extOf rel)) with
  | some (_, r) => if hit r text then "spawns a process or a server" else ""
  | none => ""

def g1 (r : Regex.Re) (s : String) : Option String :=
  let a := s.toList.toArray
  (Regex.searchArr r a).bind (fun cp => Regex.grp a cp 1)

def cargoNameRe : Regex.Re := rx "(?ms)^\\[package\\].*?^name\\s*=\\s*\"([^\"]+)\""
def pyNameRe : Regex.Re := rx "(?m)^name\\s*=\\s*\"([^\"]+)\""
def pkgNameRe : Regex.Re := rx "\"name\"\\s*:\\s*\"([^\"]+)\""
def csNameRe : Regex.Re := rx "<(?:RootNamespace|AssemblyName)>([^<]+)<"

def endsWithS (s suf : String) : Bool := s.toList.reverse.take suf.length == suf.toList.reverse

def projectNames (repo : String) (commit : Option (List (String × ByteArray))) (trackedFiles : List String) :
    IO (List String) := do
  let mut names : List String := []
  let rels := match commit with | some c => c.map (fun (p : String × ByteArray) => p.1) | none => trackedFiles
  for rel in rels do
    let base := baseName rel
    if !Arr.inWords " Cargo.toml pyproject.toml package.json " base && !endsWithS base ".csproj" && !endsWithS base ".fsproj" then continue
    let text ← match commit with
      | some c => pure (utf8 ((lookupB c rel).getD ByteArray.empty))
      | none => pure ((← readBytes (joinPath repo rel)).map utf8 |>.getD "")
    let r := if base == "Cargo.toml" then cargoNameRe else if base == "pyproject.toml" then pyNameRe
      else if base == "package.json" then pkgNameRe else csNameRe
    if let some n := g1 r text then
      names := String.ofList ((baseName n).toList.map (fun c => if c == '-' then '_' else c)) :: n :: names
  for rel in rels do
    let parts := segs rel
    if parts.getLast? == some "__init__.py" && parts.length > 1 then names := Arr.At.ix parts (parts.length - 2) :: names
    if parts.head? == some "src" && parts.length > 2 then names := Arr.At.ix parts 1 :: names
    let last := parts.getLast?.getD ""
    if endsWithS rel ".py" && last.length > 4 then
      let stem := String.ofList (last.toList.take (last.length - 3))
      if !Arr.inWords " __init__ conftest setup " stem && !testStem stem then names := stem :: names
  return dedupStrs (names.filter (·.length > 1))

def rsUseRe : Regex.Re := rx "\\buse\\s+(?:crate|super|self)::"
def rsModRe : Regex.Re := rx "\\bmod\\s+\\w+\\s*;"
def pyRelRe : Regex.Re := rx "\\bfrom\\s+\\.\\s*import\\b|\\bfrom\\s+\\.\\w+\\s+import\\b"
def goPkgRe : Regex.Re := rx "(?m)^package\\s+\\w+"
def jsRelRe : Regex.Re := rx "(?:from|require\\()\\s*[\"']\\.{1,2}/"
def lispRe : Regex.Re := rx "\\(in-package|\\(defpackage|load-system|quickload|\\brequire\\b"
def zigImpRe : Regex.Re := rx "@import\\(\"([^\"]*src|[^\"]*cwd|[^\"]*root)"

def internalRef (rel text : String) (names : List String) : Bool :=
  let e := extOf rel
  if e == "rs" then hit rsUseRe text || hit rsModRe text ||
    names.any (fun n => hit (rx ("\\b(?:use|extern\\s+crate)\\s+" ++ reEscape n ++ "\\b")) text)
  else if e == "py" then hit pyRelRe text || names.any (fun n =>
    hit (rx ("(?m)^\\s*(?:from\\s+" ++ reEscape n ++ "(?:\\.|\\s+import)|import\\s+" ++ reEscape n ++ "(?:\\.|\\s|$))")) text)
  else if e == "go" then hit goPkgRe text
  else if Arr.inWords " js ts tsx jsx mjs cjs " e then hit jsRelRe text ||
    names.any (fun n => hit (rx ("(?:from|require\\()\\s*[\"'](?:" ++ reEscape n ++ ")(?:[\"'/])")) text)
  else if e == "cs" || e == "fs" then names.any (fun n => hit (rx ("\\busing\\s+" ++ reEscape n ++ "\\b")) text)
  else if Arr.inWords " lisp el clj " e then hit lispRe text
  else if e == "zig" then hit zigImpRe text
  else false

structure Call where
  name : String
  path : List String
  dotted : Bool
  chained : Bool

def splitPath (s : String) : List String :=
  let cs := s.toList
  let rec go : Nat → List Char → List Char → List String
    | 0, _, acc | _ + 1, [], acc => [String.ofList acc.reverse]
    | f + 1, ':' :: ':' :: r, acc | f + 1, '.' :: r, acc => String.ofList acc.reverse :: go f r []
    | f + 1, c :: r, acc => go f r (c :: acc)
  (go (cs.length + 1) cs []).map strip

def callsIn (text : String) : List Call := Id.run do
  let a1 := (Regex.subArr strRe text.toList.toArray (fun _ => ['"', '"'])).toArray
  let masked := (Regex.subArr commentRe a1 (fun cp =>
    let (s, e) := Regex.span0 cp
    ((a1.toList.drop s).take (e - s)).map (fun c => if c == '\n' then c else ' '))).toArray
  let mut out : Array Call := #[]
  for cp in Regex.findAllArr callRe masked do
    let (st, _) := Regex.span0 cp
    let before : Option Char := if st > 0 then masked[st - 1]? else none
    if before == some '!' || before == some '[' || before == some '#' || before == some '@' then continue
    let expr := (Regex.grp masked cp 1).getD ""
    if strip expr == "pub" then continue
    if hit defHeadRe (String.ofList ((masked.toList.drop (st - min st 24)).take (min st 24))) then continue
    let parts := splitPath expr
    out := out.push { name := parts.getLast?.getD "", path := parts, dotted := expr.toList.contains '.', chained := before == some '.' }
  return out.toList

structure Def where
  rel : String
  start : Nat
  body : String

def mapGet [Inhabited α] (m : Array (String × α)) (k : String) : α :=
  ((m.find? (·.1 == k)).map (·.2)).getD default

def mapSet (m : Array (String × α)) (k : String) (v : α) : Array (String × α) :=
  match m.findIdx? (·.1 == k) with
  | some i => Arr.aset m i (k, v)
  | none => m.push (k, v)

structure FMap where
  defs : Array (String × List Def) := #[]
  files : List String := []
  modules : List String := []
  texts : Array (String × String) := #[]

instance : Inhabited FMap := ⟨{}⟩

def moduleOf (rel : String) : String :=
  let parts := segs rel
  let last := parts.getLast?.getD ""
  let stem := stemOf last
  if Arr.inWords " mod index __init__ main lib " stem && parts.length > 1 then Arr.At.ix parts (parts.length - 2) else stem

def fmExts : String := " rs py zig go js ts tsx jsx mjs cjs cs lisp el rb lua "

def functionMap (repo : String) (trackedFiles : List String) (overlay : List (String × String)) (exact : Bool) : IO FMap := do
  let mut fm : FMap := {}
  for rel in (if exact then overlay.map (·.1) else trackedFiles) do
    if !Arr.inWords fmExts (extOf rel) || inSkip rel then continue
    let text ← match overlay.find? (·.1 == rel) with
      | some (_, t) => pure t
      | none => match ← readBytes (joinPath repo rel) with | some d => pure (utf8 d) | none => continue
    fm := { fm with files := rel :: fm.files, texts := mapSet fm.texts rel text }
    let arr := text.toList.toArray
    let ma := ((Regex.findAllArr funcRe arr).map fun cp =>
      ((Regex.span0 cp).1, ((Regex.grp arr cp 1).orElse (fun _ => Regex.grp arr cp 2)).getD "")).toArray
    for i in [0:ma.size] do
      let (st, name) := Arr.At.ix ma i
      let stop := if i + 1 < ma.size then (Arr.At.ix ma (i + 1)).1 else arr.size
      let d : Def := { rel := rel, start := st, body := String.ofList ((arr.toList.drop st).take (stop - st)) }
      fm := { fm with defs := mapSet fm.defs name (mapGet fm.defs name ++ [d]) }
  return { fm with modules := dedupStrs (fm.files.map moduleOf) }

def fromImportRe : Regex.Re := rx "(?m)^\\s*from\\s+([\\w.]+)\\s+import|^\\s*import\\s+([\\w.]+)"
def rsUseModRe : Regex.Re := rx "\\buse\\s+([A-Za-z_]\\w*(?:::\\w+)*)"
def jsFromRe : Regex.Re := rx "(?:from|require\\()\\s*[\"']([^\"']+)[\"']"
def goImpRe : Regex.Re := rx "\"([\\w./-]+)\""

def importedModules (rel text : String) : List String := Id.run do
  let arr := text.toList.toArray
  let mut mods : List String := []
  for cp in Regex.findAllArr fromImportRe arr do
    let ps := splitOn '.' (((Regex.grp arr cp 1).orElse (fun _ => Regex.grp arr cp 2)).getD "")
    mods := (ps.head?.getD "") :: (ps.getLast?.getD "") :: mods
  let e := extOf rel
  if e == "rs" then
    for cp in Regex.findAllArr rsUseModRe arr do
      let ps := splitPath ((Regex.grp arr cp 1).getD "")
      if !Arr.inWords " std core alloc " (ps.head?.getD "") then
        mods := (ps.head?.getD "") :: (ps.getLast?.getD "") :: mods
  if Arr.inWords " js ts tsx jsx mjs cjs " e then
    for cp in Regex.findAllArr jsFromRe arr do
      mods := stemOf (baseName ((Regex.grp arr cp 1).getD "")) :: mods
  if e == "go" then
    for cp in Regex.findAllArr goImpRe arr do
      mods := baseName ((Regex.grp arr cp 1).getD "") :: mods
  return mods.filter (!·.isEmpty)

def fileMods (fm : FMap) (rel : String) : List String := importedModules rel (mapGet fm.texts rel)

inductive Res where | none | ambig | one (d : Def)

def langKey (rel : String) : String := extLangOf (extOf rel)

def resolveCall (name rel : String) (fm : FMap) (qual : String) : Res :=
  let lang := langKey rel
  let defs0 := (mapGet fm.defs name).filter (fun d => langKey d.rel == lang)
  let defs := if !qual.isEmpty && !Arr.inWords " crate super self Self " qual then defs0.filter (fun d => moduleOf d.rel == qual) else defs0
  if defs.isEmpty then .none
  else
    let p1 := defs.filter (·.rel == rel)
    let pool := if !p1.isEmpty then p1 else
      let mods := fileMods fm rel
      let p2 := defs.filter (fun d => mods.contains (moduleOf d.rel))
      if !p2.isEmpty then p2 else defs
    match pool with | [d] => .one d | _ => .ambig

def stdReceiverOk (rel : String) (path : List String) (name : String) (dotted : Bool) (fm : FMap) : Bool :=
  let lang := langKey rel
  let qual := if path.length > 1 then Arr.At.ix path (path.length - 2) else ""
  if lang == "rs" then !dotted && (Arr.inWords rsStdModules qual || Arr.inWords stdHeads qual)
  else if lang == "py" then Arr.inWords pyStdModules qual && (fileMods fm rel).contains qual && !(qual == "json" && (name == "load" || name == "dump"))
  else if lang == "js" then Arr.inWords jsStdModules qual
  else false

def tracedUnit (fm : FMap) : Nat → String → String → List (String × Nat) → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, rel, text, stack, depth =>
    if !(spawnHit rel text).isEmpty || depth > 32 then false
    else
      let follow (d : Def) : Bool :=
        stack.contains (d.rel, d.start) || tracedUnit fm f d.rel d.body ((d.rel, d.start) :: stack) (depth + 1)
      (callsIn text).all fun c =>
        let qual := if c.path.length > 1 then Arr.At.ix c.path (c.path.length - 2) else ""
        if c.chained then false
        else if qual.isEmpty then
          match resolveCall c.name rel fm qual with
          | .ambig => false
          | .none => Arr.inWords safeCalls c.name || Arr.inWords stdHeads c.name || startsWith c.name "assert"
          | .one d => follow d
        else if Arr.inWords " crate super self Self " qual || fm.modules.contains qual then
          match resolveCall c.name rel fm qual with | .one d => follow d | _ => false
        else stdReceiverOk rel c.path c.name c.dotted fm

def unitProven (rel text : String) (fm : FMap) : Bool := tracedUnit fm 40 rel text [] 0

def classifyTest (rel text : String) (names : List String) (fm : FMap) : String × String :=
  let named := e2eNamed rel
  if !named.isEmpty then ("e2e", named)
  else
    let h := spawnHit rel text
    if !h.isEmpty then ("e2e", h)
    else if !internalRef rel text names || !unitProven rel text fm then ("unknown", "")
    else ("unit", "")

def testRoot (rel : String) : String :=
  let rec go : List String → List String → String
    | [], _ | [_], _ => ""
    | seg :: rest, acc =>
      let acc' := seg :: acc
      if isTestDir seg then String.intercalate "/" acc'.reverse else go rest acc'
  go (segs rel) []

def isBlankS (s : String) : Bool := (strip s).isEmpty

def dropSpans (src : String) (spans : List (Nat × Nat)) : String :=
  let rec go : List String → Nat → Bool → Array String → Array String
    | [], _, _, out => out
    | l :: rest, i, after, out =>
      if spans.any (fun (a, z) => a ≤ i && i ≤ z) then go rest (i + 1) true out
      else if after && isBlankS l && out.size > 0 && isBlankS (Arr.At.ix out (out.size - 1)) then go rest (i + 1) false out
      else go rest (i + 1) (if isBlankS l then after else false) (out.push l)
  let body := String.intercalate "\n" ((go (splitOn '\n' src) 0 false #[]).toList.reverse.dropWhile isBlankS).reverse
  if body.isEmpty then body else body ++ "\n"

def findStr (t : Array Char) (p : List Char) (st lim : Nat) : Option Nat :=
  let hi := min lim t.size
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | f + 1, i =>
      if i + p.length > hi then none
      else if (List.range p.length).all (fun k => Arr.At.ix t (i + k) == Arr.At.ix p k) then some i
      else go f (i + 1)
  go (hi - st + 1) st

def rustStrEnd (t : Array Char) (i : Nat) : Nat :=
  let rec cntH : Nat → Nat → Nat
    | 0, h => h
    | k + 1, h => if Arr.At.ix t k == '#' then cntH k (h + 1) else h
  let hashes := cntH i 0
  if i > hashes && Arr.At.ix t (i - hashes - 1) == 'r' then
    let close := '"' :: List.replicate hashes '#'
    match findStr t close (i + 1) t.size with | some k => k + close.length | none => t.size
  else
    let rec go : Nat → Nat → Nat
      | 0, _ => t.size
      | f + 1, k =>
        if k ≥ t.size then t.size
        else let c := Arr.At.ix t k
          if c == '\\' then go f (k + 2) else if c == '"' then k + 1 else go f (k + 1)
    go (t.size - i) (i + 1)

def rustCharEnd (t : Array Char) (j : Nat) : Option Nat :=
  let n := t.size
  if j + 1 < n && Arr.At.ix t (j + 1) == '\\' then
    match findStr t ['\''] (j + 2) (min n (j + 16)) with
    | some k => if ((t.toList.drop j).take (k - j)).contains '\n' then none else some (k + 1)
    | none => none
  else if j + 2 < n && Arr.At.ix t (j + 2) == '\'' && Arr.At.ix t (j + 1) != '\n' && Arr.At.ix t (j + 1) != '\'' then some (j + 3)
  else none

def rustBlockEnd (t : Array Char) (j0 : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, j, _ => j
    | _, j, 0 => j
    | f + 1, j, dep =>
      if j ≥ t.size then j
      else if Arr.At.ix t j == '/' && j + 1 < t.size && Arr.At.ix t (j + 1) == '*' then go f (j + 2) (dep + 1)
      else if Arr.At.ix t j == '*' && j + 1 < t.size && Arr.At.ix t (j + 1) == '/' then go f (j + 2) (dep - 1)
      else go f (j + 1) dep
  go (t.size - j0) (j0 + 2) 1

def rustScan (t : Array Char) (i : Nat) (item : Bool) : Nat :=
  let n := t.size
  let rec go : Nat → Nat → Int → Bool → Nat
    | 0, _, _, _ => n
    | f + 1, j, dep, inItem =>
      if j ≥ n then n
      else
        let c := Arr.At.ix t j
        if c == '"' then go f (rustStrEnd t j) dep inItem
        else if c == '\'' then match rustCharEnd t j with | some ce => go f ce dep inItem | none => go f (j + 1) dep inItem
        else if c == '/' && j + 1 < n && Arr.At.ix t (j + 1) == '/' then go f ((findStr t ['\n'] j n).getD n) dep inItem
        else if c == '/' && j + 1 < n && Arr.At.ix t (j + 1) == '*' then go f (rustBlockEnd t j) dep inItem
        else if inItem then
          if c == '{' then go f (j + 1) 1 false else if c == ';' then j + 1 else go f (j + 1) dep true
        else if c == '{' then go f (j + 1) (dep + 1) false
        else if c == '}' then if dep == 1 then j + 1 else go f (j + 1) (dep - 1) false
        else go f (j + 1) dep false
  go (n - i + 1) i 0 item

structure Span where
  start : Nat
  stop : Nat
  text : String

def countNl (t : Array Char) (e : Nat) : Nat := ((t.toList.take e).filter (· == '\n')).length

def lineStartsC (ls : List String) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut off := 0
  for l in ls do out := out.push off; off := off + l.length + 1
  return out

def joinLines (ls : Array String) (a z : Nat) : String := String.intercalate "\n" ((ls.toList.drop a).take (z + 1 - a))

def rustTestSpans (text : String) : List Span :=
  let ls := (splitOn '\n' text).toArray
  let starts := lineStartsC ls.toList
  let t := text.toList.toArray
  let rec backAttr : Nat → Nat
    | 0 => 0
    | a + 1 => if hit rustAttrRe (Arr.At.ix ls a) then backAttr a else a + 1
  let rec fwd (p : String → Bool) : Nat → Nat → Nat
    | 0, k => k
    | f + 1, k => if k < ls.size && p (Arr.At.ix ls k) then fwd p f (k + 1) else k
  let rec go : Nat → Nat → Array Span → List Span
    | 0, _, out => out.toList
    | f + 1, i, out =>
      if i ≥ ls.size then out.toList
      else if !(hit rustCfgTestRe (Arr.At.ix ls i) || hit rustTestAttrRe (Arr.At.ix ls i)) then go f (i + 1) out
      else
        let a := backAttr i
        let k1 := fwd (hit rustAttrRe) (ls.size - i) (i + 1)
        let k := fwd isBlankS (ls.size - k1) k1
        if k ≥ ls.size then out.toList
        else
          let last := countNl t (rustScan t (Arr.At.ix starts k) true)
          go f (last + 1) (out.push { start := a, stop := last, text := joinLines ls a last })
  go (ls.size + 1) 0 #[]

def zigTestSpans (text : String) : List Span :=
  let ls := (splitOn '\n' text).toArray
  let starts := lineStartsC ls.toList
  let t := text.toList.toArray
  let rec go : Nat → Nat → Array Span → List Span
    | 0, _, out => out.toList
    | f + 1, i, out =>
      if i ≥ ls.size then out.toList
      else match Regex.matchAt zigTestRe (Arr.At.ix ls i).toList.toArray 0 with
        | none => go f (i + 1) out
        | some cp =>
          let last := countNl t (rustScan t (Arr.At.ix starts i + (Regex.span0 cp).2 - 1) false)
          go f (i + 1) (out.push { start := i, stop := last, text := joinLines ls i last })
  go ls.size 0 #[]

def pyTestSpans (text : String) : List Span :=
  let d := text.toUTF8
  match Python.tokenize d with
  | none => []
  | some lines =>
    let ls := (splitOn '\n' text).toArray
    let lstarts := Rewrite.lineStarts d
    let rec backDec : Nat → Nat → Nat
      | 0, first => first
      | q + 1, first =>
        let pl := Arr.At.ix lines q
        if pl.indent == 0 && pl.toks.size > 0 && Python.isOp (Arr.At.ix pl.toks 0) 64 then
          backDec q (Rewrite.bisect lstarts (Arr.At.ix pl.toks 0).s)
        else first
    let rec fwdInd : Nat → Nat → Nat
      | 0, e => e
      | f + 1, e => if e + 1 < lines.size && (Arr.At.ix lines (e + 1)).indent > 0 then fwdInd f (e + 1) else e
    let rec go : Nat → Nat → Array Span → List Span
      | 0, _, out => out.toList
      | f + 1, li, out =>
        if li ≥ lines.size then out.toList
        else
          let l := Arr.At.ix lines li
          if l.indent != 0 || l.toks.size < 2 then go f (li + 1) out
          else
            let t0 := Arr.At.ix l.toks 0
            let isAsync := Python.isName t0 "async"
            let kw := if isAsync then Arr.At.ix l.toks 1 else t0
            match (if isAsync then l.toks[2]? else l.toks[1]?) with
            | none => go f (li + 1) out
            | some nt =>
              let ok := nt.kind == 0 && ((Python.isName kw "def" && (startsWith nt.name "test_" || nt.name == "test"))
                || (Python.isName kw "class" && startsWith nt.name "Test"))
              if !ok then go f (li + 1) out
              else
                let first := backDec li (Rewrite.bisect lstarts t0.s)
                let lt := (Arr.At.ix lines (fwdInd (lines.size - li) li)).toks
                let last := Rewrite.bisect lstarts ((Arr.At.ix lt (lt.size - 1)).e - 1)
                go f (li + 1) (out.push { start := first, stop := last, text := joinLines ls first last })
    go lines.size 0 #[]

def testSpans (rel text : String) : List Span :=
  match extOf rel with
  | "rs" => rustTestSpans text
  | "py" => pyTestSpans text
  | "zig" => zigTestSpans text
  | _ => []

def stripTestBlocks (rel src : String) (fm : FMap) : String :=
  let drop := (testSpans rel src).filter (fun s => unitProven rel s.text fm) |>.map (fun s => (s.start, s.stop))
  if drop.isEmpty then src else dropSpans src drop

def hdrRe : Regex.Re := rx "^\\s*\\[\\[?([^\\]]+)\\]\\]?\\s*(?:#.*)?$"
def hdr2Re : Regex.Re := rx "^\\s*\\[\\[?([^\\]]+)\\]\\]?\\s*$"
def secRe : Regex.Re := rx "^\\s*\\["
def pathRe : Regex.Re := rx "^\\s*path\\s*=\\s*\"([^\"]+)\"" (ml := true)
def nameRe : Regex.Re := rx "^\\s*name\\s*=\\s*\"([^\"]+)\"" (ml := true)

def cargoTrim (text : String) (doomed : List String) : String × Bool :=
  let ls := (splitOn '\n' text).toArray
  let stems := doomed.map stemOf
  let rec skipSec : Nat → Nat → Nat
    | 0, s => s
    | f + 1, s => if s < ls.size && !hit secRe (Arr.At.ix ls s) then skipSec f (s + 1) else s
  let rec go : Nat → Nat → Array String → Bool → Array String × Bool
    | 0, _, out, ch => (out, ch)
    | f + 1, i, out, ch =>
      if i ≥ ls.size then (out, ch)
      else
        let name := (g1 hdrRe (Arr.At.ix ls i)).map strip
        let stop := if name.isSome then skipSec (ls.size - i) (i + 1) else i
        let drop := name == some "test" && (
          let block := String.intercalate "\n" ((ls.toList.drop i).take (stop - i))
          let target := ((g1 pathRe block).map normPath).getD ""
          (!target.isEmpty && doomed.contains target) || (target.isEmpty && (g1 nameRe block).any (stems.contains ·)))
        if drop then go f stop out true else go f (i + 1) (out.push (Arr.At.ix ls i)) ch
  let (out, ch) := go (ls.size + 1) 0 #[] false
  (String.intercalate "\n" (out.toList.reverse.dropWhile isBlankS).reverse ++ "\n", ch)

structure Plan where
  deletes : List String := []
  keeps : List (String × String) := []
  edits : List (String × String) := []
  fmap : FMap := {}

def planTests (repo : String) (tracked0 exclude onlyAbs : List String) : IO Plan := do
  let mut filesA : Array String := #[]
  for f in tracked0 do
    if !inSkip f && (← isFile (joinPath repo f)) then filesA := filesA.push f
  let mut files := filesA.toList
  if !onlyAbs.isEmpty then
    let inScope := onlyAbs.map (relPath · repo)
    files := files.filter (inScope.contains ·)
  let fm ← functionMap repo tracked0 [] false
  if files.isEmpty then return { fmap := fm }
  let names ← projectNames repo none tracked0
  let mut cands : Array String := #[]
  let mut keeps : Array (String × String) := #[]
  for rel in files do
    if ignored exclude rel || !testCandidate rel then continue
    let full := joinPath repo rel
    if Arr.inWords dataExts (extOf rel) then cands := cands.push rel; continue
    match ← readBytes full with
    | none => keeps := keeps.push (full, "keep-e2e:unreadable test file")
    | some d =>
      let (v, why) := classifyTest rel (utf8 d) names fm
      if v == "e2e" then keeps := keeps.push (full, "keep-e2e:" ++ why)
      else if v == "unknown" then keeps := keeps.push (full, "keep-unknown:no evidence it is a unit test")
      else cands := cands.push rel
  let roots := keeps.toList.filterMap (fun (p, k) => if startsWith k "keep-e2e" then some (testRoot (relPath p repo)) else none)
  let mut pending : Array String := #[]
  for rel in cands do
    if roots.contains (testRoot rel) && (dirsOf rel).any (fun s => Arr.inWords fixtureDirNames (lowerStr s)) then
      keeps := keeps.push (joinPath repo rel, "keep-e2e:fixtures of end-to-end tests")
    else pending := pending.push rel
  let mut cargo : Array (String × String) := #[]
  for rel in files do
    if baseName rel == "Cargo.toml" then
      if let some d ← readBytes (joinPath repo rel) then cargo := cargo.push (rel, utf8 d)
  let mut declared : List String := []
  for (rel, text) in cargo do
    let mut sec := ""
    for line in splitOn '\n' text do
      if let some h := g1 hdr2Re line then sec := strip h; continue
      if let some p := g1 pathRe line then
        if sec != "test" && !startsWith sec "dev-dependencies" then
          declared := normPath (joinPath (dirName rel) p) :: declared
  let candList := pending.toList
  let blob ← readCorpus repo (files.filter (fun f => !candList.contains f && baseName f != "Cargo.toml")) true
  let mut deletes : Array String := #[]
  for rel in pending do
    let base := baseName rel
    let stem := stemOf rel
    let needles := [base] ++ (if stem.length ≥ 8 && !Arr.inWords commonBasenames base then [stem] else [])
    if declared.contains rel then keeps := keeps.push (joinPath repo rel, "keep-ref:declared as a Cargo target"); continue
    let rb := rel.toUTF8
    if blob.any (bytesContain · rb) || needles.any (fun nd => !Arr.inWords commonBasenames nd && blob.any (bytesContain · nd.toUTF8)) then
      keeps := keeps.push (joinPath repo rel, "keep-ref:referenced by retained files"); continue
    deletes := deletes.push rel
  let delList := deletes.toList
  let mut edits : Array (String × String) := #[]
  for (rel, text) in cargo do
    let (new, ch) := cargoTrim text delList
    if ch && new != text then edits := edits.push (joinPath repo rel, new)
  return { deletes := delList, keeps := keeps.toList, edits := edits.toList, fmap := fm }

def lexLangs : String :=
  " Lisp CommonLisp Luau Toml Glsl Wgsl PowerShell Sql Zsh Fish Scss Xml Proto Makefile Dockerfile Hcl Jsonc Zig Lean "

def scanOrder (blobs : List (String × String × ByteArray)) : List (String × String × ByteArray) :=
  let sg := blobs.filter (fun (_, l, _) => !Arr.inWords lexLangs l)
  let lex := blobs.filter (fun (_, l, _) => Arr.inWords lexLangs l)
  let langs := dedupStrs (lex.map (·.2.1))
  sg ++ langs.flatMap (fun l => lex.filter (fun (_, x, _) => x == l))

def treeEntries (repo sha : String) : IO (List (String × String × Nat)) := do
  let (rc, out) ← runB "git" #["-C", repo, "ls-tree", "-r", "-l", "-z", sha]
  if rc != 0 then return []
  let mut res : Array (String × String × Nat) := #[]
  for rec in splitNul (utf8 out) do
    let cs := rec.toList
    if !cs.contains '\t' then continue
    let hdr := String.ofList (cs.takeWhile (· != '\t'))
    let path := String.ofList (cs.drop (hdr.length + 1))
    let parts := words hdr
    if parts.length < 4 || Arr.At.ix parts 1 != "blob" || Arr.At.ix parts 0 == "120000" then continue
    if let some sz := (Arr.At.ix parts 3).toNat? then res := res.push (path, Arr.At.ix parts 2, sz)
  return res.toList

def treePaths (repo sha : String) : IO (List String) := do
  let (rc, out) ← runB "git" #["-C", repo, "ls-tree", "-r", "--name-only", "-z", sha]
  return if rc != 0 then [] else splitNul (utf8 out)

def anyAdded (s : Span) (added : List Nat) : Bool :=
  added.any (fun ln => s.start + 1 ≤ ln && ln ≤ s.stop + 1)

def hookTests (top : String) (relevant : Array String) (blobs : List (String × String × ByteArray))
    (added : List (String × List Nat)) : IO (Array (String × Nat × String)) := do
  let tr ← tracked top
  let names ← projectNames top none tr
  let overlay := blobs.map (fun (f, _, d) => (f, utf8 d))
  let fm ← functionMap top tr overlay false
  let mut bad : Array (String × Nat × String) := #[]
  for f in relevant do
    if !testCandidate f || !(e2eNamed f).isEmpty then continue
    let mut text := ((overlay.find? (·.1 == f)).map (·.2)).getD ""
    if text.isEmpty then
      let some d ← readBytes (joinPath top f) | continue
      text := utf8 d
    if (classifyTest f text names fm).1 == "unit" then bad := bad.push (f, 0, "test: unit test (cleanker.strip-tests)")
  for (f, _, d) in blobs do
    if !(e2eNamed f).isEmpty || testCandidate f then continue
    let adds := ((added.find? (·.1 == f)).map (·.2)).getD []
    for s in testSpans f (utf8 d) do
      if unitProven f s.text fm && anyAdded s adds then
        bad := bad.push (f, s.start + 1, "test: in-file unit test (cleanker.strip-tests)")
        break
  return bad

def prePushTests (top _localSha : String) (bases files : List String) (treeBlobs rawOids : List (String × ByteArray))
    (entries : List (String × String × Nat)) (addedBy : List (String × List Nat)) : IO (Array (String × String)) := do
  let names ← projectNames top (some treeBlobs) []
  let fm ← functionMap top [] (treeBlobs.map (fun (p, d) => (p, utf8 d))) true
  let mut bad : Array (String × String) := #[]
  for f in files do
    let oid := ((entries.find? (·.1 == f)).map (·.2.1)).getD ""
    let some raw := lookupB rawOids oid | continue
    let added := ((addedBy.find? (·.1 == f)).map (·.2)).getD []
    if added.isEmpty then continue
    let text := utf8 raw
    if testCandidate f then
      if (classifyTest f text names fm).1 != "unit" then continue
      let mut newer := true
      for b in bases do
        if (← treePaths top b).contains f then newer := false
      if newer || (testSpans f text).any (anyAdded · added) then bad := bad.push (f, "unit test (cleanker.strip-tests)")
      continue
    if !Arr.inWords " rs py zig " (extOf f) || !(e2eNamed f).isEmpty then continue
    if (testSpans f text).any (fun s => unitProven f s.text fm && anyAdded s added) then
      bad := bad.push (f, "in-file unit test (cleanker.strip-tests)")
  return bad

end Cleanker.Tests
