import Cleanker.Sys
import Cleanker.Regex
import Cleanker.Glob
import Cleanker.Scan
import Cleanker.Arr

namespace Cleanker.Repo

open Cleanker.Policy Cleanker.Sys

abbrev KV := List (String × String)

def kvGet (m : KV) (k : String) : Option String := (m.find? (·.1 == k)).map (·.2)

structure Cfg where
  loc : KV
  merged : KV

def parseScoped : List String → KV → KV → Cfg
  | scope :: rec :: tail, loc, merged =>
    let cs := rec.toList
    let k := cs.takeWhile (· != '\n')
    let entry := (lowerStr (String.ofList k), String.ofList (cs.drop (k.length + 1)))
    parseScoped tail (if scope == "local" then entry :: loc else loc) (entry :: merged)
  | _, loc, merged => { loc := loc, merged := merged }

def gitConfig (repo : String) : IO Cfg := do
  return parseScoped (splitNul (← gitOut repo #["config", "--list", "--show-scope", "-z"])) [] []

def setting (c : Cfg) (key : String) : String :=
  let k := lowerStr key
  strip ((kvGet c.loc k).getD ((kvGet c.merged k).getD ""))

def remotes (repo : String) : IO KV := do
  let mut acc : KV := []
  for line in lines (← gitOut repo #["remote", "-v"]) do
    let cs := line.toList
    if !cs.contains '\t' then continue
    let left := cs.takeWhile (· != '\t')
    let name := strip (String.ofList left)
    let right := cs.drop (left.length + 1)
    let url := String.ofList (right.take (findParen right))
    if (kvGet acc name).isNone then acc := acc ++ [(name, url)]
  return acc
where
  findParen (r : List Char) : Nat :=
    let rec go : List Char → Nat → Nat
      | ' ' :: '(' :: _, k => k
      | _ :: t, k => go t (k + 1)
      | [], k => k
    go r 0

def ownerRe : Regex.Re := Regex.compile "[:/]([^/:]+)/[^/]+?(?:\\.git)?$"

def ownerOf (url : String) : String :=
  let a := url.toList.toArray
  match Regex.searchArr ownerRe a with
  | some cp => (Regex.grp a cp 1).getD ""
  | none => ""

def words (s : String) : List String :=
  (splitOn ' ' (String.ofList (s.toList.map (fun c => if c == ',' || isWsC c then ' ' else c)))).filter (!·.isEmpty)

def startsWith (s p : String) : Bool := startsWithL p.toList s.toList

def containsStr (h n : String) : Bool :=
  let nb := n.toUTF8
  if nb.size == 0 then true else (Scan.findFrom h.toUTF8 nb.toList 0).1.isSome

def policyReason (repo : String) (c : Cfg) (knownTop : Option String := none) : IO String := do
  if let some v := kvGet c.loc "cleanker.policy" then
    return if truthy v then "explicit on" else "explicit off"
  if truthy ((kvGet c.loc "cleanker.sweep").getD "") then return "explicit sweep on"
  let t0 ← match knownTop with
    | some t => pure t
    | none => pure (strip (← gitOut repo #["rev-parse", "--show-toplevel"]))
  let t1 ← if t0.isEmpty then absPath repo else pure t0
  let top ← realPath t1
  let dev ← realPath (← expandUser "~/dev")
  for sub in splitOn ' ' "contributing ref archive" do
    let root := joinPath dev sub
    if top == root || startsWith top (root ++ "/") then return ""
  let rs ← remotes repo
  if (kvGet rs "upstream").isSome then return ""
  let owners := words (setting c "cleanker.owners")
  let (rc, roots) ← git repo #["log", "--max-parents=0", "--format=%an%x00%ae", "HEAD"]
  if rc == 0 && !(strip roots).isEmpty && !owners.isEmpty then
    for r in lines (strip roots) do
      let rl := lowerStr r
      if !owners.any (fun o => containsStr rl (lowerStr o)) then return ""
  if !owners.isEmpty then
    let owner := ownerOf ((kvGet rs "origin").getD "")
    if !owner.isEmpty && owners.contains owner then return "owner " ++ owner
    if owner.isEmpty then
      for root0 in words (setting c "cleanker.roots") do
        let root ← expandUser root0
        let rr := String.ofList (root.toList.reverse.dropWhile (· == '/')).reverse
        if top == root || startsWith top (rr ++ "/") then return "path " ++ root
  if truthy ((kvGet c.merged "cleanker.policy").getD "") then return "explicit on"
  return ""

def isEnrolled (reason : String) : Bool := !reason.isEmpty && !startsWith reason "explicit off"

def tracked (repo : String) : IO (List String) := do
  return splitNul (← gitOut repo #["ls-files", "-z", "--cached", "--others", "--exclude-standard"])

def ignorePatterns (top : String) (sha : Option String := none) (knownFiles : Option (List String) := none) : IO (List String) := do
  let raw ← match sha with
    | some s => do
      let (rc, o) ← git top #["show", s ++ ":.cleankerignore"]
      pure (if rc == 0 then o else "")
    | none => do
      let p := joinPath top ".cleankerignore"
      let mightExist ← match knownFiles with
        | some fs => if fs.contains ".cleankerignore" then pure true else exists' p
        | none => pure true
      if !mightExist then pure ""
      else
        let o ← gitOut top #["show", ":.cleankerignore"]
        if !o.isEmpty then pure o else
          match ← readBytes p with
          | some d => pure (utf8 d)
          | none => pure ""
  if raw.isEmpty then return []
  let mut out : Array String := #[]
  for line0 in lines raw do
    let line := strip line0
    if line.isEmpty || line.toList.head? == some '#' || Arr.inWords " * ** /* " line then continue
    out := out.push line
  return out.toList

def ignored (pats : List String) (path : String) : Bool :=
  pats.any fun p =>
    Glob.fnmatch path p || startsWith path (String.ofList (p.toList.reverse.dropWhile (· == '/')).reverse ++ "/")

def commonDir (repo : String) : IO String := do
  let o := strip (← gitOut repo #["rev-parse", "--path-format=absolute", "--git-common-dir"])
  return if o.isEmpty then repo else o

structure RepoInfo where
  path : String
  owner : String
  owned : Bool

def discover (root : String) : IO (Array RepoInfo) := do
  let (_, out) ← run "find" #[root, "-maxdepth", "6", "-name", ".git", "-not", "-path", "*/.git/*", "-print0"]
  let mut groups : Array (String × List (String × String)) := #[]
  for g in splitNul out do
    let d := dirName g
    if (splitOn '/' d).any (Arr.inWords skipDirs ·) then continue
    let rel := relPath d root
    if (splitOn '/' rel).any (fun p => p.toList.head? == some '.') then continue
    let cd ← commonDir d
    match groups.findIdx? (·.1 == cd) with
    | some i => groups := Arr.amodify groups i (fun (k, ms) => (k, (d, rel) :: ms))
    | none => groups := groups.push (cd, [(d, rel)])
  let cfg ← gitConfig root
  let owners := words (setting cfg "cleanker.owners")
  let mut repos : Array RepoInfo := #[]
  for (_, members) in groups do
    let mut keyed : Array ((Bool × Bool × Nat) × (String × String)) := #[]
    for (d, rel) in members do
      keyed := keyed.push ((!(← isDir (joinPath d ".git")), startsWith rel "sandbox/", rel.length), (d, rel))
    let lt (x y : (Bool × Bool × Nat) × (String × String)) : Bool :=
      let (a1, a2, a3) := x.1
      let (b1, b2, b3) := y.1
      (!a1 && b1) || (a1 == b1 && ((!a2 && b2) || (a2 == b2 && a3 ≤ b3)))
    if let some (_, (d, rel)) := (keyed.toList.mergeSort lt).head? then
      let owner := ownerOf ((kvGet (← remotes d) "origin").getD "")
      let zone := ((splitOn '/' rel).head?).getD ""
      let owned := owners.contains owner || (owner.isEmpty && (zone == "developing" || zone == "maintaining"))
      repos := repos.push { path := d, owner := owner, owned := owned }
  return repos

def defaultScope (root : String) : IO (Array RepoInfo) := do
  let dev ← expandUser "~/dev"
  let mut out : Array RepoInfo := #[]
  for r in ← discover root do
    if !r.owned then continue
    let rel := relPath r.path dev
    if startsWith rel "contributing/" || startsWith rel "sandbox/" then continue
    if containsStr rel ".spike-work" then continue
    out := out.push r
  return out

def dedupStrs (xs : List String) : List String :=
  (xs.foldl (fun (acc : Array String) x => if acc.contains x then acc else acc.push x) #[]).toList

def chunksOf (n : Nat) (xs : List String) : List (List String) :=
  let rec go : Nat → List String → List (List String) → List (List String)
    | 0, _, acc | _, [], acc => acc.reverse
    | f + 1, rest, acc => go f (rest.drop n) (rest.take n :: acc)
  go (xs.length + 1) xs []

def parseBatch (raw : ByteArray) : List String → Nat → Array (String × ByteArray) → Array (String × ByteArray)
  | [], _, out => out
  | name :: rest, pos, out =>
    match (Scan.findFrom raw [10] pos).1 with
    | none => out
    | some nl =>
      let hdr := utf8 (raw.extract pos nl)
      let pos1 := nl + 1
      let hs := splitOn ' ' hdr
      if hdr.toList.reverse.take 8 == " missing".toList.reverse then parseBatch raw rest pos1 out
      else if hs.length != 3 then out
      else
        let size := ((Arr.At.ix hs 2).toNat?).getD 0
        let out' := if Arr.At.ix hs 1 == "blob" then out.push (name, raw.extract pos1 (pos1 + size)) else out
        parseBatch raw rest (pos1 + size + 1) out'

def batchObjects (repo : String) (names : List String) : IO (List (String × ByteArray)) := do
  let mut out : Array (String × ByteArray) := #[]
  for part in chunksOf 400 (dedupStrs names) do
    let (rc, raw) ← runB "git" #["-C", repo, "cat-file", "--batch"] none (some (String.intercalate "\n" part ++ "\n").toUTF8)
    if rc != 0 then return out.toList
    out := parseBatch raw part 0 out
  return out.toList

def lookupB (m : List (String × ByteArray)) (k : String) : Option ByteArray := (m.find? (·.1 == k)).map (·.2)

def diffAddedLines (hunk : String) : List Nat :=
  match hunk.toList.dropWhile (· != '+') with
  | '+' :: rest =>
    let a := rest.takeWhile Char.isDigit
    let cnt := match rest.drop a.length with
      | ',' :: r => (String.ofList (r.takeWhile Char.isDigit)).toNat?.getD 1
      | _ => 1
    List.range' ((String.ofList a).toNat?.getD 0) cnt
  | _ => []

def escByte : Char → Option UInt8
  | 'a' => some 7 | 'b' => some 8 | 'f' => some 12 | 'n' => some 10 | 'r' => some 13
  | 't' => some 9 | 'v' => some 11 | '\\' => some 92 | '"' => some 34 | _ => none

def unquoteGitPath (s : String) : String :=
  let cs := s.toList
  if cs.length ≥ 2 && cs.head? == some '"' && cs.getLast? == some '"' then
    let body := (cs.drop 1).dropLast
    let rec go : Nat → List Char → Array UInt8 → Array UInt8
      | 0, _, acc | _ + 1, [], acc => acc
      | f + 1, '\\' :: c :: r, acc =>
        match escByte c with
        | some b => go f r (acc.push b)
        | none =>
          if c.toNat ≥ 48 && c.toNat ≤ 55 then
            let ds := ((c :: r).take 3).takeWhile (fun x => x.toNat ≥ 48 && x.toNat ≤ 55)
            let v := ds.foldl (fun a x => a * 8 + (x.toNat - 48)) 0
            go f ((c :: r).drop ds.length) (acc.push v.toUInt8)
          else go f r (acc ++ c.toString.toUTF8.toList.toArray)
      | f + 1, c :: r, acc => go f r (acc ++ c.toString.toUTF8.toList.toArray)
    utf8 (ByteArray.mk (go (body.length + 1) body #[]))
  else s

def batchDiffAdded (repo : String) (args : Array String) (paths : List String) : IO (List (String × List Nat)) := do
  let mut out : Array (String × List Nat) := #[]
  for part in chunksOf 256 ((dedupStrs paths).filter (!·.isEmpty)) do
    let o ← run "git" (#["-C", repo, "-c", "core.quotepath=false", "diff"] ++ args ++
      #["-U0", "-M", "--no-color", "--no-ext-diff", "--"] ++ part.toArray)
    let mut cur : Option Nat := none
    for line in lines o.2 do
      if startsWith line "diff --git " then cur := none
      else if startsWith line "+++ " then
        let raw0 := String.ofList ((line.toList.drop 4).reverse.dropWhile (· == '\t')).reverse
        if raw0 == "/dev/null" then cur := none
        else
          let raw1 := unquoteGitPath raw0
          let raw := if startsWith raw1 "a/" || startsWith raw1 "b/" then String.ofList (raw1.toList.drop 2) else raw1
          match out.findIdx? (·.1 == raw) with
          | some idx => cur := some idx
          | none => cur := some out.size; out := out.push (raw, [])
      else if startsWith line "@@ " then
        if let some idx := cur then
          let add := diffAddedLines line
          out := Arr.amodify out idx (fun (k, v) => (k, v ++ add))
  return out.toList

def bytesContain (hay needle : ByteArray) : Bool :=
  if needle.size == 0 then true else (Scan.findFrom hay needle.toList 0).1.isSome

def readCorpus (repo : String) (files : List String) (skipLinks : Bool) : IO (Array ByteArray) := do
  let mut parts : Array ByteArray := #[]
  for f in files do
    if isMd f || inSkip f then continue
    let p := joinPath repo f
    if skipLinks && (← isLink p) then continue
    if let some sz ← fileSize p then
      if sz ≤ 2000000 then
        if let some d ← readBytes p then parts := parts.push d
  return parts

def refsIn (rel : String) (parts : Array ByteArray) : Bool :=
  let a := rel.toUTF8
  let z := (baseName rel).toUTF8
  parts.any (fun p => bytesContain p a || bytesContain p z)

def refsTo (rel : String) (parts : Array ByteArray) : Nat :=
  let a := rel.toUTF8
  let z := (baseName rel).toUTF8
  (parts.filter (fun t => bytesContain t a || bytesContain t z)).size

end Cleanker.Repo
