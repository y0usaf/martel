import Martel.Compat
import Martel.BuildCache
import Martel.BuildGraph

namespace Martel.BuildCheck

open Martel
open Martel.BuildCache
open Martel.BuildGraph

structure LexFinding where
  line : Nat
  kind : String
  deriving Inhabited

structure LexScan where
  findings : Array LexFinding := #[]
  idents : Array (Nat × String) := #[]
  deriving Inhabited

@[inline] def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || c == '.'

def lineAt (cs : Array Char) (pos : Nat) : Nat := Id.run do
  let lim := if pos < cs.size then pos else cs.size
  let mut line : Nat := 1
  for i in [0:lim] do
    if arrGetD cs i ' ' == '\n' then
      line := line + 1
  return line

@[inline] def charAtIs (cs : Array Char) (i : Nat) (c : Char) : Bool :=
  i < cs.size && arrGetD cs i ' ' == c

def countHashesGo (cs : Array Char) (i k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 =>
    if i + k < cs.size && arrGetD cs (i + k) ' ' == '#' then
      countHashesGo cs i (k + 1) fuel
    else k

def scanToCharGo (cs : Array Char) (k : Nat) (stopc : Char) : Nat → Nat
  | 0 => k + 1
  | fuel + 1 =>
    if k < cs.size then
      if arrGetD cs k ' ' == stopc then k + 1 else scanToCharGo cs (k + 1) stopc fuel
    else k + 1

def identStopGo (cs : Array Char) (k : Nat) : Nat → Nat
  | 0 => k
  | fuel + 1 =>
    if k < cs.size && isIdentChar (arrGetD cs k ' ') then
      identStopGo cs (k + 1) fuel
    else k

def allHashesAt (cs : Array Char) (start hashes : Nat) : Bool := Id.run do
  for k in [0:hashes] do
    unless charAtIs cs (start + k) '#' do
      return false
  return true

def skipRawGo (cs : Array Char) (i hashes : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i < cs.size then
      if arrGetD cs i ' ' == '"' && allHashesAt cs (i + 1) hashes then
        i + 1 + hashes
      else
        skipRawGo cs (i + 1) hashes fuel
    else i

mutual
def skipStringGo (cs : Array Char) (fuel i : Nat) (interp : Bool) (acc : LexScan) : Nat × LexScan :=
  match fuel with
  | 0 => (i, acc)
  | fuel + 1 =>
    if i ≥ cs.size then (i, acc)
    else
      let c := arrGetD cs i ' '
      if c == '\\' then skipStringGo cs fuel (i + 2) interp acc
      else if c == '"' then (i + 1, acc)
      else if interp && c == '{' then
        let (j, acc') := scanCodeGo cs fuel (i + 1) 1 acc
        skipStringGo cs fuel j interp acc'
      else skipStringGo cs fuel (i + 1) interp acc

def scanCodeGo (cs : Array Char) (fuel i depth : Nat) (acc : LexScan) : Nat × LexScan :=
  match fuel with
  | 0 => (i, acc)
  | fuel + 1 =>
    if i ≥ cs.size then (i, acc)
    else
      let c := arrGetD cs i ' '
      let prevIdent := i > 0 && isIdentChar (arrGetD cs (i - 1) ' ')
      if c == '-' && charAtIs cs (i + 1) '-' then
        scanCodeGo cs fuel (i + 2) depth { acc with findings := acc.findings.push ⟨lineAt cs i, "line comment"⟩ }
      else if c == '/' && charAtIs cs (i + 1) '-' then
        scanCodeGo cs fuel (i + 2) depth { acc with findings := acc.findings.push ⟨lineAt cs i, "block comment"⟩ }
      else if c == '"' then
        let prev1 := if i ≥ 1 then arrGetD cs (i - 1) ' ' else ' '
        let prev2 := if i ≥ 2 then arrGetD cs (i - 2) ' ' else ' '
        let interp := i ≥ 2 && prev1 == '!' && (prev2 == 's' || prev2 == 'm' || prev2 == 'f')
        let (j, acc') := skipStringGo cs fuel (i + 1) interp acc
        scanCodeGo cs fuel j depth acc'
      else if c == 'r' && !prevIdent && (charAtIs cs (i + 1) '"' || charAtIs cs (i + 1) '#') then
        let h := countHashesGo cs (i + 1) 0 (cs.size - i)
        if charAtIs cs (i + 1 + h) '"' then
          let j := skipRawGo cs (i + 2 + h) h (cs.size - i)
          scanCodeGo cs fuel j depth acc
        else
          scanCodeGo cs fuel (i + 1) depth acc
      else if c == '\'' && !prevIdent then
        if charAtIs cs (i + 1) '\\' then
          let j := scanToCharGo cs (i + 3) '\'' (cs.size - i)
          scanCodeGo cs fuel j depth acc
        else if charAtIs cs (i + 2) '\'' then
          scanCodeGo cs fuel (i + 3) depth acc
        else
          scanCodeGo cs fuel (i + 1) depth acc
      else if c == '«' then
        let j := scanToCharGo cs (i + 1) '»' (cs.size - i)
        scanCodeGo cs fuel j depth acc
      else if c == '{' then
        scanCodeGo cs fuel (i + 1) (depth + 1) acc
      else if c == '}' then
        if depth == 1 then (i + 1, acc)
        else scanCodeGo cs fuel (i + 1) (depth - 1) acc
      else if (c.isAlpha || c == '_') && !prevIdent then
        let j := identStopGo cs i (cs.size - i + 1)
        let tok := String.ofList (cs.extract i j).toList
        scanCodeGo cs fuel j depth { acc with idents := acc.idents.push (i, tok) }
      else
        scanCodeGo cs fuel (i + 1) depth acc
end

def forbiddenWords : Array String :=
  #["sorry", "admit", "native_decide", "axiom", "unsafe", "dbg_trace"]

def scanSource (src : String) : LexScan :=
  let cs := src.toList.toArray
  let (_, acc) := scanCodeGo cs (cs.size + 1) 0 (cs.size + 2) {}
  let forb := acc.idents.filterMap fun (pos, tok) =>
    if (tok.splitOn ".").any (fun part => arrContainsStr forbiddenWords part) then
      some (⟨lineAt cs pos, s!"forbidden token {tok}"⟩ : LexFinding)
    else none
  { acc with findings := acc.findings ++ forb }

def allowedNonLeanFiles : Array String :=
  #["README.md", "AGENTS.md", "LICENSE", ".gitignore", "lake-manifest.json", "lean-toolchain"]

def baseNameOf (p : String) : String :=
  (p.splitOn "/").getLastD p

def allowedTrackedFile (p : String) : Bool :=
  let b := baseNameOf p
  (strEndsWith b ".lean" && b != ".lean") || arrContainsStr allowedNonLeanFiles b

def stdAxioms : Array String := #["propext", "Classical.choice", "Quot.sound"]

def countSubstr (hay needle : String) : Nat :=
  let parts := hay.splitOn needle
  if parts.length > 0 then parts.length - 1 else 0

def extractAxioms (out : String) : Array String := Id.run do
  let segs := (out.splitOn "depends on axioms: [").drop 1
  let mut res : Array String := #[]
  for seg in segs do
    let inner := (seg.splitOn "]").headD ""
    for a in inner.splitOn "," do
      let t := a.trimAscii.toString
      unless strIsEmpty t do
        res := res.push t
  return res

def dedupStr (a : Array String) : Array String := Id.run do
  let mut seen : HSet String := {}
  let mut out : Array String := #[]
  for x in a do
    unless seen.contains x do
      seen := seen.insert x
      out := out.push x
  return out

def checkAxiomOutput (rc : UInt32) (txt : String) : Bool × Nat × Array String × Array String :=
  let decls := countSubstr txt "depends on axioms" + countSubstr txt "does not depend on any axioms"
  let axs := extractAxioms txt
  let bad := dedupStr (axs.filter (fun a => !(arrContainsStr stdAxioms a)))
  let used := stdAxioms.filter (fun a => arrContainsStr axs a)
  let ok := rc == 0 && decls > 0 && bad.isEmpty && !(strContains txt ": error")
  (ok, decls, used, bad)

def checkDecoupling (ws : Workspace) : Array String := Id.run do
  let mut siblingPrefixes : Array String := #[]
  for pkg in ws.pkgs do
    if pkg.name != "martel" then
      for r in pkg.roots do
        siblingPrefixes := siblingPrefixes.push (r ++ ".")
  let mut errs : Array String := #[]
  for m in ws.mods do
    if m.pkgName == "martel" then
      match String.fromUTF8? m.srcBytes with
      | none => pure ()
      | some src =>
        for pfx in siblingPrefixes do
          if strContains src pfx then
            errs := errs.push s!"martel decoupling violation in {m.filePath}: contains forbidden sibling prefix '{pfx}'"
  return errs

def checkNoPartialPkg (pkgName : String) : Bool :=
  pkgName == "martel" || pkgName == "leash"

def checkPurityOnFiles (rootDir : String) (files : Array String) : IO (Array String × Nat × Nat × Nat × Nat) := do
  let mut errs : Array String := #[]
  let mut badFiles : Nat := 0
  let mut nComments : Nat := 0
  let mut nBanned : Nat := 0
  let mut nPartial : Nat := 0
  for rel in files do
    unless allowedTrackedFile rel do
      errs := errs.push s!"forbidden non-Lean file: {rel}"
      badFiles := badFiles + 1
    if strEndsWith rel ".lean" then
      let full := joinPath rootDir rel
      if ← isFilePath full then
        let src ← IO.FS.readFile full
        let s := scanSource src
        for f in s.findings do
          errs := errs.push s!"{rel}:{f.line}: {f.kind}"
          if strContains f.kind "comment" then
            nComments := nComments + 1
          else
            nBanned := nBanned + 1
        let parts := rel.splitOn "/"
        let inStrictPkg :=
          match parts with
          | "packages" :: pkg :: _ => checkNoPartialPkg pkg
          | _ => false
        if inStrictPkg then
          let cs := src.toList.toArray
          for (pos, tok) in s.idents do
            if tok == "partial" then
              errs := errs.push s!"{rel}:{lineAt cs pos}: forbidden partial"
              nPartial := nPartial + 1
  return (errs, badFiles, nComments, nBanned, nPartial)

def runInternalSelfTests : Array String := Id.run do
  let mut errs : Array String := #[]
  let hAbc := sha256Str "abc"
  let expAbc := "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  if hAbc != expAbc then
    errs := errs.push s!"sha256('abc') mismatch: got {hAbc}"
  let hEmpty := sha256Str ""
  let expEmpty := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  if hEmpty != expEmpty then
    errs := errs.push s!"sha256('') mismatch: got {hEmpty}"
  let sampleSrc := "import Foo.Bar\npublic import all Baz.Qux\nnamespace X\nimport Ignored\n"
  let imps := parseImports sampleSrc
  if imps != #["Foo.Bar", "Baz.Qux"] then
    errs := errs.push s!"parseImports mismatch: got {imps.toList}"
  let cycMods : Array ModInfo := #[
    { name := "A", pkgName := "p", pkgDir := "p", filePath := "p/A.lean", relPath := "A.lean", oleanRel := "A.olean", imports := #["B"], srcBytes := ByteArray.empty, hasMain := false },
    { name := "B", pkgName := "p", pkgDir := "p", filePath := "p/B.lean", relPath := "B.lean", oleanRel := "B.olean", imports := #["A"], srcBytes := ByteArray.empty, hasMain := false }
  ]
  match buildDagFromMods cycMods with
  | .ok _ => errs := errs.push "cycle detector failed to reject A <-> B cycle"
  | .error _ => pure ()
  let okMods : Array ModInfo := #[
    { name := "A", pkgName := "p", pkgDir := "p", filePath := "p/A.lean", relPath := "A.lean", oleanRel := "A.olean", imports := #[], srcBytes := ByteArray.empty, hasMain := false },
    { name := "B", pkgName := "p", pkgDir := "p", filePath := "p/B.lean", relPath := "B.lean", oleanRel := "B.olean", imports := #["A"], srcBytes := ByteArray.empty, hasMain := false }
  ]
  match buildDagFromMods okMods with
  | .error e => errs := errs.push s!"valid DAG rejected: {e}"
  | .ok d =>
    if d.topoOrder != #[0, 1] then
      errs := errs.push s!"topoOrder mismatch: {d.topoOrder.toList}"
  let scanBad := scanSource "def x := sorry\n"
  if scanBad.findings.isEmpty then
    errs := errs.push "lexer failed to detect forbidden token"
  let scanLate := scanSource "def a := { b := 1 }\ndef x := sorry\n"
  if scanLate.findings.isEmpty then
    errs := errs.push "lexer stopped at the first closing brace"
  let scanOk := scanSource "def s := \"sorry\"\n"
  if !scanOk.findings.isEmpty then
    errs := errs.push "lexer false positive inside string literal"
  return errs

end Martel.BuildCheck
