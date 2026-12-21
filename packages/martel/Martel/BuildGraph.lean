import Martel.Compat

namespace Martel.BuildGraph

open Martel

structure PkgInfo where
  name : String
  dir : String
  roots : Array String
  primaryRoot : String
  deriving Inhabited

structure ModInfo where
  name : String
  pkgName : String
  pkgDir : String
  filePath : String
  relPath : String
  oleanRel : String
  imports : Array String
  srcBytes : ByteArray
  hasMain : Bool
  deriving Inhabited

structure TargetSpec where
  name : String
  pkgName : String
  entryMods : Array String
  entryFn : String := "main"
  withInits : Bool := false
  isDefault : Bool := true
  deriving Inhabited

structure Workspace where
  rootDir : String
  isWorkspace : Bool
  pkgs : Array PkgInfo
  mods : Array ModInfo
  targets : Array TargetSpec
  axiomScripts : Array (String × String)
  negativeTests : Array (String × String)
  deriving Inhabited

structure ModDag where
  mods : Array ModInfo
  modIndex : HMap String Nat
  localDeps : Array (Array Nat)
  rdeps : Array (Array Nat)
  topoOrder : Array Nat
  waves : Array (Array Nat)
  critHeight : Array Nat
  deriving Inhabited

@[inline] def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if i < bs.size then bs.get! i else 0

@[inline] def isWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

@[inline] def isModNameByte (b : UInt8) : Bool :=
  (b ≥ 65 && b ≤ 90) || (b ≥ 97 && b ≤ 122) || (b ≥ 48 && b ≤ 57) ||
  b == 95 || b == 46 || b == 39

def skipLineCommentGo (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i ≥ bs.size then i
    else if byteAt bs i == 10 then i + 1
    else skipLineCommentGo bs (i + 1) fuel

def skipBlockCommentGo (bs : ByteArray) (i depth : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i ≥ bs.size || depth == 0 then i
    else
      let b0 := byteAt bs i
      let b1 := byteAt bs (i + 1)
      if b0 == 47 && b1 == 45 then
        skipBlockCommentGo bs (i + 2) (depth + 1) fuel
      else if b0 == 45 && b1 == 47 then
        skipBlockCommentGo bs (i + 2) (depth - 1) fuel
      else
        skipBlockCommentGo bs (i + 1) depth fuel

def skipWsAndCommentsGo (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i ≥ bs.size then i
    else
      let b0 := byteAt bs i
      let b1 := byteAt bs (i + 1)
      if isWsByte b0 then
        skipWsAndCommentsGo bs (i + 1) fuel
      else if b0 == 45 && b1 == 45 then
        let j := skipLineCommentGo bs (i + 2) (bs.size - i)
        skipWsAndCommentsGo bs j fuel
      else if b0 == 47 && b1 == 45 then
        let j := skipBlockCommentGo bs (i + 2) 1 (bs.size - i)
        skipWsAndCommentsGo bs j fuel
      else i

def scanTokenEndGo (bs : ByteArray) (i : Nat) : Nat → Nat
  | 0 => i
  | fuel + 1 =>
    if i ≥ bs.size then i
    else if isModNameByte (byteAt bs i) then scanTokenEndGo bs (i + 1) fuel
    else i

def bytesSliceStr (bs : ByteArray) (s e : Nat) : String :=
  match String.fromUTF8? (bs.extract s e) with
  | some str => str
  | none => ""

def parseImportsGo (bs : ByteArray) (i : Nat) (acc : Array String) : Nat → Array String
  | 0 => acc
  | fuel + 1 =>
    let p := skipWsAndCommentsGo bs i (bs.size - i + 1)
    if p ≥ bs.size then acc
    else
      let q := scanTokenEndGo bs p (bs.size - p + 1)
      if q == p then acc
      else
        let tok := bytesSliceStr bs p q
        if tok == "module" || tok == "prelude" then
          parseImportsGo bs q acc fuel
        else if tok == "public" || tok == "private" || tok == "meta" then
          let p2 := skipWsAndCommentsGo bs q (bs.size - q + 1)
          let q2 := scanTokenEndGo bs p2 (bs.size - p2 + 1)
          let tok2 := bytesSliceStr bs p2 q2
          if tok2 == "import" || tok2 == "meta" then
            parseImportsGo bs p2 acc fuel
          else acc
        else if tok == "import" then
          let p2 := skipWsAndCommentsGo bs q (bs.size - q + 1)
          let q2 := scanTokenEndGo bs p2 (bs.size - p2 + 1)
          if q2 == p2 then acc
          else
            let t2 := bytesSliceStr bs p2 q2
            if t2 == "all" then
              let p3 := skipWsAndCommentsGo bs q2 (bs.size - q2 + 1)
              let q3 := scanTokenEndGo bs p3 (bs.size - p3 + 1)
              if q3 == p3 then acc
              else
                let modName := bytesSliceStr bs p3 q3
                parseImportsGo bs q3 (acc.push modName) fuel
            else
              parseImportsGo bs q2 (acc.push t2) fuel
        else acc

def parseImportsBytes (bs : ByteArray) : Array String :=
  parseImportsGo bs 0 #[] (bs.size + 1)

def parseImports (src : String) : Array String :=
  parseImportsBytes src.toUTF8

def matchBytesAt (bs : ByteArray) (off : Nat) (pat : ByteArray) : Bool := Id.run do
  if off + pat.size > bs.size then return false
  for j in [0:pat.size] do
    if bs.get! (off + j) != pat.get! j then
      return false
  return true

def hasTopLevelMainBytes (bs : ByteArray) : Bool := Id.run do
  let pat := "def main".toUTF8
  let n := bs.size
  let mut i : Nat := 0
  let mut atBol : Bool := true
  for _ in [0:n] do
    if i ≥ n then break
    if atBol && matchBytesAt bs i pat then
      let after := byteAt bs (i + pat.size)
      if after == 32 || after == 40 || after == 58 || after == 10 || after == 13 || after == 9 then
        return true
    let b := bs.get! i
    atBol := (b == 10)
    i := i + 1
  return false

def normalizePkgKey (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c != '-' && c != '_' then
      out := out.push c.toLower
  return out

def camelToKebab (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  for i in [0:cs.size] do
    let c := arrGetD cs i ' '
    if c.isUpper then
      if i > 0 then
        let prev := arrGetD cs (i - 1) ' '
        if prev.isLower || prev.isDigit then
          out := out.push '-'
      out := out.push c.toLower
    else if c == '_' || c == '.' then
      out := out.push '-'
    else
      out := out.push c
  return out

def dropLeanExt (s : String) : String :=
  if strEndsWith s ".lean" then
    String.ofList (s.toList.take (s.length - 5))
  else s

def relPathToModName (rel : String) : String :=
  String.intercalate "." ((dropLeanExt rel).splitOn "/")

def modNameToOleanRel (modName : String) : String :=
  String.intercalate "/" (modName.splitOn ".") ++ ".olean"

def topNamespace (modName : String) : String :=
  (modName.splitOn ".").headD modName

def joinPath (a b : String) : String :=
  if strIsEmpty a || a == "." then b
  else if strIsEmpty b then a
  else if strEndsWith a "/" then a ++ b
  else a ++ "/" ++ b

def isDirPath (p : String) : IO Bool := do
  try
    let md ← (System.FilePath.mk p).metadata
    return md.type == .dir
  catch _ =>
    return false

def isFilePath (p : String) : IO Bool := do
  try
    let md ← (System.FilePath.mk p).metadata
    return md.type == .file
  catch _ =>
    return false

def readDirSorted (dir : String) : IO (Array IO.FS.DirEntry) := do
  let entries ← (System.FilePath.mk dir).readDir
  return arrStableSort entries (fun a b => a.fileName < b.fileName)

def skipDirName (name : String) : Bool :=
  strStartsWith name "." || name == "build" || name == "scripts" || name == "tests"

def walkLeanFilesGo (baseDir relPrefix : String) (acc : Array String) : Nat → IO (Array String)
  | 0 => pure acc
  | fuel + 1 => do
    let curDir := if strIsEmpty relPrefix then baseDir else joinPath baseDir relPrefix
    let entries ← readDirSorted curDir
    let mut out := acc
    for e in entries do
      let fn := e.fileName
      let rel := if strIsEmpty relPrefix then fn else relPrefix ++ "/" ++ fn
      let full := joinPath baseDir rel
      if ← isDirPath full then
        unless skipDirName fn do
          out ← walkLeanFilesGo baseDir rel out fuel
      else if strEndsWith fn ".lean" && fn != ".lean" && !(strIsEmpty relPrefix && fn == "lakefile.lean") then
        out := out.push rel
    return out

def walkLeanFiles (pkgDir : String) : IO (Array String) :=
  walkLeanFilesGo pkgDir "" #[] 32

def discoverPkg (pkgName pkgDir : String) : IO (PkgInfo × Array ModInfo × Array (String × String) × Array (String × String)) := do
  let topEntries ← readDirSorted pkgDir
  let mut roots : Array String := #[]
  for e in topEntries do
    let fn := e.fileName
    if strEndsWith fn ".lean" && fn != ".lean" && fn != "lakefile.lean" then
      let full := joinPath pkgDir fn
      if ← isFilePath full then
        roots := roots.push (dropLeanExt fn)
  let pkgKey := normalizePkgKey pkgName
  let mut primaryRoot := arrGetD roots 0 ""
  for r in roots do
    if normalizePkgKey r == pkgKey then
      primaryRoot := r
  let relFiles ← walkLeanFiles pkgDir
  let mut mods : Array ModInfo := Array.mkEmpty relFiles.size
  for rel in relFiles do
    let full := joinPath pkgDir rel
    let bytes ← IO.FS.readBinFile full
    let modName := relPathToModName rel
    let imps := parseImportsBytes bytes
    let hm := hasTopLevelMainBytes bytes
    mods := mods.push {
      name := modName
      pkgName := pkgName
      pkgDir := pkgDir
      filePath := full
      relPath := rel
      oleanRel := modNameToOleanRel modName
      imports := imps
      srcBytes := bytes
      hasMain := hm
    }
  let mut axScripts : Array (String × String) := #[]
  let scriptsDir := joinPath pkgDir "scripts"
  if ← isDirPath scriptsDir then
    let se ← readDirSorted scriptsDir
    for e in se do
      let fn := e.fileName
      if strStartsWith fn "Axioms" && strEndsWith fn ".lean" then
        axScripts := axScripts.push (pkgDir, "scripts/" ++ fn)
  let mut negTests : Array (String × String) := #[]
  let negDir := joinPath pkgDir "tests/negative"
  if ← isDirPath negDir then
    let ne ← readDirSorted negDir
    for e in ne do
      let fn := e.fileName
      if strEndsWith fn ".lean" then
        negTests := negTests.push (pkgDir, "tests/negative/" ++ fn)
  return ({ name := pkgName, dir := pkgDir, roots := roots, primaryRoot := primaryRoot }, mods, axScripts, negTests)

def deriveTargets (pkgs : Array PkgInfo) (mods : Array ModInfo) : Array TargetSpec := Id.run do
  let mut modMap : HMap String ModInfo := HMap.withCap (mods.size * 2)
  for m in mods do
    modMap := modMap.insert m.name m
  let mut out : Array TargetSpec := #[]
  let mut seenNames : HSet String := {}
  for pkg in pkgs do
    let pr := pkg.primaryRoot
    let mainMod := pr ++ ".Main"
    let pureMainMod := pr ++ ".PureMain"
    let mut primaryAssigned : String := ""
    match modMap.get? mainMod with
    | some m =>
      if m.hasMain then
        out := out.push { name := pkg.name, pkgName := pkg.name, entryMods := #[mainMod], withInits := false, isDefault := true }
        seenNames := seenNames.insert pkg.name
        primaryAssigned := mainMod
    | none => pure ()
    if strIsEmpty primaryAssigned then
      match modMap.get? pureMainMod with
      | some m =>
        if m.hasMain then
          out := out.push { name := pkg.name, pkgName := pkg.name, entryMods := #[pureMainMod], withInits := false, isDefault := true }
          seenNames := seenNames.insert pkg.name
          primaryAssigned := pureMainMod
      | none => pure ()
    if pkg.name == "martel" then
      match modMap.get? "MartelExport.IrExport" with
      | some m =>
        if m.hasMain then
          let entryMods :=
            if modMap.contains "MartelKernel" then #["MartelKernel", "MartelExport.IrExport"]
            else #["MartelExport.IrExport"]
          out := out.push { name := "martel-ir-export", pkgName := pkg.name, entryMods := entryMods, withInits := true, isDefault := true }
          seenNames := seenNames.insert "martel-ir-export"
      | none => pure ()
    for m in mods do
      if m.pkgName == pkg.name && m.hasMain && m.name != primaryAssigned && m.name != "MartelExport.IrExport" then
        let tname := camelToKebab m.name
        unless seenNames.contains tname do
          out := out.push { name := tname, pkgName := pkg.name, entryMods := #[m.name], withInits := false, isDefault := false }
          seenNames := seenNames.insert tname
  return out

def discoverWorkspace (rootDir : String) : IO (Except String Workspace) := do
  let pkgsDir := joinPath rootDir "packages"
  if ← isDirPath pkgsDir then
    let entries ← readDirSorted pkgsDir
    let mut pkgs : Array PkgInfo := #[]
    let mut mods : Array ModInfo := #[]
    let mut axScripts : Array (String × String) := #[]
    let mut negTests : Array (String × String) := #[]
    for e in entries do
      let fn := e.fileName
      let pdir := joinPath pkgsDir fn
      if !(strStartsWith fn ".") && (← isDirPath pdir) then
        let (pi, ms, ax, nt) ← discoverPkg fn pdir
        if !ms.isEmpty then
          pkgs := pkgs.push pi
          mods := mods ++ ms
          axScripts := axScripts ++ ax
          negTests := negTests ++ nt
    if pkgs.isEmpty then
      return .error s!"no packages discovered under {pkgsDir}"
    let targets := deriveTargets pkgs mods
    return .ok {
      rootDir := rootDir
      isWorkspace := true
      pkgs := pkgs
      mods := mods
      targets := targets
      axiomScripts := axScripts
      negativeTests := negTests
    }
  else
    let baseName := ((rootDir.splitOn "/").filter (fun s => !strIsEmpty s)).getLastD "pkg"
    let (pi, ms, ax, nt) ← discoverPkg baseName rootDir
    if ms.isEmpty then
      return .error s!"no Lean modules discovered under {rootDir}"
    let targets := deriveTargets #[pi] ms
    return .ok {
      rootDir := rootDir
      isWorkspace := false
      pkgs := #[pi]
      mods := ms
      targets := targets
      axiomScripts := ax
      negativeTests := nt
    }

def allowedTopImports (pkg : PkgInfo) : Array String := Id.run do
  let mut out := pkg.roots
  out := out.push "Init"
  out := out.push "Std"
  out := out.push "Lake"
  if pkg.name == "martel" then
    out := out.push "Lean"
  return out

def arrContainsStr (a : Array String) (x : String) : Bool := Id.run do
  for v in a do
    if v == x then return true
  return false

def extractToolchainVersion (tc : String) : String :=
  let s := tc.trimAscii.toString
  match s.splitOn ":v" with
  | [_, ver] => ver
  | _ =>
    match s.splitOn ":" with
    | [_, ver] => ver
    | _ => s

def checkBoundaries (ws : Workspace) (leanShortVersion : String) : IO (Array String) := do
  let mut errs : Array String := #[]
  let rootTcPath := joinPath ws.rootDir "lean-toolchain"
  if ← isFilePath rootTcPath then
    let rootTc ← IO.FS.readFile rootTcPath
    let expectedVer := extractToolchainVersion rootTc
    if !strIsEmpty leanShortVersion && !strIsEmpty expectedVer && expectedVer != leanShortVersion then
      errs := errs.push s!"lean-toolchain mismatch: file specifies {expectedVer}, active lean is {leanShortVersion}"
    if ws.isWorkspace then
      for pkg in ws.pkgs do
        let pkgTcPath := joinPath pkg.dir "lean-toolchain"
        if ← isFilePath pkgTcPath then
          let pkgTc ← IO.FS.readFile pkgTcPath
          if pkgTc != rootTc then
            errs := errs.push s!"lean-toolchain mismatch in {pkgTcPath}: expected '{rootTc.trimAscii}', found '{pkgTc.trimAscii}'"
        else
          errs := errs.push s!"missing lean-toolchain in {pkg.dir}"
  let mut pkgMap : HMap String PkgInfo := HMap.withCap (ws.pkgs.size * 2)
  for pkg in ws.pkgs do
    pkgMap := pkgMap.insert pkg.name pkg
  for m in ws.mods do
    match pkgMap.get? m.pkgName with
    | none => errs := errs.push s!"internal error: unknown package {m.pkgName} for {m.filePath}"
    | some pkg =>
      let allowed := allowedTopImports pkg
      for imp in m.imports do
        let top := topNamespace imp
        unless arrContainsStr allowed top do
          errs := errs.push s!"package boundary violation in {m.filePath}: forbidden import {imp} (package '{pkg.name}' allows only {allowed.toList})"
  return errs

def buildDagFromMods (mods : Array ModInfo) : Except String ModDag := Id.run do
  let n := mods.size
  let mut modIndex : HMap String Nat := HMap.withCap (n * 2 + 8)
  for i in [0:n] do
    let m := arrGetD mods i default
    if modIndex.contains m.name then
      return .error s!"duplicate module name: {m.name}"
    modIndex := modIndex.insert m.name i
  let mut localDeps : Array (Array Nat) := arrReplicate n #[]
  let mut rdeps : Array (Array Nat) := arrReplicate n #[]
  let mut inDeg : Array Nat := arrReplicate n 0
  for i in [0:n] do
    let m := arrGetD mods i default
    let mut deps : Array Nat := #[]
    let mut seen : HSet Nat := {}
    for imp in m.imports do
      match modIndex.get? imp with
      | some depIdx =>
        if depIdx == i then
          return .error s!"self-import cycle in module {m.name}"
        unless seen.contains depIdx do
          seen := seen.insert depIdx
          deps := deps.push depIdx
          rdeps := arrModify rdeps depIdx (fun a => a.push i)
      | none => pure ()
    localDeps := arrSet localDeps i deps
    inDeg := arrSet inDeg i deps.size
  let mut waves : Array (Array Nat) := #[]
  let mut topoOrder : Array Nat := Array.mkEmpty n
  let mut curWave : Array Nat := #[]
  for i in [0:n] do
    if arrGetD inDeg i 0 == 0 then
      curWave := curWave.push i
  for _ in [0:n + 1] do
    if curWave.isEmpty then break
    let sortedWave := arrStableSort curWave (fun a b => (arrGetD mods a default).name < (arrGetD mods b default).name)
    waves := waves.push sortedWave
    let mut nextWave : Array Nat := #[]
    for u in sortedWave do
      topoOrder := topoOrder.push u
      for v in arrGetD rdeps u #[] do
        let d := arrGetD inDeg v 0
        if d > 0 then
          let d' := d - 1
          inDeg := arrSet inDeg v d'
          if d' == 0 then
            nextWave := nextWave.push v
    curWave := nextWave
  if topoOrder.size != n then
    let mut stuck : Array String := #[]
    for i in [0:n] do
      if arrGetD inDeg i 0 > 0 then
        stuck := stuck.push (arrGetD mods i default).name
    return .error s!"import cycle detected involving modules: {String.intercalate ", " stuck.toList}"
  let mut critHeight : Array Nat := arrReplicate n 0
  for k in [0:n] do
    let u := arrGetD topoOrder (n - 1 - k) 0
    let mut maxChild : Nat := 0
    for v in arrGetD rdeps u #[] do
      let ch := arrGetD critHeight v 0
      if ch > maxChild then maxChild := ch
    let ownWeight := (arrGetD mods u default).srcBytes.size + 1024
    critHeight := arrSet critHeight u (maxChild + ownWeight)
  return .ok {
    mods := mods
    modIndex := modIndex
    localDeps := localDeps
    rdeps := rdeps
    topoOrder := topoOrder
    waves := waves
    critHeight := critHeight
  }

def buildDag (ws : Workspace) : Except String ModDag :=
  buildDagFromMods ws.mods

def transitiveClosure (dag : ModDag) (roots : Array Nat) : Array Bool := Id.run do
  let n := dag.mods.size
  let mut needed : Array Bool := arrReplicate n false
  let mut queue : Array Nat := #[]
  for r in roots do
    if r < n && !(arrGetD needed r false) then
      needed := arrSet needed r true
      queue := queue.push r
  let mut qi : Nat := 0
  for _ in [0:n * 2 + 1] do
    if qi ≥ queue.size then break
    let u := arrGetD queue qi 0
    qi := qi + 1
    for d in arrGetD dag.localDeps u #[] do
      if d < n && !(arrGetD needed d false) then
        needed := arrSet needed d true
        queue := queue.push d
  return needed

end Martel.BuildGraph
