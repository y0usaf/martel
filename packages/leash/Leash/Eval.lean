import Leash.Path
import Leash.Patch
import Leash.State
import Leash.Parser
import Leash.ShellAst
import Leash.ShellParse
import Leash.ShellGlob
import Leash.ShellArith
import Leash.ShellBrace
import Leash.ShellRegex
import Leash.FastScan
import Leash.Sys
import Leash.Proven

namespace Leash.Eval

open Leash.Path
open Leash.Patch
open Leash.State
open Leash.Parser
open Leash.ShellAst
open Leash.ShellParse
open Leash.Bytes
open Leash.Sys
open Leash.ShellArith (tagged tagSubscript)

inductive Flow where
  | none
  | ret (code : Int)
  | brk (n : Nat)
  | cont (n : Nat)
  | exit (code : Int)
  deriving BEq

structure EvalResult where
  ok : Bool
  exitCode : Int
  stdout : String
  stderr : String
  mixed : List (FileRules.Stream × String) := []
  shouldExit : Bool := false
  didReset : Bool := false
  flow : Flow := .none
  codes : List Int := []

abbrev Failed := ReplState × String

def okRes (out : String := "") : EvalResult :=
  { ok := true, exitCode := 0, stdout := out, stderr := "" }

def untagged (e : String) : String :=
  if tagged e then (e.drop 1).toString else e

def prefixError (what e : String) : String :=
  if tagged e then e else s!"{what}: {e}"

def tagExpansion (e : String) : String :=
  if tagged e then e else "\x03" ++ e

def errRes (err0 : String) (code : Int := 1) : EvalResult :=
  let err := untagged err0
  let msg := if err.isEmpty || err.endsWith "\n" then err else err ++ "\n"
  { ok := false, exitCode := code, stdout := "", stderr := msg }

def sortStrings (xs : List String) : List String :=
  (xs.toArray.qsort (fun a b => a < b)).toList

def leftMark : String := "\x1eleft "

def leftCode : IO.Error → Option Int
  | .userError m => if m.startsWith leftMark then (m.drop leftMark.length).toString.toInt? else none
  | _ => none

def containsSubstr (hay needle : String) : Bool :=
  if needle.isEmpty then true
  else
    let rec go : List Char → List Char → Bool
      | _, [] => true
      | [], _ :: _ => false
      | h :: hs, n :: ns =>
        let rec pref : List Char → List Char → Bool
          | _, [] => true
          | [], _ :: _ => false
          | a :: as', b :: bs' => a == b && pref as' bs'
        pref (h :: hs) (n :: ns) || go hs (n :: ns)
    go hay.toList needle.toList

def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

def globMatchChars : List Char → List Char → Bool
  | [], [] => true
  | '*' :: ps, [] => globMatchChars ps []
  | '*' :: ps, t :: ts => globMatchChars ps (t :: ts) || globMatchChars ('*' :: ps) ts
  | '?' :: ps, _ :: ts => globMatchChars ps ts
  | p :: ps, t :: ts => p == t && globMatchChars ps ts
  | _, _ => false

def matchPattern (name pat : String) : Bool :=
  if pat.toList.any (fun c => c == '*' || c == '?') then
    globMatchChars pat.toList name.toList
  else
    containsSubstr name pat

def parseRange (spec : String) (totalLines : Nat) : Except String (Nat × Nat) :=
  match spec.splitOn "-" with
  | [single] =>
    match single.toNat? with
    | some n =>
      if n == 0 then .error "line numbers start at 1"
      else .ok (n, n)
    | none => .error s!"invalid range: {spec}"
  | [a, b] =>
    let startRes : Except String Nat :=
      if a.isEmpty then .ok 1
      else match a.toNat? with
        | some n => if n == 0 then .error "line numbers start at 1" else .ok n
        | none => .error s!"invalid range: {spec}"
    let endRes : Except String Nat :=
      if b.isEmpty then .ok totalLines
      else match b.toNat? with
        | some n => .ok n
        | none => .error s!"invalid range: {spec}"
    match startRes, endRes with
    | .ok s, .ok e =>
      if s > e && totalLines > 0 then .error s!"invalid range: {spec}"
      else .ok (s, e)
    | .error e, _ => .error e
    | _, .error e => .error e
  | _ => .error s!"invalid range: {spec}"

def splitLinesExact (content : String) : List String :=
  if content.isEmpty then []
  else
    let parts := content.splitOn "\n"
    if content.endsWith "\n" then
      parts.dropLast
    else
      parts

def maxPathDepth : Nat := 4096

def checkExistingSymlinkInside (root target : String) : IO Bool := do
  let rec walkParent (p : System.FilePath) (fuel : Nat) : IO Bool := do
    match fuel with
    | 0 => pure false
    | f + 1 =>
      match p.parent with
      | none =>
        match checkSandboxTarget root "/" with
        | .ok _ => pure true
        | .error _ => pure false
      | some par =>
        try
          let real ← IO.FS.realPath par
          match checkSandboxTarget root real.toString with
          | .ok _ => pure true
          | .error _ => pure false
        catch _ =>
          let isSym ←
            try
              let m ← par.symlinkMetadata
              pure (m.type == .symlink)
            catch _ => pure false
          if isSym then pure false
          else if par.toString == p.toString then pure false
          else walkParent par f
  try
    let real ← IO.FS.realPath target
    match checkSandboxTarget root real.toString with
    | .ok _ => pure true
    | .error _ => pure false
  catch _ =>
    let isSym ←
      try
        let m ← (System.FilePath.mk target).symlinkMetadata
        pure (m.type == .symlink)
      catch _ => pure false
    if isSym then pure false
    else walkParent (System.FilePath.mk target) maxPathDepth

def resolveSandboxPath (s : ReplState) (path : String) : IO (Except String String) := do
  if hasNul path then
    return .error "path contains NUL byte"
  match s.sandboxRoot with
  | none =>
    return .ok path
  | some root =>
    match resolveInsideRoot root s.cwd path with
    | none =>
      return .error s!"sandbox violation: '{path}' resolves outside '{root}'"
    | some full =>
      match checkSandboxTarget root full with
      | .error e => return .error e
      | .ok norm =>
        let symOk ← checkExistingSymlinkInside root norm
        if symOk then
          return .ok norm
        else
          return .error s!"sandbox violation: '{path}' escapes '{root}' via symlink"

def resolveWritePath (s : ReplState) (path : String) : IO (Except String String) :=
  resolveSandboxPath s path

def ensureParentDir (fp : System.FilePath) : IO Unit := do
  match fp.parent with
  | some par =>
    if !(← par.pathExists) then
      IO.FS.createDirAll par
  | none => pure ()

def writeFileWithMode (full content : String) (append : Bool) : IO Unit := do
  let fp := System.FilePath.mk full
  ensureParentDir fp
  if append then
    let h ← IO.FS.Handle.mk fp .append
    h.putStr content
    h.flush
  else
    IO.FS.writeFile fp content

def workDir (s : ReplState) : String :=
  if s.sandboxRoot.isSome then s.cwd else "."

def spawnDir (s : ReplState) : Option System.FilePath :=
  s.sandboxRoot.map fun _ => System.FilePath.mk s.cwd

def lostDirText : String :=
  "error retrieving current directory: getcwd: cannot access parent directories: No such file or directory\n"

def enterDir (s : ReplState) (raw : String) : IO (Option (String × String)) := do
  let logical := resolvePath s.cwd raw
  let anchored ←
    if s.sandboxRoot.isSome || isAbs raw then pure true
    else if isAbs s.cwd then pathReachable s.cwd
    else pure false
  if anchored then
    if ← chdir logical then return some (logical, "")
  if s.sandboxRoot.isSome then return none
  if !(← chdir raw) then return none
  match ← getcwd with
  | some real => return some (real, "")
  | none =>
    let text := if isAbs raw || !isAbs s.cwd then raw else s.cwd ++ "/" ++ raw
    return some (text, "cd: " ++ lostDirText)

def evalCd (s : ReplState) (target : Option String) : IO (ReplState × EvalResult) := do
  let raw :=
    match target with
    | some "-" => (getEnvVar s "OLDPWD").getD s.cwd
    | some d => d
    | none => (getEnvVar s "HOME").getD s.initCwd
  match ← resolveSandboxPath s raw with
  | .error e => return (s, errRes s!"cd: {e}")
  | .ok path =>
    match ← enterDir s raw with
    | some (full, warning) =>
      let s' := setEnvVar (setEnvVar { s with cwd := full } "OLDPWD" s.cwd) "PWD" full
      return (s', { okRes with stderr := warning })
    | none =>
      let fp := System.FilePath.mk path
      if !(← fp.pathExists) then
        return (s, errRes s!"cd: {raw}: No such file or directory")
      if !(← fp.isDir) then
        return (s, errRes s!"cd: {raw}: Not a directory")
      return (s, errRes s!"cd: {raw}: Permission denied")
where
  physical (args : List String) : Bool := ((args.flatMap (·.toList)).reverse.find? (fun c => c == 'P' || c == 'L')) == some 'P'
  shown (s : ReplState) (args : List String) : IO (ReplState × EvalResult) := do
    let flags := args.takeWhile (fun a => a.startsWith "-" && a.length > 1 && a != "--")
    if let some bad := flags.find? (fun a => a.toList.any (!"-LP".toList.contains ·)) then
      return (s, errRes s!"pwd: {bad}: invalid option\npwd: usage: pwd [-LP]" 2)
    if s.cwd == "." then return (s, errRes ("pwd: " ++ lostDirText))
    let dir ← if physical flags then (try pure (← IO.FS.realPath s.cwd).toString catch _ => pure s.cwd) else pure s.cwd
    pure (s, okRes (dir ++ "\n"))
  flagged (s : ReplState) (args : List String) : IO (ReplState × EvalResult) := do
    let flags := args.takeWhile (fun a => a.startsWith "-" && a.length > 1 && a != "--")
    if let some bad := flags.find? (fun a => a.toList.any (!"-LPe".toList.contains ·)) then
      return (s, errRes s!"cd: {bad}: invalid option\ncd: usage: cd [-L|[-P [-e]]] [dir]" 2)
    let rest := args.drop flags.length
    match if rest.head? == some "--" then rest.drop 1 else rest with
    | _ :: _ :: _ => pure (s, errRes "cd: too many arguments" 2)
    | [""] => pure (s, errRes "cd: null directory")
    | [] =>
      if (getShellVar s "HOME").isNone && s.sandboxRoot.isNone then pure (s, errRes "cd: HOME not set") else go s flags none
    | ["-"] =>
      if (getShellVar s "OLDPWD").isNone then return (s, errRes "cd: OLDPWD not set")
      let (s1, r) ← go s flags (some "-")
      pure (s1, if r.ok then { r with stdout := s1.cwd ++ "\n" } else r)
    | [dir] =>
      let first := (dir.splitOn "/").headD ""
      if !first.isEmpty && first != "." && first != ".." && s.sandboxRoot.isNone then
        for base in ((getShellVar s "CDPATH").getD "").splitOn ":" do
          if !base.isEmpty && base != "." then
            let there := base ++ "/" ++ dir
            if ← (try (System.FilePath.mk (resolvePath s.cwd there)).isDir catch _ => pure false) then
              let (s1, r) ← go s flags (some there)
              return (s1, if r.ok then { r with stdout := s1.cwd ++ "\n" } else r)
      go s flags (some dir)
  go (s : ReplState) (flags : List String) (target : Option String) : IO (ReplState × EvalResult) := do
    if !physical flags then return ← evalCd s target
    let raw := match target with
      | some "-" => (getShellVar s "OLDPWD").getD s.cwd
      | some d => d
      | none => (getShellVar s "HOME").getD s.initCwd
    let real ← try pure (← IO.FS.realPath (if isAbs raw then raw else s.cwd ++ "/" ++ raw)).toString catch _ => pure raw
    evalCd s (some real)

def resetShell (s : ReplState) : IO ReplState := do
  let fresh := { resetState s with vars := [("IFS", " \t\n")] }
  let _ ← Posix.syscall6 95 (USize.ofNat fresh.umask) 0 0 0 0 0
  pure (if ← chdir fresh.cwd then fresh else { fresh with cwd := s.cwd })

def ioErrorText : IO.Error → String
  | .noFileOrDirectory .. => "No such file or directory"
  | .alreadyExists .. => "cannot overwrite existing file"
  | .permissionDenied _ _ text => text.capitalize
  | .inappropriateType _ 20 _ => "Not a directory"
  | .inappropriateType .. => "Is a directory"
  | .hardwareFault .. => "Input/output error"
  | .resourceVanished _ text | .resourceExhausted _ _ text | .invalidArgument _ _ text | .otherError _ text => text.capitalize
  | e => toString e

def tildeDir (s : ReplState) (d : String) : String :=
  match getEnvVar s "HOME" with
  | some h => if !h.isEmpty && (d == h || d.startsWith (h ++ "/")) then "~" ++ (d.drop h.length).toString else d
  | none => d

def pushPopTo (s : ReplState) (cmd d : String) (rest : List String) : IO (ReplState × EvalResult) := do
  let (s1, r) ← evalCd s (some d)
  if r.exitCode != 0 then
    return (s1, { r with stderr := cmd ++ (r.stderr.drop 2).toString })
  let s2 := { s1 with x.dirStack := rest }
  pure (s2, okRes (String.intercalate " " ((s2.cwd :: rest).map (tildeDir s2)) ++ "\n"))

def evalPushPop (s : ReplState) (cmd : String) (args : List String) : IO (ReplState × EvalResult) := do
  let all := (s.cwd :: s.x.dirStack).map (tildeDir s)
  let go := pushPopTo s cmd
  match cmd, args, s.x.dirStack with
  | "pushd", [], [] => pure (s, errRes "pushd: no other directory")
  | "pushd", [], d :: rest => go d (s.cwd :: rest)
  | "pushd", [d], ds => go d (s.cwd :: ds)
  | "popd", [], [] => pure (s, errRes "popd: directory stack empty")
  | "popd", [], d :: rest => go d rest
  | "dirs", [], _ => pure (s, okRes (String.intercalate " " all ++ "\n"))
  | "dirs", ["-c"], _ => pure ({ s with x.dirStack := [] }, okRes)
  | "dirs", ["-p"], _ => pure (s, okRes (String.join (all.map (· ++ "\n"))))
  | "dirs", ["-v"], _ => pure (s, okRes (String.join ((List.range all.length).zip all |>.map (fun (i, d) =>
      (if i < 10 then " " else "") ++ toString i ++ "  " ++ d ++ "\n"))))
  | _, _, _ => pure (s, errRes s!"{cmd}: usage: {cmd} [dir]" 2)

def evalRead (s : ReplState) (path : String) (range : Option String) : IO (ReplState × EvalResult) := do
  match ← resolveSandboxPath s path with
  | .error e => return (s, errRes s!"read: {e}")
  | .ok full =>
    try
      let content ← IO.FS.readFile full
      match range with
      | none => return (s, okRes content)
      | some r =>
        let lines := splitLinesExact content
        match parseRange r lines.length with
        | .error e => return (s, errRes s!"read: {e}")
        | .ok (startL, endL) =>
          if lines.isEmpty || startL > lines.length then
            return (s, okRes "")
          let clampedEnd := min endL lines.length
          let count := clampedEnd - startL + 1
          let slice := (lines.drop (startL - 1)).take count
          let out := unlines slice
          return (s, okRes out)
    catch e =>
      return (s, errRes s!"read: {path}: {e}")

def evalWrite (s : ReplState) (path content : String) : IO (ReplState × EvalResult) := do
  match ← resolveWritePath s path with
  | .error e => return (s, errRes s!"write: {e}")
  | .ok full =>
    try
      writeFileWithMode full content false
      return (s, okRes)
    catch e =>
      return (s, errRes s!"write: {path}: {e}")

def evalPatch (s : ReplState) (path oldStr newStr : String) : IO (ReplState × EvalResult) := do
  match ← resolveWritePath s path with
  | .error e => return (s, errRes s!"patch: {e}")
  | .ok full =>
    try
      let content ← IO.FS.readFile full
      match applyPatch content oldStr newStr with
      | .error e => return (s, errRes s!"patch: {path}: {e}")
      | .ok updated =>
        IO.FS.writeFile full updated
        return (s, okRes)
    catch e =>
      return (s, errRes s!"patch: {path}: {e}")

def evalLs (s : ReplState) (dir : Option String) : IO (ReplState × EvalResult) := do
  let raw := dir.getD "."
  match ← resolveSandboxPath s raw with
  | .error e => return (s, errRes s!"ls: {e}")
  | .ok full =>
    try
      let entries ← System.FilePath.readDir (System.FilePath.mk full)
      let mut names : List String := []
      for entry in entries do
        let isD ←
          try entry.path.isDir
          catch _ => pure false
        let label := if isD then entry.fileName ++ "/" else entry.fileName
        names := label :: names
      let sorted := sortStrings names
      let out := unlines sorted
      return (s, okRes out)
    catch e =>
      return (s, errRes s!"ls: {raw}: {e}")

def walkFilesFuel (fuel : Nat) (dir : System.FilePath) (includeDirs : Bool)
    (sandboxRoot : Option String := none) : IO (List String) := do
  match fuel with
  | 0 => pure []
  | f + 1 =>
    let mut acc : List String := []
    let entries ←
      try
        dir.readDir
      catch _ =>
        pure #[]
    let sorted := (entries.toList.toArray.qsort (fun a b => a.fileName < b.fileName)).toList
    for entry in sorted do
      let entryOk ←
        match sandboxRoot with
        | none => pure true
        | some root => checkExistingSymlinkInside root entry.path.toString
      if entryOk then
        let isD ←
          try entry.path.isDir
          catch _ => pure false
        if isD then
          if includeDirs then
            acc := entry.path.toString :: acc
          let sub ← walkFilesFuel f entry.path includeDirs sandboxRoot
          acc := sub.reverse ++ acc
        else
          acc := entry.path.toString :: acc
    pure acc.reverse

def walkFiles (dir : System.FilePath) (includeDirs : Bool)
    (sandboxRoot : Option String := none) : IO (List String) :=
  walkFilesFuel maxPathDepth dir includeDirs sandboxRoot

def relPath (base full : String) : String :=
  if full == base then "."
  else
    let pref := if base.endsWith "/" then base else base ++ "/"
    if full.startsWith pref then
      (full.drop pref.length).toString
    else
      full

def evalFind (s : ReplState) (dir : Option String) (pat : Option String) : IO (ReplState × EvalResult) := do
  let raw := dir.getD "."
  match ← resolveSandboxPath s raw with
  | .error e => return (s, errRes s!"find: {e}")
  | .ok full =>
    let fp := System.FilePath.mk full
    if !(← fp.pathExists) then
      return (s, errRes s!"find: {raw}: No such file or directory")
    let all ← walkFiles fp true s.sandboxRoot
    let filtered := all.filter (fun p =>
      match pat with
      | none => true
      | some m =>
        let name := (System.FilePath.mk p).fileName.getD p
        matchPattern name m || matchPattern (relPath full p) m)
    let display :=
      match dir with
      | none => filtered.map (relPath full)
      | some "." => filtered.map (relPath full)
      | some _ => filtered.map (resolvePath s.cwd)
    let sorted := sortStrings display
    let out := unlines sorted
    return (s, okRes out)

def grepContent (ci lineNum countOnly : Bool) (pat displayPath content : String) : List String × Nat :=
  let needle := if ci then toLowerStr pat else pat
  let lines := splitLinesExact content
  let rec go (idx count : Nat) (hits : List String) : List String → List String × Nat
    | [] => (hits.reverse, count)
    | line :: rest =>
      let hay := if ci then toLowerStr line else line
      if containsSubstr hay needle then
        let hits' :=
          if countOnly then hits
          else
            let outLine :=
              if lineNum then
                if displayPath.isEmpty then s!"{idx}:{line}" else s!"{displayPath}:{idx}:{line}"
              else
                if displayPath.isEmpty then line else s!"{displayPath}:{line}"
            outLine :: hits
        go (idx + 1) (count + 1) hits' rest
      else
        go (idx + 1) count hits rest
  go 1 0 [] lines

def grepFile (ci lineNum countOnly : Bool) (pat displayPath fullPath : String) : IO (List String × Nat) := do
  let content ←
    try IO.FS.readFile fullPath
    catch _ => return ([], 0)
  pure (grepContent ci lineNum countOnly pat displayPath content)

def evalGrep (s : ReplState) (ci lineNum countOnly : Bool) (pat : String) (path : Option String)
    (stdinOpt : Option String) : IO (ReplState × EvalResult) := do
  match path, stdinOpt with
  | none, some data =>
    if (← Proven.apart []).val.isNone then return (s, errRes "grep: (standard input): input file is also the output" 2)
    let (lines, cnt) := grepContent ci lineNum countOnly pat "" data
    if countOnly then
      return (s, { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := s!"{cnt}\n", stderr := "" })
    else
      let out := unlines lines
      return (s, { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := out, stderr := "" })
  | _, _ =>
    let raw := path.getD "."
    match ← resolveSandboxPath s raw with
    | .error e => return (s, errRes s!"grep: {e}")
    | .ok full =>
      let fp := System.FilePath.mk full
      if !(← fp.pathExists) then
        return (s, errRes s!"grep: {raw}: No such file or directory")
      let isD ← fp.isDir
      if !isD then
        if (← Proven.apart [full] (checkStdin := false)).val.isNone then return (s, errRes s!"grep: {raw}: can't be read, or is also the output" 2)
        let (lines, cnt) ← grepFile ci lineNum countOnly pat "" full
        if countOnly then
          return (s, { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := s!"{cnt}\n", stderr := "" })
        else
          let out := unlines lines
          return (s, { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := out, stderr := "" })
      else
        let files ← walkFiles fp false s.sandboxRoot
        let mut outLines : List String := []
        let mut totalMatches : Nat := 0
        for f in sortStrings files do
          if (← Proven.apart [f] (checkStdin := false)).val.isNone then continue
          let disp := relPath full f
          let (lines, cnt) ← grepFile ci lineNum countOnly pat disp f
          totalMatches := totalMatches + cnt
          if countOnly then
            if cnt > 0 then
              outLines := s!"{disp}:{cnt}" :: outLines
          else
            outLines := lines.reverse ++ outLines
        let out := unlines outLines.reverse
        return (s, { ok := totalMatches > 0, exitCode := if totalMatches > 0 then 0 else 1, stdout := out, stderr := "" })

def fileTypeStr : IO.FS.FileType → String
  | .file => "file"
  | .dir => "dir"
  | .symlink => "symlink"
  | .other => "other"

def evalStat (s : ReplState) (path : String) : IO (ReplState × EvalResult) := do
  match ← resolveSandboxPath s path with
  | .error e => return (s, errRes s!"stat: {e}")
  | .ok full =>
    let fp := System.FilePath.mk full
    try
      let meta_ ← fp.metadata
      let lines := [
        s!"path={resolvePath s.cwd path}",
        s!"type={fileTypeStr meta_.type}",
        s!"size={meta_.byteSize}",
        s!"links={meta_.numLinks}"
      ]
      return (s, okRes (String.intercalate "\n" lines ++ "\n"))
    catch e =>
      return (s, errRes s!"stat: {path}: {e}")

def readFirstLineOrDefault (path fallback : String) : IO String := do
  try
    let txt ← IO.FS.readFile path
    let clean := txt.trimAscii.toString
    match clean.splitOn "\n" with
    | hd :: _ => if hd.isEmpty then pure fallback else pure hd
    | [] => pure fallback
  catch _ =>
    pure fallback

def detectHostGen : IO String := do
  if let some root ← IO.getEnv "LEASH_BOOTED_ROOT" then
    if !root.isEmpty then
      try
        let rp ← IO.FS.realPath root
        match rp.fileName with
        | some name =>
          if !name.isEmpty && name != "booted" then return name
        | none => pure ()
      catch _ =>
        pure ()
  readFirstLineOrDefault "/etc/leanos-gen" "host"

def evalGen (s : ReplState) : IO (ReplState × EvalResult) := do
  let gen ← detectHostGen
  let hostname ← readFirstLineOrDefault "/etc/hostname" "unknown"
  let kernel ← readFirstLineOrDefault "/proc/version" "unknown"
  let lines := [
    s!"gen={gen}",
    s!"hostname={hostname}",
    s!"kernel={kernel}"
  ]
  return (s, okRes (String.intercalate "\n" lines ++ "\n"))

def evalTheme (s : ReplState) (args : List String) : ReplState × EvalResult :=
  match args with
  | [] =>
    let name := if s.themeDark then "dark" else "light"
    (s, okRes (name ++ "\n"))
  | ["dark"] =>
    (setThemeDark s true, okRes "dark\n")
  | ["light"] =>
    (setThemeDark s false, okRes "light\n")
  | ["toggle"] =>
    let next := !s.themeDark
    let name := if next then "dark" else "light"
    (setThemeDark s next, okRes (name ++ "\n"))
  | _ =>
    (s, errRes "theme: usage: theme [dark|light|toggle]")

inductive ExprTok where
  | num (n : Int)
  | plus
  | minus
  | star
  | slash
  | mod
  | lparen
  | rparen

def takeDigits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if c.isDigit then
      let (ds, tl) := takeDigits rest
      (c :: ds, tl)
    else
      ([], c :: rest)

def lexExprFuel (fuel : Nat) (cs : List Char) (acc : List ExprTok) : Except String (List ExprTok) :=
  match fuel with
  | 0 => .error "expression too long"
  | f + 1 =>
    match cs with
    | [] => .ok acc.reverse
    | ' ' :: rest => lexExprFuel f rest acc
    | '\t' :: rest => lexExprFuel f rest acc
    | '\n' :: rest => lexExprFuel f rest acc
    | '\r' :: rest => lexExprFuel f rest acc
    | '+' :: rest => lexExprFuel f rest (.plus :: acc)
    | '-' :: rest => lexExprFuel f rest (.minus :: acc)
    | '*' :: rest => lexExprFuel f rest (.star :: acc)
    | '/' :: rest => lexExprFuel f rest (.slash :: acc)
    | '%' :: rest => lexExprFuel f rest (.mod :: acc)
    | '(' :: rest => lexExprFuel f rest (.lparen :: acc)
    | ')' :: rest => lexExprFuel f rest (.rparen :: acc)
    | c :: rest =>
      if c.isDigit then
        let (ds, tl) := takeDigits rest
        let numStr := String.ofList (c :: ds)
        match numStr.toNat? with
        | some n => lexExprFuel f tl (.num (Int.ofNat n) :: acc)
        | none => .error s!"invalid integer: {numStr}"
      else
        .error s!"unexpected character: '{c}'"

mutual
def partHasCmdSub : SPart → Bool
  | .cmdSub _ => true
  | .procSubIn _ => true
  | .procSubOut _ => true
  | .dq ps => partsHaveCmdSub ps
  | .arith ps => partsHaveCmdSub ps
  | .param _ _ ps => partsHaveCmdSub ps
  | .arrElem _ idx _ arg => partsHaveCmdSub idx || partsHaveCmdSub arg
  | .arrLen _ idx => partsHaveCmdSub idx
  | .arrKeys _ _ => false
  | .through p => partHasCmdSub p
  | .each target _ arg rep => partHasCmdSub target || partsHaveCmdSub arg || partsHaveCmdSub rep
  | .substr _ spec => partsHaveCmdSub spec
  | _ => false

def partsHaveCmdSub : List SPart → Bool
  | [] => false
  | p :: rest => partHasCmdSub p || partsHaveCmdSub rest
end

def wordHasCmdSub (w : SWord) : Bool :=
  partsHaveCmdSub w

mutual
def parseExprAdd (fuel : Nat) (ts : List ExprTok) : Except String (Int × List ExprTok) :=
  match fuel with
  | 0 => .error "expression nesting limit"
  | f + 1 =>
    match parseExprMul f ts with
    | .error e => .error e
    | .ok (lhs, rest) => parseExprAddTail f lhs rest

def parseExprAddTail (fuel : Nat) (acc : Int) (ts : List ExprTok) : Except String (Int × List ExprTok) :=
  match fuel with
  | 0 => .error "expression nesting limit"
  | f + 1 =>
    match ts with
    | .plus :: rest =>
      match parseExprMul f rest with
      | .error e => .error e
      | .ok (rhs, rest2) => parseExprAddTail f (acc + rhs) rest2
    | .minus :: rest =>
      match parseExprMul f rest with
      | .error e => .error e
      | .ok (rhs, rest2) => parseExprAddTail f (acc - rhs) rest2
    | _ => .ok (acc, ts)

def parseExprMul (fuel : Nat) (ts : List ExprTok) : Except String (Int × List ExprTok) :=
  match fuel with
  | 0 => .error "expression nesting limit"
  | f + 1 =>
    match parseExprUnary f ts with
    | .error e => .error e
    | .ok (lhs, rest) => parseExprMulTail f lhs rest

def parseExprMulTail (fuel : Nat) (acc : Int) (ts : List ExprTok) : Except String (Int × List ExprTok) :=
  match fuel with
  | 0 => .error "expression nesting limit"
  | f + 1 =>
    match ts with
    | .star :: rest =>
      match parseExprUnary f rest with
      | .error e => .error e
      | .ok (rhs, rest2) => parseExprMulTail f (acc * rhs) rest2
    | .slash :: rest =>
      match parseExprUnary f rest with
      | .error e => .error e
      | .ok (rhs, rest2) =>
        if rhs == 0 then .error "division by zero"
        else parseExprMulTail f (Leash.ShellArith.quot acc rhs) rest2
    | .mod :: rest =>
      match parseExprUnary f rest with
      | .error e => .error e
      | .ok (rhs, rest2) =>
        if rhs == 0 then .error "division by zero"
        else parseExprMulTail f (Leash.ShellArith.rem acc rhs) rest2
    | _ => .ok (acc, ts)

def parseExprUnary (fuel : Nat) (ts : List ExprTok) : Except String (Int × List ExprTok) :=
  match fuel with
  | 0 => .error "expression nesting limit"
  | f + 1 =>
    match ts with
    | .plus :: rest => parseExprUnary f rest
    | .minus :: rest =>
      match parseExprUnary f rest with
      | .error e => .error e
      | .ok (v, rest2) => .ok (-v, rest2)
    | .num n :: rest => .ok (n, rest)
    | .lparen :: rest =>
      match parseExprAdd f rest with
      | .error e => .error e
      | .ok (v, .rparen :: rest2) => .ok (v, rest2)
      | .ok (_, _) => .error "unmatched '('"
    | [] => .error "unexpected end of expression"
    | _ => .error "expected integer or '('"
end

def evalExprStr (raw : String) : Except String Int :=
  let cs := raw.toList
  match lexExprFuel (cs.length + 1) cs [] with
  | .error e => .error e
  | .ok [] => .error "empty expression"
  | .ok ts =>
    match parseExprAdd (ts.length * 4 + 8) ts with
    | .error e => .error e
    | .ok (v, []) => .ok v
    | .ok (_, _ :: _) => .error "unexpected trailing token"

def buildEnvOverrides (initEnv cmdEnv : List (String × String)) : Array (String × Option String) :=
  let removed := initEnv.filterMap (fun (k, _) =>
    match lookupAssoc k cmdEnv with
    | none => some (k, none)
    | some _ => none)
  let current := cmdEnv.map (fun (k, v) => (k, some v))
  (removed ++ current).toArray

def shouldInheritTty (interactiveTty : Bool) (stdinOpt : Option String) (cmd : String) : Bool :=
  interactiveTty && stdinOpt.isNone && cmd != "ls" && cmd != "grep" && cmd != "stat"

def checkFilePerm (s : ReplState) (mode : USize) (path : String) : IO Bool := do
  match ← resolveSandboxPath s path with
  | .error _ => pure false
  | .ok full => pathReachable full mode

def findInPathExt (env : List (String × String)) (name : String)
    (sandboxRoot : Option String := none) (cwd : String := "/") : IO (Option String) := do
  if name.contains '/' then
    match sandboxRoot with
    | some root =>
      match resolveInsideRoot root cwd name with
      | none => return none
      | some full =>
        match checkSandboxTarget root full with
        | .error _ => return none
        | .ok norm =>
          let symOk ← checkExistingSymlinkInside root norm
          if !symOk then return none
          let fp := System.FilePath.mk norm
          if ← fp.pathExists then return some norm else return none
    | none =>
      if ← (System.FilePath.mk name).pathExists then return some name else return none
  let pathStr := (lookupAssoc "PATH" env).getD "/usr/local/bin:/usr/bin:/bin"
  for dir in pathStr.splitOn ":" do
    let d := if dir.isEmpty then "." else dir
    let full := if d.endsWith "/" then d ++ name else d ++ "/" ++ name
    let fp := System.FilePath.mk full
    if ← fp.pathExists then
      let isD ← try fp.isDir catch _ => pure false
      if !isD then return some full
  return none

def printfOctal (v : String) : String :=
  String.join ((encode v).toList.map (fun b =>
    let n := b.toNat
    s!"\\{n / 64}{n / 8 % 8}{n % 8}"))

def rawExecScript (cmd : String) (args : List String) (env : List (String × String)) : String :=
  let words := cmd :: args
  let bind := fun (name v : String) => s!"{name}=$(printf '{printfOctal v}x'); {name}=$\{{name}%x}; "
  let binds := String.join ((List.range words.length).zip words |>.map (fun (i, w) => bind s!"__leash_a{i}" w))
  let exports := String.join ((env.filter (fun (_, v) => hasRaw v)).map (fun (k, v) => bind k v ++ s!"export {k}; "))
  let call := String.intercalate " " ((List.range words.length).map (fun i => s!"\"$__leash_a{i}\""))
  exports ++ binds ++ "exec " ++ call

def hidesQuit (s : ReplState) : Bool :=
  s.x.quitOff && getTrap s "QUIT" != some ""

def restoreQuit (s : ReplState) : IO Unit := do
  if s.x.quitOff then
    let _ ← Posix.signal 3 0

def spawnExternal (s : ReplState) (cmdEnv : List (String × String))
    (cmd : String) (args : List String) (beside : IO Unit := pure ()) : IO EvalResult := do
  let (cmd, args) ← scripted s cmdEnv cmd args
  match s.sandboxRoot with
  | some root =>
    match checkSandboxTarget root s.cwd with
    | .error e => return errRes s!"{cmd}: {e}" 126
    | .ok normCwd =>
      let cwdSymOk ← checkExistingSymlinkInside root normCwd
      if !cwdSymOk then
        return errRes s!"{cmd}: sandbox violation: cwd escapes '{root}' via symlink" 126
    if cmd.contains '/' then
      match ← resolveSandboxPath s cmd with
      | .error e => return errRes s!"{cmd}: {e}" 126
      | .ok _ => pure ()
  | none => pure ()
  let proven ← match ← findInPathExt cmdEnv cmd s.sandboxRoot s.cwd with
  | none => return errRes s!"leash: {cmd}: not found\n" 127
  | some resolved =>
    let proven ← if s.sandboxRoot.isSome then pure none else (·.1) <$> Proven.program cmdEnv cmd resolved args
    let isD ← try (System.FilePath.mk resolved).isDir catch _ => pure false
    if isD then
      return errRes s!"leash: {cmd}: is a directory\n" 126
    if cmd.contains '/' then
      let isX ← checkFilePerm s 1 resolved
      if !isX then
        return errRes s!"leash: {cmd}: permission denied\n" 126
    if s.x.execTail && s.traps.isEmpty then
      (← IO.getStdout).flush
      restoreQuit s
      execReplace (proven.getD resolved) (cmd :: args) (cmdEnv.map (fun (k, v) => k ++ "=" ++ v)) (workDir s)
    pure proven
  let (runCmd, runArgs) :=
    if hasRaw cmd || args.any hasRaw || cmdEnv.any (fun (_, v) => hasRaw v) then
      ("sh", ["-c", rawExecScript cmd args cmdEnv])
    else
      (proven.getD cmd, args)
  try
    (← IO.getStdout).flush
    let hidden := hidesQuit s
    if hidden then restoreQuit s
    let child ← IO.Process.spawn {
      cmd := runCmd
      args := runArgs.toArray
      cwd := spawnDir s
      env := buildEnvOverrides s.initEnv cmdEnv
      stdin := .inherit
      stdout := .inherit
      stderr := .inherit
    }
    if hidden then
      let _ ← Posix.signal 3 1
    beside
    let exitCode ← child.wait
    if exitCode == 255 then
      if let some resolved ← findInPathExt cmdEnv cmd s.sandboxRoot s.cwd then
        if !(← checkFilePerm s 1 resolved) then
          return errRes s!"leash: {cmd}: permission denied\n" 126
    let codeInt : Int := Int.ofNat exitCode.toNat
    pure { ok := exitCode == 0, exitCode := codeInt, stdout := "", stderr := "" }
  catch e =>
    pure (errRes s!"leash: {cmd}: {e}\n" 127)
where
  scripted (s : ReplState) (cmdEnv : List (String × String)) (cmd : String) (args : List String) : IO (String × List String) := do
    if s.sandboxRoot.isSome || s.x.place.exe.isEmpty then return (cmd, args)
    let some path ← findInPathExt cmdEnv cmd none s.cwd | return (cmd, args)
    if (← (try (System.FilePath.mk path).isDir catch _ => pure true)) then return (cmd, args)
    let start ← try (← IO.FS.Handle.mk path .read).read 80 catch _ => return (cmd, args)
    let bytes := start.toList
    if bytes.take 2 == [35, 33] || bytes.contains 0 || bytes.take 4 == [127, 69, 76, 70] then
      return (cmd, args)
    if !(← checkFilePerm s 1 path) then return (cmd, args)
    pure (s.x.place.exe, path :: args)

def helpText : String :=
  "leash commands:\n  \
  cd [dir]                      change working directory\n  \
  pwd                           print working directory\n  \
  set NAME=VALUE                set persistent environment variable\n  \
  export NAME=VALUE ...         set persistent environment variable(s)\n  \
  unset NAME                    unset environment variable\n  \
  env                           print environment variables\n  \
  reset                         reset cwd, env, vars, history\n  \
  history                       print command history\n  \
  read <path> [start-end]       read file or line range\n  \
  write <path> <content>        write file (or write <path> <<'EOF' ... EOF)\n  \
  patch <path> <old> <new>      exact unique substring replacement\n  \
  ls [dir]                      list directory entries\n  \
  find [dir] [pattern]          find files recursively\n  \
  grep [-i|-n|-c] <pat> [path]  search literal substring (or stdin)\n  \
  stat <path>                   print structured file metadata\n  \
  gen | sys                     print OS generation and kernel info\n  \
  theme [dark|light|toggle]     get or set theme mode\n  \
  expr <arith>                  evaluate integer arithmetic expression\n  \
  clear                         clear screen marker (no-op in JSON mode)\n  \
  echo [args...]                print arguments\n  \
  help                          show this help\n  \
  exit [code]                   exit session\n  \
  POSIX syntax                  quotes, $VAR/${VAR}/$?, |, >, >>, <, 2>&1, &&, ||, ;, # comments\n"

structure ResolvedRedirs where
  stdinData : Option String := none
  stdoutFile : Option (String × Bool) := none
  stderrFile : Option (String × Bool) := none
  mergeErrToOut : Bool := false
  mergeOutToErr : Bool := false
  dropOut : Bool := false
  dropErr : Bool := false
  extraFds : List (Nat × String × Bool) := []
  closedFds : List Nat := []

def trimTrailingNewlines (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse

def optionStates (s : ReplState) : List (String × Bool) :=
  [("allexport", s.x.allexport), ("braceexpand", true), ("emacs", false), ("errexit", s.errexit),
   ("errtrace", s.x.errtrace), ("functrace", s.x.functrace), ("hashall", true), ("histexpand", s.x.prompting),
   ("history", s.x.prompting), ("ignoreeof", false), ("interactive-comments", true), ("keyword", false),
   ("monitor", s.x.prompting), ("noclobber", s.x.noclobber), ("noexec", false), ("noglob", s.noglob), ("nolog", false),
   ("notify", false), ("nounset", s.nounset), ("onecmd", false), ("physical", false), ("pipefail", s.pipefail),
   ("posix", false), ("privileged", false), ("verbose", false), ("vi", false), ("xtrace", s.xtrace)]

def getSpecialParam (s : ReplState) (name : String) : Option String :=
  match name with
  | "?" => some (toString s.lastExit)
  | "#" => some (toString s.posArgs.length)
  | "@" => some (String.intercalate " " s.posArgs)
  | "*" =>
    let ifs := (getShellVar s "IFS").getD " \t\n"
    let sep := match ifs.toList with | c :: _ => String.singleton c | [] => ""
    some (String.intercalate sep s.posArgs)
  | "$" => some (toString s.pid)
  | "BASHPID" => if s.x.place.plain.contains name then getShellVar s name else some (toString (if s.x.jobPid == 0 then s.pid else s.x.jobPid))
  | "PPID" => some (toString s.ppid)
  | "0" => some ((lookupAssoc "BASH_ARGV0" s.vars).getD s.x.place.arg0)
  | "-" => some (optFlagsStr s)
  | "!" => s.lastBgPid.map toString
  | "OPTIND" =>
    match getShellVar s "OPTIND" with
    | some v => some v
    | none => some (toString s.getoptsIdx)
  | _ =>
    if name.toList.all Char.isDigit && !name.isEmpty then
      match name.toNat? with
      | some 0 => some s.x.place.arg0
      | some n => s.posArgs[n - 1]?
      | none => none
    else
      match getShellVar s name with
      | some v => some v
      | none =>
        match (getArray s name).bind (lookupSparseElem 0) with
        | some v => some v
        | none =>
          match (getAssocArr s name).bind (assocGet "0") with
          | some v => some v
          | none =>
            let p := s.x.place
            let live := fun (v : String) => if p.on then some v else none
            if p.plain.contains name then none else
            match name with
            | "LINENO" => live (toString p.line)
            | "SECONDS" => live (toString ((p.now - p.started) / 1000000000))
            | "EPOCHSECONDS" => live (toString ((p.now + p.wall) / 1000000000))
            | "EPOCHREALTIME" =>
              let t := ((p.now + p.wall) / 1000).toNat
              live s!"{t / 1000000}.{((toString (1000000 + t % 1000000)).drop 1).toString}"
            | "RANDOM" => live (toString (face p.seed))
            | "SRANDOM" => live (toString (p.seed * 2 + face p.seed % 2))
            | "BASH_COMMAND" => live p.text
            | "BASH_SUBSHELL" => live (toString p.depth)
            | "BASH_VERSION" => some "5.3.20(1)-release"
            | "UID" => some (toString p.uid)
            | "EUID" => some (toString p.euid)
            | "HOSTNAME" => some p.host
            | "BASH" => some p.exe
            | "BASH_ARGV0" => some s.x.place.arg0
            | "OSTYPE" => some "linux-gnu"
            | "HOSTTYPE" => some "x86_64"
            | "MACHTYPE" => some "x86_64-pc-linux-gnu"
            | "PS4" => some "+ "
            | "OPTERR" => some "1"
            | "SHELLOPTS" => some (String.intercalate ":" (((optionStates s).filter (·.2)).map (·.1)))
            | "BASHOPTS" => some (String.intercalate ":" (((allShopts s).filter (·.2)).map (·.1)))
            | _ => none
where
  roll (s : ReplState) : ReplState :=
    let h := if s.x.place.seed == 0 then 123459876 else s.x.place.seed
    let t := Int.ofNat (16807 * (h % 127773)) - Int.ofNat (2836 * (h / 127773))
    { s with x.place.seed := (if t < 0 then t + 2147483647 else t).toNat % 4294967296 }
  face (seed : Nat) : Nat := ((seed >>> 16) ^^^ (seed &&& 65535)) &&& 32767
  rolled (s : ReplState) (raw : String) : ReplState × String :=
    if !s.x.place.on || !containsSubstr raw "RANDOM" || (lookupAssoc "RANDOM" s.vars).isSome || s.x.place.plain.contains "RANDOM" then (s, raw)
    else
      let go := raw.toList.foldl (fun (acc : ReplState × List Char × List Char) c =>
        let (st, out, word) := acc
        if Leash.ShellAst.isIdentChar c then (st, out, c :: word)
        else
          let (st, out) := close st out word
          (st, c :: out, [])) (s, [], [])
      let (st, out) := close go.1 go.2.1 go.2.2
      (st, String.ofList out.reverse)
  close (s : ReplState) (out word : List Char) : ReplState × List Char :=
    if word == ['M', 'O', 'D', 'N', 'A', 'R'] then
      let st := roll s
      (st, (toString (face st.x.place.seed)).toList.reverse ++ out)
    else (s, word ++ out)

def arrive (s : ReplState) (line : Nat) (text : String) (now : Int) :
    { r : ReplState // r.x.place.line = line ∧ r.x.place.on = true ∧ r.lastExit = s.lastExit } :=
  let p := s.x.place
  let owned := ["LINENO", "SECONDS", "RANDOM"].filter (!p.plain.contains ·)
  let given := fun (name : String) => (if owned.contains name then lookupAssoc name s.vars else none).map (fun v => (v.trimAscii.toString.toInt?).getD 0)
  let started := match given "SECONDS" with
    | some v => now - v * 1000000000
    | none => p.started
  let seed := match given "RANDOM" with
    | some v => (v % 4294967296).toNat
    | none => if p.reseed then ((now / 1000).toNat + s.pid * 7919 + p.seed * 31) % 4294967296 else p.seed
  ⟨{ s with
      vars := if s.vars.any (owned.contains ·.1) then s.vars.filter (!owned.contains ·.1) else s.vars
      x.place := { p with
        on := true, line := line, now := now, started := started, seed := seed, reseed := false
        text := if p.trapping || text.isEmpty then p.text else text } }, rfl, rfl, rfl⟩

def lookupParamVal (s : ReplState) (name : String) : Option String :=
  if h : 0 < name.utf8ByteSize then
    if name.getUTF8Byte 0 h ≥ 95 then match getShellVar s name with
      | some v => some v
      | none => getSpecialParam s name
    else getSpecialParam s name
  else getSpecialParam s name

def expandHome (s : ReplState) (user : String) : IO String := do
  if user == "+" then return (getShellVar s "PWD").getD s.cwd
  if user == "-" then return (getShellVar s "OLDPWD").getD "~-"
  if user.isEmpty then
    if let some h := getShellVar s "HOME" then return h
  let place := if user.startsWith "+" || user.startsWith "-" then (user.drop 1).toString else user
  if let some n := if place.toList.all Char.isDigit then place.toNat? else none then
    let dirs := s.cwd :: s.x.dirStack
    if let some dir := (if user.startsWith "-" then dirs.reverse else dirs)[n]? then return dir
  try
    let status ← if user.isEmpty then IO.FS.readFile "/proc/self/status" else pure ""
    let uid := ((status.splitOn "\n").find? (·.startsWith "Uid:")).map fun l => (l.splitOn "\t").getD 2 ""
    for l in (← IO.FS.readFile "/etc/passwd").splitOn "\n" do
      let entry := l.splitOn ":"
      if (if user.isEmpty then entry[2]? == uid else entry[0]? == some user) then return entry.getD 5 "/"
  catch _ => pure ()
  return "~" ++ user

inductive WordEdge where
  | inside
  | blank
  | fresh

structure WordFields where
  done : List (List (String × Bool)) := []
  cur : List (String × Bool) := []
  edge : WordEdge := .fresh
  noItems : Bool := false
  hadNull : Bool := false
  lists : Bool := false
  quotedLists : Bool := false
  told : Bool := false
  startsBlank : Bool := false
  blankField : Bool := false
  named : Bool := false

inductive WordMode where
  | plain
  | instead
  | quoted
  | pieces
  | apart
  | apartDefault

def splitIfsChars (isSep isWsSep : Char → Bool) :
    List Char → List Char → WordEdge → List String → List String × String × WordEdge
  | [], cur, edge, acc => (acc.reverse, String.ofList cur.reverse, edge)
  | c :: rest, cur, edge, acc =>
    if !isSep c then splitIfsChars isSep isWsSep rest (c :: cur) .inside acc
    else
      match edge, isWsSep c with
      | .inside, ws =>
        splitIfsChars isSep isWsSep rest [] (if ws then .blank else .fresh) (String.ofList cur.reverse :: acc)
      | _, true => splitIfsChars isSep isWsSep rest [] edge acc
      | .blank, false => splitIfsChars isSep isWsSep rest [] .fresh acc
      | .fresh, false => splitIfsChars isSep isWsSep rest [] .fresh ("" :: acc)

def splitIfs (ifs : String) (edge : WordEdge) (s : String) : List String × String × WordEdge :=
  if s.isEmpty then ([], "", edge)
  else if ifs.isEmpty then ([], s, .inside)
  else
    let seps := ifs.toList
    let isSep := fun (c : Char) => seps.contains c
    if s.any isSep then
      splitIfsChars isSep (fun c => c == ' ' || c == '\t' || c == '\n') s.toList [] edge []
    else ([], s, .inside)

def globJoinPath (base seg : String) : String :=
  if base == "/" then "/" ++ seg
  else if base.isEmpty then seg
  else if base.endsWith "/" then base ++ seg
  else base ++ "/" ++ seg

def walkTree (dotglob dirsOnly : Bool) : Nat → String → String → IO (List String)
  | 0, _, _ => pure []
  | f + 1, fsDir, rel => do
    let entries ← try (System.FilePath.mk fsDir).readDir catch _ => pure #[]
    let mut acc : List String := []
    for e in entries do
      let name := e.fileName
      if name == "." || name == ".." || (!dotglob && name.startsWith ".") then continue
      let r := globJoinPath rel name
      let isD ← try (do let m ← e.path.symlinkMetadata; pure (m.type == .dir)) catch _ => pure false
      if isD then
        let sub ← walkTree dotglob dirsOnly f (globJoinPath fsDir name) r
        acc := acc ++ r :: sub
      else if !dirsOnly then acc := acc ++ [r]
    pure acc

def expandGlobSegs (cwd : String) (isAbs : Bool) (segs0 : List (List Char))
    (sandboxRoot : Option String := none) (dotglob : Bool := false) (ext : Bool := false) (globstar : Bool := false) (anyCase : Bool := false) : IO (List String) := do
  let startDir := if isAbs then "/" else cwd
  let initPaths := if isAbs then ["/"] else [""]
  let fsOf := fun (base : String) =>
    if isAbs then (if base.isEmpty then "/" else base)
    else if base.isEmpty then startDir
    else resolvePath startDir base
  let trailing := segs0.length > 1 && segs0.getLast? == some []
  let segs := if trailing then segs0.dropLast else segs0
  let mut cur := initPaths
  let mut i := 0
  let mut seen := false
  for seg in segs do
    i := i + 1
    if seg.isEmpty then
      continue
    if globstar && seg == ['*', '*'] then
      seen := true
      let isLast := i == segs.length
      let mut nx : List String := []
      for base in cur do
        let subs ← walkTree dotglob (!isLast || trailing) maxPathDepth (fsOf base) base
        let zero := if !isLast then [base] else if base.isEmpty then [] else if trailing then [base] else [base ++ "/"]
        nx := nx ++ zero ++ subs
      cur := nx
      if cur.isEmpty then return []
      continue
    if !(Leash.ShellGlob.hasUnescapedMeta seg || (ext && Leash.ShellGlob.hasExtOp seg)) then
      let lit := String.ofList (Leash.ShellGlob.unescapePat seg)
      cur := cur.map (fun p => if p == "/" then "/" ++ lit else if p.isEmpty then lit else p ++ "/" ++ lit)
      if seen then
        cur ← cur.filterM fun p => try (do discard (System.FilePath.mk (if isAbs then p else globJoinPath startDir p)).symlinkMetadata; pure true) catch _ => pure false
    else
      seen := true
      let patShowDot := seg.head? == some '.'
      let mut nextPaths : List String := []
      for base in cur do
        let fsDir :=
          if isAbs then (if base.isEmpty then "/" else base)
          else if base.isEmpty then startDir
          else resolvePath startDir base
        let dirOk ←
          match sandboxRoot with
          | none => pure true
          | some root =>
            match checkSandboxTarget root fsDir with
            | .error _ => pure false
            | .ok norm => checkExistingSymlinkInside root norm
        if dirOk then
          let entries ←
            try (System.FilePath.mk fsDir).readDir
            catch _ => pure #[]
          let mut matched : List String := []
          for e in entries do
            let name := e.fileName
            if name == "." || name == ".." then
              if !patShowDot then continue
            else if !dotglob && !patShowDot && name.startsWith "." then
              continue
            if (if anyCase then Leash.ShellGlob.globMatchChars (seg.map (shiftCase false)) (name.toList.map (shiftCase false)) ext
                else Leash.ShellGlob.globMatchChars seg name.toList ext) then
              matched := name :: matched
          for name in sortStrings matched do
            let joined := if base == "/" then "/" ++ name else if base.isEmpty then name else base ++ "/" ++ name
            nextPaths := joined :: nextPaths
      cur := nextPaths.reverse
      if cur.isEmpty then
        return []
  if trailing then
    let mut ds : List String := []
    for p in cur do
      if ← (System.FilePath.mk (fsOf p)).isDir then ds := ds ++ [p ++ "/"]
    return ds
  return cur

def paramUseVal (op : String) : Option String → Bool
  | some v => !op.startsWith ":" || !v.isEmpty
  | none => false

def mergedVarEnv (s : ReplState) : List (String × String) :=
  s.vars ++ s.env.filter (fun (k, _) => (lookupAssoc k s.vars).isNone && !k.endsWith "%%")

def arithIdents (cs : List Char) : List String :=
  let flush := fun (cur : List Char) (acc : List String) =>
    if cur.isEmpty then acc else
      let n := String.ofList cur.reverse
      if acc.contains n then acc else n :: acc
  let (cur, _, acc) := cs.foldl (fun (cur, prevId, acc) c =>
    if !cur.isEmpty && isIdentChar c then (c :: cur, true, acc)
    else if isIdentStart c && !prevId && cur.isEmpty then ([c], true, acc)
    else ([], isIdentChar c && cur.isEmpty, flush cur acc)) (([] : List Char), false, ([] : List String))
  flush cur acc

def arithVarEnv (s : ReplState) (cs : List Char) : List (String × String) :=
  let ns := arithIdents cs
  s.vars.filter (fun p => ns.contains p.1) ++ s.env.filter (fun p => ns.contains p.1 && (lookupAssoc p.1 s.vars).isNone)

def splitElemKey (k : String) : String × String :=
  let cs := k.toList
  (String.ofList (cs.takeWhile (· != '[')), String.ofList ((cs.dropWhile (· != '[')).drop 1).dropLast)

def applyArithUpdate (st : ReplState) (k v : String) : Except String ReplState :=
  if k.contains '[' then
    let (name, key) := splitElemKey k
    if isReadonly st name then .error s!"{name}: readonly variable"
    else if isAssocName st name then .ok (assignAssocElem st name key v)
    else match setArrayElem st name (key.toInt?.getD 0) v with
      | some st' => .ok st'
      | none => .error s!"{k}: bad array subscript"
  else if (getArray st k).isSome && !isReadonly st k then .ok ((setArrayElem st k 0 v).getD st)
  else assignShellVarChecked st k v

def applyArithUpdates (s : ReplState) (before after : List (String × String)) : Except Failed ReplState :=
  after.foldlM (fun st (k, v) =>
    if lookupAssoc k before == some v then .ok st else (applyArithUpdate st k v).mapError (st, ·)) s

def arithCtx (s : ReplState) : Leash.ShellArith.Ctx where
  scalar name :=
    match getAssocArr s name with
    | some m => .ok ((assocGet "0" m).getD "")
    | none =>
      match getArrayElem s name 0 with
      | some v => .ok v
      | none =>
        match getSpecialParam s name with
        | some v => .ok v
        | none => if s.nounset then .error s!"\x01{name}: unbound variable" else .ok ""
  isAssoc := isAssocName s
  isReadonly name := isReadonly s (refName s name)
  place name i :=
    if i ≥ 0 then .ok (toString i)
    else match sparseResolveIdx ((getArray s name).getD []) i with
      | some n => .ok (toString n)
      | none => .error s!"{name}[{i}]: bad array subscript"
  item name key :=
    match getAssocArr s name with
    | some m => (assocGet key m).getD ""
    | none => (getArrayElem s name (key.toInt?.getD 0)).getD ""

def evalTestUnary (s : ReplState) (op arg : String) : IO (Option Bool) := do
  let op := if op == "-a" then "-e" else op
  match op with
  | "-z" => pure (some arg.isEmpty)
  | "-n" => pure (some (!arg.isEmpty))
  | "-e" | "-f" | "-d" | "-s" | "-L" | "-h" | "-p" =>
    match ← resolveSandboxPath s arg with
    | .error _ => pure (some false)
    | .ok full =>
      let fp := System.FilePath.mk full
      match op with
      | "-p" => pure (some (← isFifo full))
      | "-e" => pure (some (← fp.pathExists))
      | "-f" =>
        try
          let m ← fp.metadata
          pure (some (m.type == .file))
        catch _ => pure (some false)
      | "-d" =>
        try
          pure (some (← fp.isDir))
        catch _ => pure (some false)
      | "-s" =>
        try
          let m ← fp.metadata
          pure (some (m.byteSize > 0))
        catch _ => pure (some false)
      | "-L" | "-h" =>
        try
          let m ← fp.symlinkMetadata
          pure (some (m.type == .symlink))
        catch _ => pure (some false)
      | _ => pure none
  | "-r" => pure (some (← checkFilePerm s 4 arg))
  | "-w" => pure (some (← checkFilePerm s 2 arg))
  | "-x" => pure (some (← checkFilePerm s 1 arg))
  | "-o" => pure (some ((optionStates s).lookup arg == some true))
  | "-R" => pure (some (s.x.namerefs.any (·.2.1 == arg)))
  | _ => pure none

def intTestOp (op : String) (x y : Int) : Option Bool :=
  match op with
  | "-eq" => some (x == y)
  | "-ne" => some (x != y)
  | "-lt" => some (x < y)
  | "-le" => some (x ≤ y)
  | "-gt" => some (x > y)
  | "-ge" => some (x ≥ y)
  | _ => none

def testInt? (a : String) : Option Int :=
  match a.trimAscii.toString.toInt? with
  | some n => if Leash.ShellArith.wrap64 n == n then some n else none
  | none => none

def badTestInt : List String → Option String
  | "!" :: rest => badTestInt rest
  | [a, op, b] =>
    if (intTestOp op 0 0).isSome then [a, b].find? (fun x => (testInt? x).isNone) else none
  | _ => none

def evalTestBinary (op a b : String) : Option Bool :=
  match op with
  | "=" | "==" => some (a == b)
  | "!=" => some (a != b)
  | _ =>
    match testInt? a, testInt? b with
    | some x, some y => intTestOp op x y
    | _, _ => none

def evalTestArgs (s : ReplState) : List String → IO (Option Bool)
  | [] => pure (some false)
  | [a] => pure (some (!a.isEmpty))
  | "!" :: rest => do
    match ← evalTestArgs s rest with
    | some b => pure (some (!b))
    | none => pure none
  | [op, a] => evalTestUnary s op a
  | [a, op, b] => pure (evalTestBinary op a b)
  | _ => pure none

def evalEchoArgs (args : List String) : String :=
  let rec flags (line decode : Bool) : List String → Bool × Bool × List String
    | a :: rest =>
      let given := (a.drop 1).toString.toList
      if a.startsWith "-" && !given.isEmpty && given.all (fun c => c == 'n' || c == 'e' || c == 'E') then
        flags (line && !given.contains 'n') (given.foldl (fun d c => if c == 'n' then d else c == 'e') decode) rest
      else (line, decode, a :: rest)
    | [] => (line, decode, [])
  let rec decoded : Nat → List Char → List Char → List Char × Bool
    | f + 1, '\\' :: c :: rest, acc =>
      let width := if c == 'x' then 2 else if c == 'u' then 4 else if c == 'U' then 8 else 0
      let digits := (rest.take width).takeWhile (Leash.ShellParse.hexDigitVal · |>.isSome)
      if c == 'c' then (acc, true)
      else if c == '0' then
        let (v, rest) := Leash.ShellParse.takeOctalChars 3 0 rest
        decoded f rest (Leash.ShellParse.byteChar (v % 256) :: acc)
      else if !digits.isEmpty then
        let v := digits.foldl (fun v d => v * 16 + (Leash.ShellParse.hexDigitVal d).getD 0) 0
        decoded f (rest.drop digits.length) ((if c == 'x' then Leash.ShellParse.byteChar v else Char.ofNat v) :: acc)
      else if "abefnrtvE\\".contains c then
        decoded f rest ((Leash.ShellParse.decodeAnsiC (String.ofList ['\\', c])).toList.reverse ++ acc)
      else decoded f rest (c :: '\\' :: acc)
    | f + 1, c :: rest, acc => decoded f rest (c :: acc)
    | _, _, acc => (acc, false)
  if !(args.headD "").startsWith "-" then String.intercalate " " args ++ "\n"
  else
    let (line, decode, words) := flags true false args
    let text := String.intercalate " " words
    let (text, stopped) := if decode then
        let (cs, stopped) := decoded (text.length + 1) text.toList []
        (String.ofList cs.reverse, stopped)
      else (text, false)
    if line && !stopped then text ++ "\n" else text

def saveLocalBinding (s : ReplState) (k : String) : ReplState :=
  match s.locals with
  | [] => s
  | frame :: rest =>
    if frame.any (fun (n, _) => n == k) then s
    else
      let prev := getShellVar s k
      let plain := (lookupAssoc k s.vars).isSome || (prev.isNone && !s.x.toExport.contains k)
      { dropAttrs s [k] with locals := ((k, prev) :: (if plain then ("\x01" ++ k, none) :: frame else frame)) :: rest }

def saveLocalArrayBinding (s : ReplState) (k : String) : ReplState :=
  match s.localArrays with
  | [] => s
  | frame :: rest =>
    if frame.any (fun (n, _) => n == k) then s
    else
      let prev := getArray s k
      { s with localArrays := ((k, prev) :: frame) :: rest }

def restoreLocals (s : ReplState) (frame : List (String × Option String)) : ReplState :=
  frame.foldl (fun st (k, prev) =>
    if k.startsWith "\x01" then unexportVar st (k.drop 1).toString else
    match prev with
    | some v => assignShellVar st k v
    | none => unsetVar st k) s

def restoreLocalArrays (s : ReplState) (frame : List (String × Option SparseArray)) : ReplState :=
  frame.foldl (fun st (k, prev) =>
    match prev with
    | some arr => setArraySparse st k arr
    | none => unsetArray st k) s

def evalPrintfFast (fmt : String) (args : List String) : Option EvalResult :=
  let rec fmtOnce (cs : List Char) (as : List String) (acc : List Char) (said : List (FileRules.Stream × String)) :
      Option (List Char × List (FileRules.Stream × String) × List String) :=
    match cs with
    | [] => some (acc, said, as)
    | '\\' :: 'n' :: rest => fmtOnce rest as ('\n' :: acc) said
    | '\\' :: 't' :: rest => fmtOnce rest as ('\t' :: acc) said
    | '\\' :: 'r' :: rest => fmtOnce rest as ('\r' :: acc) said
    | '\\' :: '\\' :: rest => fmtOnce rest as ('\\' :: acc) said
    | '\\' :: '"' :: rest => fmtOnce rest as ('"' :: acc) said
    | '\\' :: _ => none
    | '%' :: '%' :: rest => fmtOnce rest as ('%' :: acc) said
    | '%' :: 's' :: rest =>
      let (v, as') := match as with | h :: t => (h, t) | [] => ("", [])
      fmtOnce rest as' (v.toList.reverse ++ acc) said
    | '%' :: 'd' :: rest | '%' :: 'i' :: rest =>
      let (v, as') := match as with | h :: t => (h, t) | [] => ("0", [])
      match v.trimAscii.toString.toInt? with
      | some n =>
        if Leash.ShellArith.wrap64 n == n then fmtOnce rest as' ((toString n).toList.reverse ++ acc) said else none
      | none =>
        let sign := if v.startsWith "-" then "-" else ""
        let digits := ((v.drop sign.length).takeWhile (·.isDigit)).toString
        let n := (sign ++ digits).toInt?.getD 0
        if v.isEmpty || " \t\n+'\"0".toList.any (fun c => v.startsWith (sign.push c)) || Leash.ShellArith.wrap64 n != n then none
        else
          let line := acc.takeWhile (· != '\n')
          fmtOnce rest as' ((toString n).toList.reverse ++ line)
            ((.err, s!"printf: {v}: invalid number\n") :: (.out, String.ofList (acc.drop line.length).reverse) :: said)
    | '%' :: 'c' :: rest =>
      let (v, as') := match as with | h :: t => (h, t) | [] => ("", [])
      match v.toList with
      | c :: _ => fmtOnce rest as' (c :: acc) said
      | [] => fmtOnce rest as' acc said
    | '%' :: _ => none
    | c :: rest => fmtOnce rest as (c :: acc) said
  let rec loop (fuel : Nat) (as : List String) (acc : List Char) (said : List (FileRules.Stream × String)) : Option EvalResult :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match fmtOnce fmt.toList as acc said with
      | none => none
      | some (acc', said, as') =>
        if as'.isEmpty || as'.length == as.length then
          some { okRes (String.ofList acc'.reverse) with ok := said.isEmpty, exitCode := if said.isEmpty then 0 else 1, mixed := said.reverse }
        else loop fuel' as' acc' said
  loop (args.length + 2) args [] []

def quoteChar (c : Char) : String :=
  match c with
  | '\n' => "\\n" | '\t' => "\\t" | '\r' => "\\r" | '\\' => "\\\\" | '\'' => "\\'"
  | c =>
    if c.toNat == 27 then "\\E" else if c.toNat == 7 then "\\a" else if c.toNat == 8 then "\\b"
    else if c.toNat == 11 then "\\v" else if c.toNat == 12 then "\\f"
    else if c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160) || isRaw c then printfOctal (String.singleton c)
    else String.singleton c

def quoteWord (s : String) : String :=
  if s.isEmpty then "''"
  else if s.any (fun c => c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160) || isRaw c) then
    "$'" ++ String.join (s.toList.map quoteChar) ++ "'"
  else
    let step := fun (acc : List Char × Option Char) (c : Char) =>
      let special := " !\"$&'()*,;<>?[\\]^`{|}".toList.contains c || (c == '#' && acc.2.isNone) ||
        (c == '~' && (acc.2.isNone || acc.2 == some '=' || acc.2 == some ':'))
      ((if special then c :: '\\' :: acc.1 else c :: acc.1), some c)
    String.ofList (s.toList.foldl step ([], none)).1.reverse
where
  plainly (s : String) (bare : Bool := false) : String :=
    if s.isEmpty then (if bare then "" else "''")
    else if s.any (fun c => c.toNat < 32 || c.toNat == 127 || isRaw c) then quoteWord s
    else if s.any (" '\"\\|&;()<>!{}*[]?^$`".toList.contains ·) || s.startsWith "~" || s.startsWith "#" then
      "'" ++ s.replace "'" "'\\''" ++ "'"
    else s

inductive PrintfSpec where
  | plain (stars : Nat) (text : Bool)
  | quoted (stars : Nat)
  | time (stars : Nat) (format : String)

def splitPrintf : Nat → List Char → List Char → List PrintfSpec → List Char × List PrintfSpec
  | 0, rest, out, specs => (out.reverse ++ rest, specs.reverse)
  | _, [], out, specs => (out.reverse, specs.reverse)
  | fuel + 1, '\\' :: c :: rest, out, specs => splitPrintf fuel rest (c :: '\\' :: out) specs
  | fuel + 1, '%' :: '%' :: rest, out, specs => splitPrintf fuel rest ('%' :: '%' :: out) specs
  | fuel + 1, '%' :: rest, out, specs =>
    let flags := rest.takeWhile (fun c => "-+ #0123456789.*'hlLjzt".toList.contains c)
    let stars := flags.countP (· == '*')
    let start := flags.reverse ++ '%' :: out
    match rest.drop flags.length with
    | [] => (start.reverse, specs.reverse)
    | 'q' :: more => splitPrintf fuel more ('s' :: start) (.quoted stars :: specs)
    | '(' :: more =>
      let format := more.takeWhile (· != ')')
      match more.drop format.length with
      | ')' :: 'T' :: after => splitPrintf fuel after ('s' :: start) (.time stars (String.ofList format) :: specs)
      | _ => splitPrintf fuel more ('(' :: start) specs
    | c :: more => splitPrintf fuel more (c :: start) (.plain stars ("scb".toList.contains c) :: specs)
  | fuel + 1, c :: rest, out, specs => splitPrintf fuel rest (c :: out) specs

def formatTime (env : List (String × String)) (format arg : String) : IO (Except String String) := do
  let now := arg.isEmpty || arg == "-1" || arg == "-2"
  let bad := !now && arg.toInt?.isNone
  let stamp := if now then "now" else "@" ++ toString (arg.toInt?.getD 0)
  let format := if format.isEmpty then "%X" else format
  let out ← try
      let r ← IO.Process.output { cmd := "date", args := #["-d", stamp, "+" ++ format], env := #[("TZ", lookupAssoc "TZ" env)] }
      pure (r.stdout.dropEnd 1).toString
    catch _ => pure ""
  pure (if bad then .error out else .ok out)

def fillPrintf (env : List (String × String)) (specs : List PrintfSpec) :
    Nat → List PrintfSpec → List String → List String → String → IO (List String × String)
  | 0, _, _, acc, err => pure (acc.reverse, err)
  | fuel + 1, todo, args, acc, err => do
    match todo with
    | [] => if args.isEmpty || specs.isEmpty then pure (acc.reverse, err) else fillPrintf env specs fuel specs args acc err
    | spec :: rest =>
      let stars := match spec with | .plain n _ => n | .quoted n => n | .time n _ => n
      let widths := (args.take stars) ++ List.replicate (stars - args.length) "0"
      let args := args.drop stars
      let acc := widths.reverse ++ acc
      let (value, err) ← match spec with
        | .plain _ text => pure (args.headD (if text then "" else "0"), err)
        | .quoted _ => pure (quoteWord (args.headD ""), err)
        | .time _ format =>
          match ← formatTime env format (args.headD "") with
          | .ok text => pure (text, err)
          | .error text => pure (text, err ++ s!"printf: {args.headD ""}: invalid number\n")
      fillPrintf env specs fuel rest (args.drop 1) (value :: acc) err

def localPrintf (env : List (String × String)) (fmt : String) (args : List String) : IO (String × List String × String) := do
  if !fmt.any (fun c => c == 'q' || c == '(') then return (fmt, args, "")
  let (out, specs) := splitPrintf fmt.length fmt.toList [] []
  if specs.all (fun s => s matches .plain _ _) then return (fmt, args, "")
  let (filled, err) ← fillPrintf env specs ((args.length + 1) * (specs.length + 1) + 1) specs args [] ""
  pure (String.ofList out, filled, err)

structure PrintfCall where
  target : Option String := none
  format : String
  args : List String

def printfUsage : String := "printf: usage: printf [-v var] format [arguments]"

def parsePrintfArgs (target : Option String) : List String → Except String PrintfCall
  | [] => .error printfUsage
  | "--" :: fmt :: args => .ok { target := target, format := fmt, args := args }
  | ["--"] => .error printfUsage
  | "-v" :: name :: rest => parsePrintfArgs (some name) rest
  | ["-v"] => .error ("printf: -v: option requires an argument\n" ++ printfUsage)
  | flag :: args =>
    if flag.startsWith "-v" then parsePrintfArgs (some (flag.drop 2).toString) args
    else if flag.startsWith "-" && flag.length > 1 then .error (s!"printf: -{(flag.drop 1).take 1}: invalid option\n" ++ printfUsage)
    else .ok { target := target, format := flag, args := args }

def findBuiltinKind (name : String) : Option String :=
  match name with
  | "cd" | "pushd" | "popd" | "dirs" | "pwd" | "export" | "set" | "unset" | "env" | "reset"
  | "history" | "help" | "exit" | "read" | "write" | "patch" | "gen" | "sys" | "theme" | "expr"
  | "clear" | "echo" | "printf" | "true" | "false" | ":" | "return" | "break" | "continue" | "shift"
  | "local" | "eval" | "source" | "." | "command" | "type" | "[" | "test" | "trap" | "exec"
  | "getopts" | "readonly" | "umask" | "times" | "let" | "wait" | "kill" | "alias" | "unalias" | "jobs"
  | "fg" | "bg" | "declare" | "typeset" | "shopt" | "mapfile" | "readarray" | "complete" | "bind"
  | "builtin" | "ulimit" | "hash" | "disown" | "caller" | "enable" | "compgen" => some "shell builtin"
  | _ => none

def describeCmds (kw : String) (s : ReplState) (env : List (String × String)) (names : List String) (verbose : Bool)
    (flags : List Char := []) : IO EvalResult := do
  let mut lines : List (FileRules.Stream × String) := []
  let mut missed := false
  let has := flags.contains
  let onlyFile := has 'p' || has 'P'
  let dirs := ((lookupAssoc "PATH" env).getD "/usr/local/bin:/usr/bin:/bin").splitOn ":"
  let runs := fun (p : String) => do
    pure ((← pathCall p fun q => Posix.syscall6 21 q 1 0 0 0 0) == 0 && !(← (try (System.FilePath.mk p).isDir catch _ => pure false)))
  for n in names do
    let mut shell : List (String × String) := []
    if !has 'P' then
      if s.x.prompting then
        if let some v := lookupAssoc n s.aliases then
          shell := ("alias", if verbose then s!"{n} is aliased to `{v}'" else s!"alias {n}='{v}'") :: shell
      if isWordOfShell n then shell := ("keyword", if verbose then s!"{n} is a shell keyword" else n) :: shell
      if !has 'f' then
        if let some src := getFunc s n then
          shell := ("function", if verbose then s!"{n} is a function\n{n} () \n{src}" else n) :: shell
      if (findBuiltinKind n).isSome && !["env", "expr", "clear", "reset"].contains n then
        shell := ("builtin", if verbose then s!"{n} is a shell builtin" else n) :: shell
    let mut files : List String := []
    if shell.isEmpty || has 'a' then
      if n.contains '/' then
        if let some p ← findInPathExt env n s.sandboxRoot s.cwd then
          if ← runs p then files := [p]
      else if !n.isEmpty then
        for d in dirs do
          if files.isEmpty || has 'a' then
            if let some p ← findInPathExt [("PATH", d)] n s.sandboxRoot s.cwd then
              if ← runs p then files := p :: files
    if shell.isEmpty && files.isEmpty && ["env", "expr", "clear", "reset"].contains n && !has 'P' then
      shell := [("builtin", if verbose then s!"{n} is a shell builtin" else n)]
    let hits := shell.reverse ++ files.reverse.map (fun p => ("file", if verbose && !onlyFile then s!"{n} is {p}" else p))
    let kept := if has 'a' then hits else hits.take 1
    if kept.isEmpty then
      missed := true
      if verbose && !onlyFile && !has 't' then lines := (.err, s!"{kw}: {n}: not found\n") :: lines
    for (kind, text) in kept do
      if onlyFile then
        if kind == "file" then lines := (.out, text ++ "\n") :: lines
      else lines := (.out, (if has 't' then kind else text) ++ "\n") :: lines
  pure { okRes with ok := !missed, exitCode := if missed then 1 else 0, mixed := lines.reverse }
where
  found (s : ReplState) (env : List (String × String)) (args : List String) : IO EvalResult := do
    let names := args.dropWhile (·.startsWith "-")
    let flags := args.take (args.length - names.length)
    let many := names.length > 1
    if flags.any (fun a => !["-r", "-t", "-d", "--"].contains a) then
      return errRes s!"hash: {String.intercalate " " flags}: not supported, as no table of paths is kept" 2
    if names.isEmpty then
      return if flags.contains "-t" then errRes "hash: -t: option requires an argument" else
        okRes (if flags.contains "-r" then "" else "hash: hash table empty\n")
    let mut said : List (FileRules.Stream × String) := []
    for n in names do
      if !n.contains '/' then
        let known := (getFunc s n).isSome || (findBuiltinKind n).isSome
        let r ← describeCmds "hash" s env [n] false ['P']
        if flags.contains "-t" then
          said := said ++ (if r.ok then r.mixed.map (fun (o, p) => (o, if many then n ++ "\t" ++ p else p)) else [(.err, s!"hash: {n}: not found\n")])
        else if !r.ok && !known then said := said ++ [(.err, s!"hash: {n}: not found\n")]
    let bad := said.any (·.1 == .err)
    pure { okRes with ok := !bad, exitCode := if bad then 1 else 0, mixed := said }
  enabled (args : List String) : EvalResult :=
    let names := args.filter (!·.startsWith "-")
    let flags := args.filter (·.startsWith "-")
    let all := ["cd", "pushd", "popd", "dirs", "pwd", "export", "set", "unset", "history", "help", "exit", "read", "write",
      "patch", "gen", "sys", "theme", "echo", "printf", "true", "false", ":", "return", "break", "continue", "shift", "local",
      "eval", "source", ".", "command", "type", "[", "test", "trap", "exec", "getopts", "readonly", "umask", "times", "let",
      "wait", "kill", "alias", "unalias", "jobs", "fg", "bg", "declare", "typeset", "shopt", "mapfile", "readarray",
      "complete", "bind", "builtin", "ulimit", "hash", "disown", "caller", "enable", "compgen"]
    let special := [".", ":", "break", "continue", "eval", "exec", "exit", "export", "readonly", "return", "set", "shift",
      "source", "times", "trap", "unset"]
    if flags.any (fun a => !["-a", "-p", "-s", "-n"].contains a) || (flags.contains "-n" && !names.isEmpty) then
      errRes s!"enable: {String.intercalate " " args}: not supported, as builtins cannot be switched off or loaded" 2
    else if names.isEmpty then
      okRes (if flags.contains "-n" then "" else
        String.join ((sortStrings (if flags.contains "-s" then special else all)).map (s!"enable {·}\n")))
    else
      let said := (names.filter (!all.contains ·)).map (fun n => (FileRules.Stream.err, s!"enable: {n}: not a shell builtin\n"))
      { okRes with ok := said.isEmpty, exitCode := if said.isEmpty then 0 else 1, mixed := said }
  callers (s : ReplState) (args : List String) : EvalResult :=
    let row := fun (name : String) (i : Nat) => ((getArray s name).getD []).lookup i
    let quiet : EvalResult := { ok := false, exitCode := 1, stdout := "", stderr := "" }
    if (row "BASH_LINENO" 0).isNone then quiet else match args with
    | [] => match row "BASH_LINENO" 0 with
      | some line => okRes s!"{line} {(row "BASH_SOURCE" 1).getD "NULL"}\n"
      | none => okRes "0 NULL\n"
    | n :: _ => match n.toNat? with
      | none => errRes s!"caller: {n}: invalid number\ncaller: usage: caller [expr]" 2
      | some i => match row "BASH_LINENO" i, row "FUNCNAME" (i + 1), row "BASH_SOURCE" (i + 1) with
        | some line, some fn, some file => okRes s!"{line} {fn} {file}\n"
        | _, _, _ => quiet
  isWordOfShell (n : String) : Bool :=
    ["if", "then", "else", "elif", "fi", "case", "esac", "for", "select", "while", "until", "do", "done", "in",
      "function", "time", "{", "}", "!", "[[", "]]", "coproc"].contains n

def pipeExitCode (pipefail : Bool) (codes : List Int) (lastCode : Int) : Int :=
  if !pipefail then lastCode
  else codes.foldl (fun acc c => if c != 0 then c else acc) 0

def isNounsetExempt (name : String) : Bool :=
  match name with
  | "?" | "#" | "@" | "*" | "$" | "-" | "0" | "PPID" | "OPTIND" => true
  | _ => false

def opAllowsUnset (op : String) : Bool :=
  match op with
  | ":-" | "-" | ":=" | "=" | ":+" | "+" | ":?" | "?" => true
  | _ => false

def listOptions (s : ReplState) (asCommands : Bool) : String :=
  unlines ((optionStates s).map (fun (name, on) =>
    if asCommands then s!"set {if on then "-" else "+"}o {name}"
    else s!"{name}{String.ofList (List.replicate (15 - name.length) ' ')}\t{if on then "on" else "off"}"))

def parseSetArgs (s : ReplState) : List String → Except String (ReplState × Option (List String))
  | [] => .ok (s, none)
  | "--" :: rest => .ok ({ s with posArgs := rest }, some rest)
  | "-" :: rest =>
    if rest.isEmpty then .ok ({ s with xtrace := false }, none)
    else .ok ({ s with posArgs := rest }, some rest)
  | "-o" :: name :: rest =>
    match setOptName s name true with
    | some s' => parseSetArgs s' rest
    | none => .error s!"set: invalid option name: {name}"
  | "+o" :: name :: rest =>
    match setOptName s name false with
    | some s' => parseSetArgs s' rest
    | none => .error s!"set: invalid option name: {name}"
  | ["-o"] => .ok (s, none)
  | ["+o"] => .ok (s, none)
  | flag :: rest =>
    match flag.toList with
    | sign :: chars@(_ :: _) =>
      if sign != '-' && sign != '+' then .ok ({ s with posArgs := flag :: rest }, some (flag :: rest)) else
      let on := sign == '-'
      match rest with
      | name :: more =>
        if chars.contains 'o' then
          match applyOptChars s on (chars.filter (· != 'o')) with
          | none => .error s!"set: invalid option: {flag}"
          | some s1 => match setOptName s1 name on with
            | some s' => parseSetArgs s' more
            | none => .error s!"set: invalid option name: {name}"
        else match applyOptChars s on chars with
          | some s' => parseSetArgs s' (name :: more)
          | none => .error s!"set: invalid option: {flag}"
      | [] => match applyOptChars s on (chars.filter (· != 'o')) with
        | some s' => .ok (s', none)
        | none => .error s!"set: invalid option: {flag}"
    | _ =>
      .ok ({ s with posArgs := flag :: rest }, some (flag :: rest))

def toUpperAsciiChar (c : Char) : Char :=
  if c >= 'a' && c <= 'z' then Char.ofNat (c.toNat - 32) else c

def parseKillSig (spec : String) : Option (String × Nat) :=
  let cs := match spec.toList with | '-' :: rest => rest | xs => xs
  let up := cs.map toUpperAsciiChar
  let norm := String.ofList (match up with | 'S' :: 'I' :: 'G' :: rest => rest | xs => xs)
  match norm with
  | "0" => some ("0", 0)
  | "HUP" | "1" => some ("HUP", 1)
  | "INT" | "2" => some ("INT", 2)
  | "QUIT" | "3" => some ("QUIT", 3)
  | "KILL" | "9" => some ("KILL", 9)
  | "USR1" | "10" => some ("USR1", 10)
  | "USR2" | "12" => some ("USR2", 12)
  | "PIPE" | "13" => some ("PIPE", 13)
  | "ALRM" | "14" => some ("ALRM", 14)
  | "TERM" | "15" => some ("TERM", 15)
  | "CONT" | "18" => some ("CONT", 18)
  | "STOP" | "19" => some ("STOP", 19)
  | "TSTP" | "20" => some ("TSTP", 20)
  | _ => signalOf norm

def parseKillArgs : List String → Except String (Nat × List String)
  | "-s" :: name :: rest | "-n" :: name :: rest => signalled name rest
  | "--" :: rest => .ok (15, rest)
  | first :: rest =>
    if first.startsWith "-" then signalled (first.drop 1).toString rest else .ok (15, first :: rest)
  | [] => .ok (15, [])
where
  signalled (name : String) (rest : List String) : Except String (Nat × List String) :=
    let targets := match rest with | "--" :: r => r | r => r
    match (parseKillSig name).map (·.2) <|> name.toNat?.filter (· ≤ 64) with
    | some sig => .ok (sig, targets)
    | none => .error s!"kill: {name}: invalid signal specification"

def pad3 (n : Nat) : String :=
  if n < 10 then s!"00{n}"
  else if n < 100 then s!"0{n}"
  else toString n

def formatPosixTime (ticks : Nat) (hz : Nat := 100) : String :=
  let effHz := if hz == 0 then 100 else hz
  let totalMs := (ticks * 1000) / effHz
  let mins := totalMs / 60000
  let remMs := totalMs % 60000
  let secs := remMs / 1000
  let millis := remMs % 1000
  s!"{mins}m{secs}.{pad3 millis}s"

def parseProcStatTimes (content : String) : Nat × Nat × Nat × Nat :=
  match afterLastCloseParen content.toList with
  | none => (0, 0, 0, 0)
  | some tail =>
    let parts := (String.ofList tail).trimAscii.toString.splitOn " " |>.filter (!·.isEmpty)
    let getN (idx : Nat) : Nat := (parts[idx]?.bind String.toNat?).getD 0
    (getN 11, getN 12, getN 13, getN 14)

def evalTimesIO : IO String := do
  let content ← try IO.FS.readFile "/proc/self/stat" catch _ => pure ""
  let (u, st, cu, cst) := parseProcStatTimes content
  pure (s!"{formatPosixTime u} {formatPosixTime st}\n{formatPosixTime cu} {formatPosixTime cst}\n")
where
  kinds : List (Char × Nat × Nat × String × String) :=
    [('R', 15, 1, "real-time non-blocking time  (microseconds, -R)", "real-time non-blocking time"),
     ('c', 4, 1024, "core file size              (blocks, -c)", "core file size"),
     ('d', 2, 1024, "data seg size               (kbytes, -d)", "data seg size"),
     ('e', 13, 1, "scheduling priority                 (-e)", "scheduling priority"),
     ('f', 1, 1024, "file size                   (blocks, -f)", "file size"),
     ('i', 11, 1, "pending signals                     (-i)", "pending signals"),
     ('l', 8, 1024, "max locked memory           (kbytes, -l)", "max locked memory"),
     ('m', 5, 1024, "max memory size             (kbytes, -m)", "max memory size"),
     ('n', 7, 1, "open files                          (-n)", "open files"),
     ('p', 99, 512, "pipe size                (512 bytes, -p)", "pipe size"),
     ('q', 12, 1, "POSIX message queues         (bytes, -q)", "POSIX message queues"),
     ('r', 14, 1, "real-time priority                  (-r)", "real-time priority"),
     ('s', 3, 1024, "stack size                  (kbytes, -s)", "stack size"),
     ('t', 0, 1, "cpu time                   (seconds, -t)", "cpu time"),
     ('u', 6, 1, "max user processes                  (-u)", "max user processes"),
     ('v', 9, 1024, "virtual memory              (kbytes, -v)", "virtual memory"),
     ('x', 10, 1, "file locks                          (-x)", "file locks")]
  asked (args : List String) : Except String (List Char × List (Char × Option String)) := do
    let mut modes : List Char := []
    let mut acc : List (Char × Option String) := []
    let mut last : Option Char := none
    let mut done := false
    for a in args do
      if done then continue
      if !a.startsWith "-" || a == "-" then
        acc := (last.getD 'f', some a) :: (if last.isSome then acc.drop 1 else acc)
        done := last.isNone
        last := none
      else if a == "--" then last := none
      else
        let letters := (a.drop 1).toString.toList
        let ahead := letters.takeWhile ("SHa".toList.contains ·)
        let known := ahead ++ ((letters.drop ahead.length).take 1).filter (fun c => (kinds.lookup c).isSome)
        let after := String.ofList (letters.drop known.length)
        let wants := (known.filter (fun c => (kinds.lookup c).isSome)).reverse
        modes := modes ++ known.filter ("SHa".toList.contains ·)
        acc := wants.map (·, none) ++ acc
        last := wants.head?
        if !after.isEmpty then
          if last.isNone then
            throw s!"ulimit: -{after.take 1}: invalid option\nulimit: usage: ulimit [-SHacdefilmnpqrstuvxR] [limit]"
          acc := (last.getD 'f', some after) :: acc.drop 1
          last := none
    pure (modes, acc.reverse)
  read (kind : Nat) : IO (Nat × Nat) :=
    if kind == 99 then pure (4096, 4096) else withWords [0, 0] fun page => do
      let _ ← Posix.syscall6 302 0 (USize.ofNat kind) 0 page 0 0
      let b ← peek page 16
      let at_ := fun (i : Nat) => (le32 b i).toNat + (le32 b (i + 4)).toNat * 4294967296
      pure (at_ 0, at_ 8)
  limits (args : List String) : IO EvalResult := do
    match asked args with
    | .error e => pure (errRes e 2)
    | .ok (modes, wanted) =>
      let whole := modes.contains 'a'
      let wanted := if whole then kinds.map (fun k => (k.1, none)) else if wanted.isEmpty then [('f', none)] else wanted
      let endless : Nat := 18446744073709551615
      let mut out := ""
      for (c, value) in wanted do
        let some (kind, unit, title, name) := kinds.lookup c | continue
        let (soft, hard) ← read kind
        match value with
        | none =>
          let v := if modes.contains 'H' then hard else soft
          let text := if v == endless then "unlimited" else toString (v / unit)
          out := out ++ (if wanted.length > 1 then title ++ " " else "") ++ text ++ "\n"
        | some v =>
          let next : Option Nat := match v with
            | "unlimited" => some endless
            | "hard" => some hard
            | "soft" => some soft
            | _ => v.toNat?.map (· * unit)
          let some n := next | return { errRes s!"ulimit: {v}: invalid number" with stdout := out }
          if n > endless then return { errRes s!"ulimit: {v}: limit out of range" with stdout := out }
          let both := !modes.contains 'S' && !modes.contains 'H'
          let failed ← if kind == 99 then pure true else
            withWords [if both || modes.contains 'S' then n else soft, if both || modes.contains 'H' then n else hard] fun page => do
              pure ((← Posix.syscall6 302 0 (USize.ofNat kind) page 0 0 0) != 0)
          if failed then
            let why := if kind == 99 || n > hard then (if kind == 99 then "Invalid argument" else "Operation not permitted") else "Invalid argument"
            return { errRes s!"ulimit: {name}: cannot modify limit: {why}" with stdout := out }
      pure (okRes out)

def isIfsWsChar (ifs : String) (c : Char) : Bool :=
  (c == ' ' || c == '\t' || c == '\n') && ifs.toList.contains c

def isIfsChar (ifs : String) (c : Char) : Bool :=
  ifs.toList.contains c

def trimLeadingIfsWs (ifs : String) : List Char → List Char
  | [] => []
  | c :: rest => if isIfsWsChar ifs c then trimLeadingIfsWs ifs rest else c :: rest

def trimTrailingIfsWs (ifs : String) (cs : List Char) : List Char :=
  (trimLeadingIfsWs ifs cs.reverse).reverse

def readFieldStep (ifs : String) (rawMode : Bool) : List Char → List Char → String × List Char
  | [], acc => (String.ofList acc.reverse, [])
  | '\\' :: c :: rest, acc =>
    if rawMode then
      if isIfsChar ifs '\\' then
        let rest1 := trimLeadingIfsWs ifs (c :: rest)
        (String.ofList acc.reverse, rest1)
      else
        readFieldStep ifs rawMode (c :: rest) ('\\' :: acc)
    else
      readFieldStep ifs rawMode rest (c :: acc)
  | c :: rest, acc =>
    if isIfsChar ifs c then
      let rest1 := trimLeadingIfsWs ifs rest
      let rest2 :=
        if isIfsWsChar ifs c then
          match rest1 with
          | d :: ds => if isIfsChar ifs d && !isIfsWsChar ifs d then trimLeadingIfsWs ifs ds else rest1
          | [] => []
        else rest1
      (String.ofList acc.reverse, rest2)
    else
      readFieldStep ifs rawMode rest (c :: acc)

def unescapeReadChars (rawMode : Bool) : List Char → List Char → List Char
  | [], acc => acc.reverse
  | '\\' :: c :: rest, acc =>
    if rawMode then unescapeReadChars rawMode (c :: rest) ('\\' :: acc)
    else unescapeReadChars rawMode rest (c :: acc)
  | c :: rest, acc => unescapeReadChars rawMode rest (c :: acc)

def splitReadFields (ifs : String) (rawMode : Bool) (nVars : Nat) (line : String) : List String :=
  let start := trimLeadingIfsWs ifs line.toList
  let rec go : Nat → List Char → List String
    | 0, _ => []
    | 1, cs =>
      let (field, rest) := readFieldStep ifs rawMode cs []
      if rest.isEmpty then [field] else
      let trimmed := trimTrailingIfsWs ifs cs
      [String.ofList (unescapeReadChars rawMode trimmed [])]
    | k + 1, cs =>
      if cs.isEmpty then "" :: go k []
      else
        let (field, rest) := readFieldStep ifs rawMode cs []
        field :: go k rest
  let rec all : Nat → List Char → List String
    | f + 1, c :: cs =>
      let (field, rest) := readFieldStep ifs rawMode (c :: cs) []
      field :: all f rest
    | _, _ => []
  if nVars == 0 then all start.length start else go nVars start

def parseReadFlags : List String → Bool × List String
  | "-r" :: rest =>
    let (_, vars) := parseReadFlags rest
    (true, vars)
  | "-p" :: _ :: rest => parseReadFlags rest
  | "--" :: rest => (false, rest)
  | xs => (false, xs)

inductive GetoptsOutcome where
  | ok (opt : String) (optarg : Option String) (nextIdx : Nat) (nextPos : Nat)
  | err (opt : String) (optarg : Option String) (msg : String) (nextIdx : Nat) (nextPos : Nat)
  | done (nextIdx : Nat)
  deriving DecidableEq

def findOptSpec (spec : List Char) (ch : Char) : Option Bool :=
  match spec with
  | [] => none
  | c :: ':' :: rest =>
    if c == ch then some true else findOptSpec rest ch
  | c :: rest =>
    if c == ch then some false else findOptSpec rest ch

def getoptsStep (optstring : String) (args : List String) (optind optpos : Nat) : GetoptsOutcome :=
  let (silent, spec) :=
    match optstring.toList with
    | ':' :: rest => (true, rest)
    | xs => (false, xs)
  if optind < 1 || optind > args.length then
    .done optind
  else
    match args[optind - 1]? with
    | none => .done optind
    | some curArg =>
      match curArg.toList with
      | ['-', '-'] => .done (optind + 1)
      | '-' :: chars@(_ :: _) =>
        match chars[optpos]? with
        | none => .done optind
        | some ch =>
          match findOptSpec spec ch with
          | some false =>
            if optpos + 1 < chars.length then
              .ok (String.singleton ch) none optind (optpos + 1)
            else
              .ok (String.singleton ch) none (optind + 1) 0
          | some true =>
            if optpos + 1 < chars.length then
              .ok (String.singleton ch) (some (String.ofList (chars.drop (optpos + 1)))) (optind + 1) 0
            else
              match args[optind]? with
              | some val =>
                .ok (String.singleton ch) (some val) (optind + 2) 0
              | none =>
                if silent then
                  .err ":" (some (String.singleton ch)) "" (optind + 1) 0
                else
                  .err "?" none s!"getopts: option requires an argument -- {ch}\n" (optind + 1) 0
          | none =>
            let (nIdx, nPos) :=
              if optpos + 1 < chars.length then (optind, optpos + 1)
              else (optind + 1, 0)
            if silent then
              .err "?" (some (String.singleton ch)) "" nIdx nPos
            else
              .err "?" none s!"getopts: illegal option -- {ch}\n" nIdx nPos
      | _ => .done optind

def setExtraFd (fds : List (Nat × String × Bool)) (fd : Nat) (path : String) (app : Bool) :
    List (Nat × String × Bool) :=
  match fds with
  | [] => [(fd, path, app)]
  | (k, p, a) :: rest =>
    if k == fd then (fd, path, app) :: rest
    else (k, p, a) :: setExtraFd rest fd path app

def removeExtraFd (fds : List (Nat × String × Bool)) (fd : Nat) : List (Nat × String × Bool) :=
  fds.filter (fun (k, _, _) => k != fd)

def lookupExtraFd (extra : List (Nat × String × Bool)) (persistent : List (Nat × String))
    (fd : Nat) : Option (String × Bool) :=
  match extra.find? (fun (k, _, _) => k == fd) with
  | some (_, p, a) => some (p, a)
  | none =>
    match lookupNatAssoc fd persistent with
    | some p => some (p, true)
    | none => none

def persistRedirsFds (s : ReplState) (rr : ResolvedRedirs) : ReplState :=
  let s1 := rr.closedFds.foldl (fun st fd => closeFdPath st fd) s
  rr.extraFds.foldl (fun st (fd, p, _) => setFdPath st fd p) s1

def signalText (sig : Nat) : String :=
  match sig with
  | 1 => "Hangup"
  | 2 => "Interrupt"
  | 3 => "Quit"
  | 6 => "Aborted"
  | 9 => "Killed"
  | 10 => "User defined signal 1"
  | 11 => "Segmentation fault"
  | 12 => "User defined signal 2"
  | 13 => "Broken pipe"
  | 14 => "Alarm clock"
  | 15 => "Terminated"
  | _ => s!"Signal {sig}"

def jobStatusText (j : JobEntry) : String :=
  match j.status with
  | .running => "Running"
  | .stopped => "Stopped"
  | .done ec =>
    match j.members.getLast? with
    | some (_, some st) =>
      if st % 128 != 0 then signalText (st % 128) ++ (if st % 256 ≥ 128 then " (core dumped)" else "")
      else if ec == 0 then "Done" else s!"Exit {ec}"
    | _ => if ec == 0 then "Done" else s!"Exit {ec}"

def formatJobLine (j : JobEntry) (mark : String := "+") (width : Nat := 24) : String :=
  let text := jobStatusText j
  let tail := match j.status with | .running => " &" | _ => ""
  "[" ++ toString j.id ++ "]" ++ mark ++ "  " ++ text.pushn ' ' (width - text.length) ++ j.cmd ++ tail

def formatJobs (jobs : List JobEntry) : List String :=
  let cur := (currentJob jobs).map (·.id)
  let prev := ((jobs.filter (fun j => some j.id != cur)).reverse.find? (!·.aged)).map (·.id)
  jobs.map (fun j => formatJobLine j (if some j.id == cur then "+" else if some j.id == prev then "-" else " ") 27)

def parseCommandFlags : List String → Bool × Bool × Bool × List String
  | "--" :: rest => (false, false, false, rest)
  | "-v" :: rest =>
    let (_, cv, p, r) := parseCommandFlags rest
    (true, cv, p, r)
  | "-V" :: rest =>
    let (v, _, p, r) := parseCommandFlags rest
    (v, true, p, r)
  | "-p" :: rest =>
    let (v, cv, _, r) := parseCommandFlags rest
    (v, cv, true, r)
  | flag :: rest =>
    let cs := flag.toList
    match cs with
    | '-' :: tail@(_ :: _) =>
      if tail.all (fun c => c == 'v' || c == 'V' || c == 'p') then
        let (v, cv, p, r) := parseCommandFlags rest
        (v || tail.contains 'v', cv || tail.contains 'V', p || tail.contains 'p', r)
      else
        (false, false, false, flag :: rest)
    | _ =>
      (false, false, false, flag :: rest)
  | [] => (false, false, false, [])

def formatUmaskSym (m : Nat) : String :=
  let v := m % 512
  let perms := fun (bits : Nat) =>
    (if bits &&& 4 == 0 then "r" else "") ++
    (if bits &&& 2 == 0 then "w" else "") ++
    (if bits &&& 1 == 0 then "x" else "")
  s!"u={perms ((v / 64) % 8)},g={perms ((v / 8) % 8)},o={perms (v % 8)}"

def jobExit (j : JobEntry) : Int :=
  let codes := j.members.map (fun (_, st) => exitOfStatus (st.getD 0))
  if j.pipefail then codes.foldl (fun acc c => if c != 0 then c else acc) 0 else codes.getLastD 0

def noteJobStatus (pid status : Nat) (j : JobEntry) : JobEntry :=
  if !j.members.any (fun m => m.1 == pid && m.2.isNone) then j
  else if status == 0xffff then { j with status := .running }
  else if status % 256 == 127 then (if j.group then { j with status := .stopped, stopSig := status / 256 } else j)
  else
    let done := { j with members := j.members.map (fun (p, st) => (p, if p == pid then some status else st)) }
    if done.members.all (·.2.isSome) then { done with status := .done (jobExit done) } else done

def noteStatus (s : ReplState) (r : Nat × Nat) : ReplState :=
  if s.jobs.isEmpty then s else { s with jobs := s.jobs.map (noteJobStatus r.1 r.2) }

def pollMember (block : Bool) (s : ReplState) (pid : Nat) : IO ReplState := do
  match ← childState pid block with
  | .same => pure s
  | .changed st => pure (noteStatus s (pid, st))
  | .gone => pure (noteStatus s (pid, 127 * 256))

def pendingMembers (j : JobEntry) : List Nat :=
  if j.foreign then [] else j.members.filterMap (fun m => if m.2.isNone then some m.1 else none)

def settleJobs (s : ReplState) : IO ReplState :=
  (s.jobs.flatMap pendingMembers).foldlM (pollMember false) s

def pendingSubs (s : ReplState) : List Nat :=
  if s.jobs.any (fun j => j.sub && !(pendingMembers j).isEmpty) then s.jobs.flatMap pendingMembers else []

def settleSubs (s : ReplState) : IO ReplState := do
  if !s.jobs.any (fun j => j.sub && !j.aged && !j.foreign) then return s
  let jobs := s.jobs.map (fun j => if j.sub && j.status.isDone then { j with aged := true } else j)
  (jobs.flatMap (fun j => if j.sub then pendingMembers j else [])).foldlM (pollMember false) { s with jobs := jobs }

def awaitMember (s : ReplState) (pid : Nat) (stops : Bool) : IO ReplState := do
  let others := (pendingSubs s).filter (· != pid)
  if others.isEmpty then return ← pollMember true s pid
  let seen ← reapUntil [pid] others stops
  let s := seen.foldl noteStatus s
  if seen.any (·.1 == pid) then pure s else pollMember true s pid

def signalJob (j : JobEntry) (sig : Nat) : IO Bool := do
  let ok ←
    if j.group then
      sendSignal (0 - USize.ofNat ((j.members.head?.map (·.1)).getD j.pid)) sig
    else
      (pendingMembers j).foldlM (fun ok pid => do pure ((← sendSignal (USize.ofNat pid) sig) && ok)) true
  if j.group && (sig == 1 || sig == 15) then
    if let .stopped := j.status then
      let _ ← sendSignal (0 - USize.ofNat j.pid) 18
  pure ok

def trapSignals (s : ReplState) : List (Nat × String) :=
  s.traps.filterMap (fun (k, cmd) =>
    match parseKillSig k with
    | some (_, n) => if n == 0 || [4, 7, 8, 9, 11, 17, 19].contains n then none else some (n, cmd)
    | none => none)

def intMask (s : ReplState) : Nat :=
  if s.x.session == .none || (trapSignals s).lookup 2 == some "" then 0 else signalBit 2

def trappedSignal (s : ReplState) : IO (Option Nat) :=
  let mask := if s.x.session == .prompt then intMask s ||| (s.x.sigMask &&& (signalBit 2 ^^^ s.x.sigMask)) else if s.x.session != .none then intMask s else if s.x.holdTraps then 0 else s.x.sigMask
  if mask == 0 then pure none else pendingSignal mask

def waitForJob (s : ReplState) (j : JobEntry) : IO (ReplState × Int × String × String) := do
  let mut st := s
  repeat
    if s.x.sigMask != 0 then
      st ← settleJobs st
      if let some sig ← trappedSignal st then return (st, Int.ofNat (128 + sig), "", "")
    let some cur := st.jobs.reverse.find? (·.pid == j.pid) | match j.status with | .done ec => return (st, ec, "", "") | _ => break
    match cur.status, pendingMembers cur with
    | .done ec, _ =>
      return ({ st with jobs := st.jobs.map (fun k => if k.pid == j.pid then { k with id := 0, aged := k.aged || k.sub } else k) }, ec, "", "")
    | _, [] => break
    | .stopped, pid :: _ =>
      if cur.group then return (st, Int.ofNat (128 + cur.stopSig), "", "")
      st ← pollMember true st pid
    | .running, pid :: _ =>
      if s.x.sigMask != 0 then IO.sleep 5
      else st ← awaitMember st pid cur.group
  pure (st, 0, "", "")

def nextFreeJobId (s : ReplState) : Nat :=
  s.jobs.foldl (fun m j => max m j.id) 0 + 1

def waitNextJob (s : ReplState) (js : List JobEntry) : IO (ReplState × Int × Option Nat) := do
  let pids := (js.filter (fun j => j.id != 0 || (j.sub && !j.aged))).map (·.pid)
  let mut st := s
  repeat
    st ← settleJobs st
    let live := st.jobs.filter (fun j => pids.contains j.pid)
    if let some j := live.find? (·.status.isDone) then
      let (s', ec, _, _) ← waitForJob st j
      return (s', ec, some j.pid)
    if let some sig ← trappedSignal st then return (st, Int.ofNat (128 + sig), none)
    if live.all (fun j => (pendingMembers j).isEmpty) then return (st, 127, none)
    IO.sleep 5
  pure (st, 127, none)

structure WaitOpts where
  next : Bool := false
  pidVar : Option String := none
  specs : List String := []

def parseWaitArgs (o : WaitOpts) : List String → WaitOpts
  | "-n" :: rest => parseWaitArgs { o with next := true } rest
  | "-f" :: rest => parseWaitArgs o rest
  | "-p" :: v :: rest => parseWaitArgs { o with pidVar := some v } rest
  | "--" :: rest => { o with specs := rest }
  | rest => { o with specs := rest }

def evalWait (s : ReplState) (args : List String) : IO (ReplState × EvalResult) := do
  let o := parseWaitArgs {} args
  let done := fun (st : ReplState) (ec : Int) (pid : Option Nat) =>
    let st' := match o.pidVar, pid with
      | some v, some p => assignShellVar st v (toString p)
      | _, _ => st
    (st', ({ ok := ec == 0, exitCode := ec, stdout := "", stderr := "" } : EvalResult))
  if o.next then
    let js := if o.specs.isEmpty then s.jobs else o.specs.filterMap (parseJobSpec s)
    let (st, ec, pid) ← waitNextJob s js
    return done st ec pid
  if o.specs.isEmpty then
    let mut st := s
    for j in s.jobs do
      if !j.sub || s.lastBgPid == some j.pid then st := (← waitForJob st j).1
    st := { st with jobs := st.jobs.filter (fun j => !(j.sub && j.status.isDone)), x.place.subExits := [] }
    return done st (((← trappedSignal st).map (fun sig => Int.ofNat (128 + sig))).getD 0) none
  let mut st := s
  let mut last : Int := 0
  let mut err := ""
  let mut pid : Option Nat := none
  for spec in o.specs do
    match parseJobSpec st spec with
    | none =>
      err := err ++ s!"wait: {spec}: no such job\n"
      last := 127
    | some j =>
      let (st', ec, _, _) ← waitForJob st j
      st := st'
      last := ec
      pid := some j.pid
  let (st', r) := done st last pid
  return (st', { r with stderr := err })
where
  disowned (s : ReplState) (args : List String) : IO (ReplState × EvalResult) := do
    let specs := args.dropWhile (·.startsWith "-")
    let flags := args.take (args.length - specs.length)
    if flags.any (fun a => !["-a", "-r", "-ar", "-ra", "-h", "--"].contains a) then
      return (s, errRes s!"disown: {String.intercalate " " flags}: invalid option\ndisown: usage: disown [-h] [-ar] [jobspec ... | pid ...]" 2)
    let drop := fun (st : ReplState) (gone : JobEntry → Bool) =>
      if flags.contains "-h" then st else { st with jobs := st.jobs.filter (fun j => !gone j) }
    let shown := fun (j : JobEntry) => j.id != 0 && !j.foreign
    if specs.isEmpty && !flags.isEmpty && flags != ["-h"] && flags != ["--"] then
      let running := flags.any (·.contains 'r')
      return (drop s (fun j => shown j && (!running || j.status matches .running)), okRes)
    let mut st := s
    let mut err := ""
    for spec in (if specs.isEmpty then ["%%"] else specs) do
      match parseJobSpec st spec with
      | some j =>
        if j.id == 0 then err := err ++ s!"disown: {spec}: no such job\n"
        else st := drop st (fun k => k.pid == j.pid && k.id == j.id)
      | none => err := err ++ s!"disown: {if specs.isEmpty then "current" else spec}: no such job\n"
    pure (st, if err.isEmpty then okRes else errRes err)

def withTerminal {α : Type} (act : IO α) : IO α := do
  let tty ← try pure (some (← openHigh "/dev/tty" .readWrite)) catch _ => pure none
  match tty with
  | none => act
  | some fd =>
    try
      withSavedFds [1, 2] do
        let _ ← Posix.dup2 fd 1
        let _ ← Posix.dup2 fd 2
        act
    finally
      closeFd fd

def endingSignals : List Nat := [1, 2, 10, 12, 13, 14, 15, 24, 25, 26, 27, 29, 31]

def endingMask (s : ReplState) : Nat :=
  let kept := if s.x.inner then s.x.fatalMask else 0
  let sigs := trapSignals s
  if (s.x.inner && s.x.jobPid == 0) || !(getTrap s "EXIT").any (!·.isEmpty) then kept
  else (endingSignals.filter (fun n =>
      (sigs.lookup n).isNone && !(s.x.ignored.getD 0).testBit (n - 1) && (n != 2 || s.x.session == .none))).foldl
    (fun m n => m ||| signalBit n) kept

def signalMask (s : ReplState) : Nat :=
  let caught := ((trapSignals s).filter (!·.2.isEmpty)).map (·.1)
  caught.foldl (fun m n => m ||| signalBit n) (endingMask s)

def abortEval (code : Int) (s : ReplState) : ReplState × EvalResult :=
  ({ s with lastExit := code, x.abort := some code },
   { ok := false, exitCode := code, stdout := "", stderr := "", shouldExit := true, flow := .exit code })
where
  leaves (s : ReplState) (cmd : String) (args : List String) : ReplState × EvalResult :=
    if cmd == "return" then
      if s.x.callNames.isEmpty then (s, errRes "return: can only `return' from a function or sourced script" 2)
      else match args with
        | [] => (s, { ok := s.lastExit == 0, exitCode := s.lastExit, stdout := "", stderr := "", flow := .ret s.lastExit })
        | cs :: _ => match cs.toInt? with
          | some c => (s, { ok := s.lastExit == 0, exitCode := s.lastExit, stdout := "", stderr := "", flow := .ret (c % 256) })
          | none => (s, { errRes s!"return: {cs}: numeric argument required" 2 with flow := .ret 2 })
    else if s.x.loops == 0 then
      (s, { okRes with stderr := s!"{cmd}: only meaningful in a `for', `while', or `until' loop\n" })
    else
      let flow := fun (n : Nat) => if cmd == "break" then Flow.brk (min n s.x.loops) else Flow.cont (min n s.x.loops)
      match args with
      | [] => (s, { okRes with flow := flow 1 })
      | ns :: _ => match ns.toInt? with
        | none => (s, { errRes s!"{cmd}: {ns}: numeric argument required" 128 with shouldExit := true, flow := .exit 128 })
        | some n =>
          if n < 1 then (s, { errRes s!"{cmd}: {ns}: loop count out of range" with flow := .brk s.x.loops })
          else (s, { okRes with flow := flow n.toNat })

def watchChild (pid fatal : Nat) (others : List Nat := []) : IO Int := do
  if fatal == 0 then return ← waitPid (UInt32.ofNat pid)
  repeat
    if let .changed st ← childState pid false then
      if st % 256 != 127 && st != 0xffff then return exitOfStatus st
    if let some sig ← pendingSignal fatal then return Int.ofNat (128 + sig)
    awaitChild pid fatal others
  pure 127

def watchPlain (s : ReplState) (fatal : Nat) (codes : List (Nat × Int)) : List Nat → IO (ReplState × List Int)
  | [] => pure (s, codes.reverse.map (·.2))
  | pid :: rest => do
    let code ← watchChild pid fatal
    watchPlain s fatal ((pid, code) :: codes) rest

def watchChildren (s : ReplState) (fatal : Nat) (pids : List Nat) : IO (ReplState × List Int) := do
  let mut st := s
  if (pendingSubs s).isEmpty then return ← watchPlain s fatal [] pids
  if fatal == 0 then
    let seen ← reapUntil pids (pendingSubs s)
    st := seen.foldl noteStatus st
    let codes ← pids.mapM fun pid =>
      match seen.lookup pid with
      | some status => pure (exitOfStatus status)
      | none => waitPid (UInt32.ofNat pid)
    return (st, codes)
  let mut codes := []
  for pid in pids do
    let mut code := none
    repeat
      st ← settleSubs st
      if let .changed status ← childState pid false then
        if status % 256 != 127 && status != 0xffff then code := some (exitOfStatus status)
      if code.isNone then
        if let some sig ← pendingSignal fatal then code := some (Int.ofNat (128 + sig))
      if code.isSome then break
      awaitChild pid fatal (pendingSubs st)
    codes := code.getD 127 :: codes
  pure (st, codes.reverse)

def watchMask (s : ReplState) : Nat :=
  if s.x.fatalMask.testBit 1 then s.x.fatalMask ^^^ 2 else s.x.fatalMask

def readMask (s : ReplState) : Nat :=
  s.x.fatalMask ||| (if (trapSignals s).any (·.1 == 2) && !s.x.holdTraps then 0 else intMask s)

def childEnded (s : ReplState) (code : Int) : IO Unit := do
  if (s.x.session == .command || s.x.fatalMask.testBit 1) && code != 130 then
    let _ ← takeSignal (readMask s &&& signalBit 2)

def jobControl (s : ReplState) : Bool :=
  s.x.session == .prompt

def interrupted (s : ReplState) : ReplState × EvalResult :=
  if s.x.looping || (trapSignals s).all (·.1 != 2) then abortEval 130 s
  else (s, { ok := false, exitCode := 130, stdout := "", stderr := "" })

def awaitForeground (s : ReplState) (pid : Nat) : IO (ReplState × EvalResult) := do
  let find := fun (st : ReplState) => st.jobs.reverse.find? (·.pid == pid)
  let mut st := s
  repeat
    match (find st).map (fun (j : JobEntry) => (j.status, pendingMembers j)) with
    | some (JobStatus.running, member :: _) =>
      if s.x.fatalMask == 0 then st ← awaitMember st member true
      else
        st ← settleSubs (← pollMember false st member)
        if (← pendingSignal s.x.fatalMask).isSome then break
        IO.sleep 5
    | _ => break
  takeTerminal
  match find st with
  | some j =>
    if j.status matches .stopped then
      return (st, { ok := false, exitCode := Int.ofNat (128 + j.stopSig), stdout := formatJobLine j ++ "\n", stderr := "" })
    let codes := j.members.map (fun (_, status) => exitOfStatus (status.getD 0))
    let ended := { st with jobs := st.jobs.filter (·.pid != pid) }
    if j.members.any (fun (_, status) => status.any (· % 128 == 2)) then
      let (st', res) := interrupted ended
      return (st', { res with codes := codes })
    let code := jobExit j
    pure (ended, { ok := code == 0, exitCode := code, stdout := "", stderr := "", codes := codes })
  | none => pure (st, errRes "" 127)

def runForeground (s : ReplState) (src : String) (fork : (Nat → IO Unit) → IO (List UInt32)) :
    IO (ReplState × EvalResult) := do
  let outs ← claimCaptures false
  try
    let pids ← fork fun leader => do
      enterForeground leader
      for (fd, own) in outs do
        let _ ← Posix.dup2 own fd
    let members := pids.map (·.toNat)
    let leader := members.headD 0
    for pid in members do setGroup pid leader
    giveTerminal leader
    let job := members.getLastD 0
    let (st, _) := addJob { s with nextJobId := nextFreeJobId s } job src .running (members.map (·, none)) s.pipefail true
    awaitForeground { st with lastBgPid := s.lastBgPid } job
  finally
    for (_, own) in outs do closeFd own

def cmdDisplayStr (cmd : String) (args : List String) : String :=
  if args.isEmpty then cmd else cmd ++ " " ++ String.intercalate " " args

def evalExternal (s : ReplState) (cmdEnv : List (String × String))
    (cmd : String) (args : List String) : IO (ReplState × EvalResult) := do
  if s.x.sigMask == 0 then
    let others := pendingSubs s
    if others.isEmpty then return (s, ← spawnExternal s cmdEnv cmd args)
    let seen ← IO.mkRef []
    let res ← spawnExternal s cmdEnv cmd args do seen.set (← reapUntil [] others)
    return ((← seen.get).foldl noteStatus s, res)
  let child := do
    defaultSigpipe ((trapSignals s).lookup 13 == some "")
    let res ← spawnExternal { s with x.sigMask := 0, x.session := .none, x.execTail := true, x.quitOff := hidesQuit s, traps := [] } cmdEnv cmd args
    writeErr (encode res.stderr)
    pure res.exitCode
  if jobControl s then
    return ← runForeground s (cmdDisplayStr cmd args) fun enter => do pure [← forkChild (do enter 0; child)]
  let pid ← forkChild child
  let (s, codes) ← watchChildren s (watchMask s) [pid.toNat]
  let code := codes.headD 127
  childEnded s code
  pure (s, { ok := code == 0, exitCode := code, stdout := "", stderr := "" })

def evalExternalState (s : ReplState) (cmdEnv : List (String × String))
    (cmd : String) (args : List String) (stdinOpt : Option String) : IO (ReplState × EvalResult) := do
  if shouldInheritTty s.interactiveTty stdinOpt cmd then withTerminal do
    match s.sandboxRoot with
    | some root =>
      match checkSandboxTarget root s.cwd with
      | .error e => return (s, errRes s!"{cmd}: {e}" 126)
      | .ok normCwd =>
        let cwdSymOk ← checkExistingSymlinkInside root normCwd
        if !cwdSymOk then
          return (s, errRes s!"{cmd}: sandbox violation: cwd escapes '{root}' via symlink" 126)
      if cmd.contains '/' then
        match ← resolveSandboxPath s cmd with
        | .error e => return (s, errRes s!"{cmd}: {e}" 126)
        | .ok _ => pure ()
    | none => pure ()
    if (← findInPathExt cmdEnv cmd s.sandboxRoot s.cwd).isNone then
      return (s, errRes s!"{cmd}: command not found" 127)
    evalExternal s cmdEnv cmd args
  else
    let (s', res) ← evalExternal s cmdEnv cmd args
    pure (← settleJobs s', res)

def defaultEvalFuel : Nat := 16384

def mergeResult (prev cur : EvalResult) : EvalResult :=
  { ok := cur.ok
    exitCode := cur.exitCode
    stdout := prev.stdout ++ cur.stdout
    stderr := prev.stderr ++ cur.stderr
    shouldExit := prev.shouldExit || cur.shouldExit
    didReset := prev.didReset || cur.didReset
    flow := cur.flow }

def applyNeg (neg : Bool) (s : ReplState) (res : EvalResult) : ReplState × EvalResult :=
  if neg then
    let code : Int := if res.exitCode == 0 then 1 else 0
    (setLastExit s code, { res with ok := code == 0, exitCode := code })
  else
    (s, res)

def keepAbort (outer inner : ReplState) : ReplState :=
  { outer with x.abort := (if inner.x.discard then none else inner.x.abort) <|> outer.x.abort, x.killedBy := max inner.x.killedBy outer.x.killedBy,
               x.prior := inner.x.prior <|> outer.x.prior }

def limitHit (s : ReplState) : IO ReplState := do
  writeErr "leash: maximum nesting depth exceeded\n".toUTF8
  pure (abortEval 1 s).1

def enforceAbort (r : ReplState × EvalResult) : ReplState × EvalResult :=
  match r.1.x.abort with
  | none => r
  | some c => (setLastExit r.1 c, { r.2 with ok := false, exitCode := c, shouldExit := true, flow := .exit c })

@[noinline] def setExt (s : ReplState) (f : ShellExt → ShellExt) : ReplState := { s with x := f s.x }

theorem setExt_undone (s : ReplState) (f g : ShellExt → ShellExt) (h : g (f s.x) = s.x) :
    setExt (setExt s f) g = s := by
  show { s with x := g (f s.x) } = s
  rw [h]

def fault (s : ReplState) (e : String) (status : Int := 1) : ReplState × EvalResult :=
  if s.x.abort.isSome then enforceAbort (s, errRes e)
  else
    let top := s.x.oneShot && !s.x.inner
    let leaves := (e.startsWith "\x01" && s.x.session != .prompt) || (e.startsWith "\x02" && top)
    let code := if e.startsWith "\x01" && top && !s.errexit then 127 else if leaves then 1 else status
    ({ s with lastExit := code, x.abort := some code, x.discard := s.x.inner || !leaves },
     { errRes e code with shouldExit := true, flow := .exit code })

def arithFault (s : ReplState) (e : String) : ReplState × EvalResult :=
  if tagged e || s.x.abort.isSome then fault s e else (setLastExit s 1, errRes e)

theorem arithFault_fails (s : ReplState) (e : String) (h : (tagged e || s.x.abort.isSome) = false) : (arithFault s e).2.exitCode = 1 := by
  simp [arithFault, h, errRes]

def settleFault (r : ReplState × EvalResult) : ReplState × EvalResult :=
  let (s, res) := r
  if s.x.discard && !s.x.inner then
    ({ s with x.abort := none, x.discard := false }, { res with shouldExit := false, flow := .none })
  else r

def scmdHandlesOwnErrexit : SCmd → Bool
  | .at _ _ c => scmdHandlesOwnErrexit c
  | .andOr _ (_ :: _) => true
  | .ifC _ _ => true
  | .whileC _ _ _ => true
  | .timed _ body => scmdHandlesOwnErrexit body
  | .forC _ _ _ => true
  | .forArith _ _ _ _ => true
  | .caseC _ _ => true
  | .pipe true _ => true
  | .seq _ | .group _ => true
  | .redir c _ => scmdHandlesOwnErrexit c
  | _ => false

@[inline] def errexitEnds (supp : Bool) (c : SCmd) (r : ReplState × EvalResult) : ReplState × EvalResult :=
  if r.1.errexit && r.2.exitCode != 0 && !supp && !r.2.shouldExit && r.2.flow == .none && !scmdHandlesOwnErrexit c then
    (r.1, { r.2 with shouldExit := true, flow := .exit r.2.exitCode })
  else r

def runLines {m : Type → Type} [Monad m] (run : ReplState → SCmd → m (ReplState × EvalResult)) (tail : Bool) :
    ReplState → EvalResult → List SCmd → m (ReplState × EvalResult)
  | s, acc, [] => pure (s, acc)
  | s, acc, c :: rest => do
    let r ← run (if tail && rest.isEmpty then { s with x.execTail := true } else s) c
    let r := settleFault r
    let (s1, r1) := errexitEnds r.1.x.calm c r
    if r1.shouldExit || r1.flow != .none || s1.x.abort.isSome then pure (s1, mergeResult acc r1)
    else runLines run tail s1 (mergeResult acc r1) rest

theorem errexitEnds_stops (c : SCmd) (r : ReplState × EvalResult) (on : r.1.errexit = true) (bad : r.2.exitCode ≠ 0)
    (going : r.2.shouldExit = false) (plain : r.2.flow = .none) (leaf : scmdHandlesOwnErrexit c = false) :
    errexitEnds false c r = (r.1, { r.2 with shouldExit := true, flow := .exit r.2.exitCode }) := by
  have h : (Flow.none == Flow.none) = true := rfl
  simp [errexitEnds, on, bad, going, plain, leaf, h]

theorem errexitEnds_keeps (supp : Bool) (c : SCmd) (r : ReplState × EvalResult)
    (h : r.1.errexit = false ∨ r.2.exitCode = 0 ∨ supp = true) : errexitEnds supp c r = r := by
  rcases h with h | h | h <;> simp [errexitEnds, h]

theorem a_failed_line_ends_the_script (run : ReplState → SCmd → ReplState × EvalResult) (s : ReplState) (acc : EvalResult)
    (c : SCmd) (rest : List SCmd) (r : ReplState × EvalResult) (ran : settleFault (run s c) = r) (on : r.1.errexit = true)
    (calm : r.1.x.calm = false) (bad : r.2.exitCode ≠ 0) (going : r.2.shouldExit = false) (plain : r.2.flow = .none)
    (leaf : scmdHandlesOwnErrexit c = false) :
    runLines (m := Id) run false s acc (c :: rest) =
      (r.1, mergeResult acc { r.2 with shouldExit := true, flow := .exit r.2.exitCode }) := by
  have e := errexitEnds_stops c r on bad going plain leaf
  subst ran
  simp only [runLines, Bool.false_and, Bool.false_eq_true, ite_false, bind, pure, calm, e, Bool.true_or, ite_true]

def evalLines {m : Type → Type} [Monad m] (run : ReplState → SCmd → m (ReplState × EvalResult))
    (s : ReplState) (cmds : List SCmd) : m (ReplState × EvalResult) :=
  runLines run s.x.execTail (if s.x.execTail then { s with x.execTail := false } else s) okRes cmds

def landed (r : ReplState × EvalResult) : ReplState × EvalResult :=
  match r.2.flow with
  | .ret c => (setLastExit r.1 c, { r.2 with ok := c == 0, exitCode := c })
  | _ => r

def finishSubshell (outer subAfter : ReplState) (res : EvalResult) : ReplState × EvalResult :=
  (setLastExit (keepAbort outer subAfter) subAfter.lastExit, { res with flow := .none, shouldExit := false })

def finishCmdSub (outer : ReplState) (res : EvalResult) : String × ReplState :=
  (trimTrailingNewlines res.stdout, setLastExit outer res.exitCode)

def assignOnlyExit (hasSub : Bool) (lastExit : Int) : Int :=
  if hasSub then lastExit else 0

@[inline] def evalSeqM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (s : ReplState) : List SCmd → m (ReplState × EvalResult)
  | [] => pure (s, okRes)
  | [c] => evalOne s c
  | c :: rest => do
    let (s1, r1) ← evalOne s c
    if r1.flow != .none then
      pure (s1, r1)
    else
      let (s2, r2) ← evalSeqM evalOne s1 rest
      pure (s2, mergeResult r1 r2)

@[inline] def evalAndOrTailM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (s : ReplState) (acc : EvalResult) : List (Bool × SCmd) → m (ReplState × EvalResult)
  | [] => pure (s, acc)
  | (isAnd, rhs) :: rest =>
    if acc.flow != .none || acc.shouldExit then
      pure (s, acc)
    else
      let run := if isAnd then acc.exitCode == 0 else acc.exitCode != 0
      if run then do
        let (s', r') ← evalOne s rhs
        evalAndOrTailM evalOne s' (mergeResult acc r') rest
      else
        evalAndOrTailM evalOne s acc rest

@[inline] def evalAndOrM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (s : ReplState) (first : SCmd) (rest : List (Bool × SCmd)) : m (ReplState × EvalResult) := do
  let (s1, r1) ← evalOne s first
  evalAndOrTailM evalOne s1 r1 rest

@[inline] def evalPipeStagesM {m : Type → Type} [Monad m]
    (evalStage : SCmd → Option String → m (ReplState × EvalResult))
    (s : ReplState) (curIn : Option String) (errAcc : String) (lastRes : EvalResult) :
    List SCmd → m (ReplState × EvalResult)
  | [] => pure (setLastExit s lastRes.exitCode, { lastRes with stderr := errAcc, flow := .none })
  | stage :: rest => do
    let (_, rStage) ← evalStage stage curIn
    evalPipeStagesM evalStage s (some rStage.stdout) (errAcc ++ rStage.stderr) rStage rest

@[inline] def evalPipelineM {m : Type → Type} [Monad m]
    (evalStage : SCmd → Option String → m (ReplState × EvalResult))
    (neg : Bool) (s : ReplState) (stdinOpt : Option String) (cmds : List SCmd) :
    m (ReplState × EvalResult) := do
  let (s', res) ←
    match cmds with
    | [] => pure (s, okRes)
    | [single] => evalStage single stdinOpt
    | stages => evalPipeStagesM evalStage s stdinOpt "" okRes stages
  pure (applyNeg neg s' res)

@[inline] def evalSubshellM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (outer : ReplState) (body : SCmd) : m (ReplState × EvalResult) := do
  let sub : ReplState := { outer with locals := [] }
  let (subAfter, res) ← evalOne sub body
  pure (finishSubshell outer subAfter res)

def evalControlCore (step : ReplState → SCmd → Option String → ReplState × EvalResult) :
    Nat → ReplState → SCmd → Option String → ReplState × EvalResult
  | 0, s, _, _ => (setLastExit s 1, errRes "evaluation limit exceeded")
  | f + 1, s, .seq cmds, stdinOpt =>
    evalSeqM (m := Id) (fun st c => evalControlCore step f st c stdinOpt) s cmds
  | f + 1, s, .andOr first rest, stdinOpt =>
    evalAndOrM (m := Id) (fun st c => evalControlCore step f st c stdinOpt) s first rest
  | f + 1, s, .pipe neg cmds, stdinOpt =>
    evalPipelineM (m := Id) (fun c inp => evalControlCore step f s c inp) neg s stdinOpt cmds
  | f + 1, s, .subshell body, stdinOpt =>
    evalSubshellM (m := Id) (fun st c => evalControlCore step f st c stdinOpt) s body
  | f + 1, s, .group body, stdinOpt =>
    evalControlCore step f s body stdinOpt
  | f + 1, s, .bg body _, stdinOpt =>
    evalControlCore step f s body stdinOpt
  | _ + 1, s, c, stdinOpt =>
    step s c stdinOpt

@[inline] def evalForLoopM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (var : String) (body : SCmd)
    (cur : ReplState) (outAcc errAcc : String) (lastCode : Int) :
    List String → m (ReplState × EvalResult)
  | [] =>
    pure (setLastExit cur lastCode,
          { ok := lastCode == 0, exitCode := lastCode, stdout := outAcc, stderr := errAcc })
  | item :: rest => do
    let cur1 := assignShellVar cur var (shaped cur var item)
    let (s', r') ← evalOne cur1 body
    let out1 := outAcc ++ r'.stdout
    let err1 := errAcc ++ r'.stderr
    if r'.shouldExit then
      pure (setLastExit s' r'.exitCode,
            { ok := r'.exitCode == 0, exitCode := r'.exitCode, stdout := out1, stderr := err1,
              shouldExit := true, flow := r'.flow })
    else
      match r'.flow with
      | .none => evalForLoopM evalOne var body s' out1 err1 r'.exitCode rest
      | .brk n =>
        let fl := if n <= 1 then Flow.none else .brk (n - 1)
        pure (setLastExit s' r'.exitCode,
              { ok := r'.exitCode == 0, exitCode := r'.exitCode, stdout := out1, stderr := err1,
                flow := fl })
      | .cont n =>
        if n > 1 then
          pure (setLastExit s' r'.exitCode,
                { ok := r'.exitCode == 0, exitCode := r'.exitCode, stdout := out1, stderr := err1,
                  flow := .cont (n - 1) })
        else
          evalForLoopM evalOne var body s' out1 err1 r'.exitCode rest
      | f =>
        pure (setLastExit s' r'.exitCode,
              { ok := r'.exitCode == 0, exitCode := r'.exitCode, stdout := out1, stderr := err1,
                flow := f })

@[inline] def expandPartsFlatM {m : Type → Type} [Monad m]
    (expandOne : ReplState → SPart → m (ReplState × Except String String))
    (s : ReplState) (acc : String) : List SPart → m (ReplState × Except String String)
  | [] => pure (s, .ok acc)
  | p :: rest => do
    let (s', res) ← expandOne s p
    match res with
    | .error e => pure (s', .error e)
    | .ok chunk => expandPartsFlatM expandOne s' (acc ++ chunk) rest

@[inline] def expandWordsM {m : Type → Type} [Monad m] {α β : Type}
    (expandOne : ReplState → α → m (ReplState × Except String (List β)))
    (s : ReplState) (acc : List β) : List α → m (ReplState × Except String (List β))
  | [] => pure (s, .ok acc.reverse)
  | w :: rest => do
    let (s', r) ← expandOne s w
    match r with
    | .error e => pure (s', .error e)
    | .ok fs => expandWordsM expandOne s' (fs.reverseAux acc) rest

@[inline] def evalAssignsOnlyM {m : Type → Type} [Monad m]
    (expandWord : ReplState → SWord → m (ReplState × Except String String))
    (s : ReplState) : List (String × SWord) → m (ReplState × Except String Unit)
  | [] => pure (s, .ok ())
  | (k, vw) :: rest => do
    let (s', vr) ← expandWord s vw
    match vr with
    | .error e => pure (s', .error e)
    | .ok v => evalAssignsOnlyM expandWord (assignShellVar s' k v) rest

@[inline] def evalCasePatsM {m : Type → Type} [Monad m]
    (expandWord : ReplState → SWord → m (ReplState × Except String String))
    (target : String) (s : ReplState) : List SWord → m (ReplState × Except String Bool)
  | [] => pure (s, .ok false)
  | pw :: rest => do
    let (s', pr) ← expandWord s pw
    match pr with
    | .error e => pure (s', .error e)
    | .ok pat =>
      let fold := fun (t : String) => if s'.x.nocasematch then t.map (shiftCase false) else t
      if Leash.ShellGlob.globMatch (fold pat) (fold target) s'.x.extglob then
        pure (s', .ok true)
      else
        evalCasePatsM expandWord target s' rest

@[inline] def evalCaseArmsM {m : Type → Type} [Monad m]
    (expandWord : ReplState → SWord → m (ReplState × Except String String))
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (target : String) (s : ReplState) : List (List SWord × SCmd) → m (ReplState × EvalResult)
  | [] => pure (setLastExit s 0, okRes)
  | (pats, body) :: rest => do
    let (s1, mr) ← evalCasePatsM expandWord target s pats
    match mr with
    | .error e => pure (fault s1 e)
    | .ok true => evalOne s1 body
    | .ok false => evalCaseArmsM expandWord evalOne target s1 rest

def noteFault (s : ReplState) (r : Except String String) : ReplState :=
  match r with
  | .error e => if s.x.bodyFault.isEmpty then { s with x.bodyFault := tagExpansion e } else s
  | .ok _ => s

def expandHeredocLoop
    (expandPart : ReplState → SPart → IO (ReplState × Except String String))
    (runSub : ReplState → String → IO (String × ReplState))
    (cs : Array Char) : Nat → Nat → ReplState → List Char → IO (ReplState × String)
  | 0, _, cur, out => pure (cur, String.ofList out.reverse)
  | rem + 1, i, cur, out => do
    if i >= cs.size then
      pure (cur, String.ofList out.reverse)
    else
      let c := cs[i]!
      if c == '\\' && i + 1 < cs.size then
        let n := cs[i + 1]!
        if n == '$' || n == '`' || n == '\\' then
          expandHeredocLoop expandPart runSub cs rem (i + 2) cur (n :: out)
        else if n == '\n' then
          expandHeredocLoop expandPart runSub cs rem (i + 2) cur out
        else
          expandHeredocLoop expandPart runSub cs rem (i + 2) cur (n :: '\\' :: out)
      else if c == '$' && i + 1 < cs.size then
        let sub := String.ofList (cs.toList.drop i)
        let st0 : Leash.ShellParse.PSt := { cs := sub.toList.toArray, pos := 0 }
        let next := cs[i + 1]!
        if next == '(' then
          if i + 2 < cs.size && cs[i + 2]! == '(' then
            match Leash.ShellParse.scanArithParts (Leash.ShellParse.pAdv st0 3) with
            | .ok (ps, st') =>
              let (cur', r) ← expandPart cur (.arith ps)
              let out' := match r with | .ok v => v.toList.reverse ++ out | .error _ => out
              let adv := if st'.pos == 0 then 1 else st'.pos
              expandHeredocLoop expandPart runSub cs rem (i + adv) (noteFault cur' r) out'
            | .error _ =>
              expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
          else
            match Leash.ShellParse.scanCmdSubBody (Leash.ShellParse.pAdv st0 2) with
            | .ok (cmdSrc, st') =>
              let (v, cur') ← runSub cur cmdSrc
              let adv := if st'.pos == 0 then 1 else st'.pos
              expandHeredocLoop expandPart runSub cs rem (i + adv) cur' (v.toList.reverse ++ out)
            | .error _ =>
              expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
        else if next == '[' then
          match Leash.ShellParse.scanBracketExprF (Leash.ShellParse.nestFuel st0) (Leash.ShellParse.pAdv st0 2) with
          | .ok (ps, st') =>
            let (cur', r) ← expandPart cur (.arith ps)
            let out' := match r with | .ok v => v.toList.reverse ++ out | .error _ => out
            let adv := if st'.pos == 0 then 1 else st'.pos
            expandHeredocLoop expandPart runSub cs rem (i + adv) (noteFault cur' r) out'
          | .error _ =>
            expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
        else if next == '{' then
          match Leash.ShellParse.scanParamBrace (Leash.ShellParse.pAdv st0 2) true with
          | .ok (p, st') =>
            let (cur', r) ← expandPart cur p
            let out' := match r with | .ok v => v.toList.reverse ++ out | .error _ => out
            let adv := if st'.pos == 0 then 1 else st'.pos
            expandHeredocLoop expandPart runSub cs rem (i + adv) (noteFault cur' r) out'
          | .error _ =>
            expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
        else if isIdentStart next || isSpecialParamChar next then
          match Leash.ShellParse.scanDollarShort (Leash.ShellParse.pAdv st0 1) with
          | .ok (p, st') =>
            let (cur', r) ← expandPart cur p
            let out' := match r with | .ok v => v.toList.reverse ++ out | .error _ => out
            let adv := if st'.pos == 0 then 1 else st'.pos
            expandHeredocLoop expandPart runSub cs rem (i + adv) (noteFault cur' r) out'
          | .error _ =>
            expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
        else
          expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
      else if c == '`' then
        let sub := String.ofList (cs.toList.drop (i + 1))
        let st0 : Leash.ShellParse.PSt := { cs := sub.toList.toArray, pos := 0 }
        match Leash.ShellParse.scanBacktickBody st0 with
        | .ok (cmdSrc, st') =>
          let (v, cur') ← runSub cur cmdSrc
          expandHeredocLoop expandPart runSub cs rem (i + 1 + st'.pos) cur' (v.toList.reverse ++ out)
        | .error _ =>
          expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)
      else
        expandHeredocLoop expandPart runSub cs rem (i + 1) cur (c :: out)

@[inline] def evalSeqPosixM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → Bool → m (ReplState × EvalResult))
    (suppressErrexit : Bool) : ReplState → EvalResult → List SCmd → m (ReplState × EvalResult)
  | cur, acc, [] => pure (cur, acc)
  | cur, acc, [c] => do
    let (s1, r1) ← evalOne cur c suppressErrexit
    let m := mergeResult acc r1
    if s1.errexit && !suppressErrexit && !scmdHandlesOwnErrexit c && m.exitCode != 0 && !m.shouldExit && m.flow == .none then
      pure (s1, { m with shouldExit := true, flow := .exit m.exitCode })
    else
      pure (s1, m)
  | cur, acc, c :: rest => do
    let (s1, r1) ← evalOne cur c suppressErrexit
    let m := mergeResult acc r1
    if r1.flow != .none || r1.shouldExit then
      pure (s1, m)
    else if s1.errexit && !suppressErrexit && !scmdHandlesOwnErrexit c && r1.exitCode != 0 then
      pure (s1, { m with shouldExit := true, flow := .exit r1.exitCode })
    else
      evalSeqPosixM evalOne suppressErrexit s1 m rest

@[inline] def evalAndOrTailPosixM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → Bool → m (ReplState × EvalResult))
    (suppressErrexit : Bool) : ReplState → EvalResult → List (Bool × SCmd) → m (ReplState × EvalResult)
  | cur, acc, [] => pure (cur, acc)
  | cur, acc, (isAnd, rhs) :: more =>
    if acc.flow != .none || acc.shouldExit then
      pure (cur, acc)
    else
      let run := if isAnd then acc.exitCode == 0 else acc.exitCode != 0
      if run then do
        let rhsSupp := suppressErrexit || !more.isEmpty
        let (s', r') ← evalOne cur rhs rhsSupp
        let m' := mergeResult acc r'
        let m'' :=
          if s'.errexit && !rhsSupp && !scmdHandlesOwnErrexit rhs && r'.exitCode != 0 && !r'.shouldExit && r'.flow == .none then
            { m' with shouldExit := true, flow := .exit r'.exitCode }
          else m'
        evalAndOrTailPosixM evalOne suppressErrexit s' m'' more
      else
        evalAndOrTailPosixM evalOne suppressErrexit cur acc more

@[inline] def evalIfPosixM {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → Bool → m (ReplState × EvalResult))
    (suppressErrexit : Bool) (els : Option SCmd) :
    ReplState → String → String → List (SCmd × SCmd) → m (ReplState × EvalResult)
  | cur, outAcc, errAcc, [] =>
    match els with
    | some ebody => do
      let (s2, rb) ← evalOne cur ebody suppressErrexit
      pure (s2, { rb with stdout := outAcc ++ rb.stdout, stderr := errAcc ++ rb.stderr })
    | none =>
      pure (setLastExit cur 0, { ok := true, exitCode := 0, stdout := outAcc, stderr := errAcc })
  | cur, outAcc, errAcc, (cond, body) :: rest => do
    let (s1, rc) ← evalOne cur cond true
    let out1 := outAcc ++ rc.stdout
    let err1 := errAcc ++ rc.stderr
    if rc.flow != .none || rc.shouldExit then
      pure (s1, { rc with stdout := out1, stderr := err1 })
    else if rc.exitCode == 0 then
      let (s2, rb) ← evalOne s1 body suppressErrexit
      pure (s2, { rb with stdout := out1 ++ rb.stdout, stderr := err1 ++ rb.stderr })
    else
      evalIfPosixM evalOne suppressErrexit els s1 out1 err1 rest

structure LoopSt where
  cur : ReplState
  out : String := ""
  err : String := ""
  code : Int := 0

abbrev LoopStep := LoopSt ⊕ (ReplState × EvalResult)

@[specialize] def runLoop (round : LoopSt → IO LoopStep) (st : LoopSt) : IO (ReplState × EvalResult) := do
  match ← round st with
  | .inl next => runLoop round next
  | .inr done => pure done
partial_fixpoint

def leaveLoop (cur : ReplState) (out err : String) (r : EvalResult) (flow : Flow) (stop : Bool := false) : LoopStep :=
  .inr (setLastExit cur r.exitCode,
    { ok := r.exitCode == 0, exitCode := r.exitCode, stdout := out, stderr := err, shouldExit := stop, flow := flow })

def finishLoop (cur : ReplState) (out err : String) (code : Int) : LoopStep :=
  .inr (setLastExit cur code, { ok := code == 0, exitCode := code, stdout := out, stderr := err })

def flowAfterBody : Flow → Option Flow
  | .none => none
  | .brk n => some (if n ≤ 1 then .none else .brk (n - 1))
  | .cont n => if n > 1 then some (.cont (n - 1)) else none
  | f => some f

@[inline] def whileRound {m : Type → Type} [Monad m]
    (evalOne : ReplState → SCmd → Bool → m (ReplState × EvalResult))
    (isUntil suppressErrexit : Bool) (cond body : SCmd) (st : LoopSt) : m LoopStep := do
  let (s1, rc) ← evalOne st.cur cond true
  let out1 := st.out ++ rc.stdout
  let err1 := st.err ++ rc.stderr
  if rc.shouldExit then
    pure (leaveLoop s1 out1 err1 rc rc.flow true)
  else if rc.flow != .none then
    match flowAfterBody rc.flow with
    | none => pure (.inl ⟨s1, out1, err1, rc.exitCode⟩)
    | some fl => pure (leaveLoop s1 out1 err1 rc fl)
  else if (rc.exitCode == 0) == isUntil then
    pure (finishLoop s1 out1 err1 st.code)
  else
    let (s2, rb) ← evalOne s1 body suppressErrexit
    let out2 := out1 ++ rb.stdout
    let err2 := err1 ++ rb.stderr
    if rb.shouldExit then pure (leaveLoop s2 out2 err2 rb rb.flow true)
    else match flowAfterBody rb.flow with
      | none => pure (.inl ⟨s2, out2, err2, rb.exitCode⟩)
      | some fl => pure (leaveLoop s2 out2 err2 rb fl)

def redirSave (saved : IO.Ref (List (UInt32 × Option UInt32))) (fd : UInt32) : IO Unit := do
  let copy ← saveFd fd
  saved.modify ((fd, copy) :: ·)

def redirRestore (saved : IO.Ref (List (UInt32 × Option UInt32))) : IO Unit := do
  let entries ← saved.get
  saved.set []
  if !entries.isEmpty then
    try (← IO.getStdout).flush catch _ => pure ()
  for (fd, copy) in entries do
    restoreFd fd copy

def redirKeep (saved : IO.Ref (List (UInt32 × Option UInt32))) : IO Unit := do
  let entries ← saved.get
  saved.set []
  for (_, copy) in entries do
    if let some c := copy then closeFd c

def redirInstall (source : UInt32) (targets : List UInt32) : IO Unit := do
  for fd in targets do
    let _ ← Posix.dup2 source fd
  closeFd source

def redirOpen (saved : IO.Ref (List (UInt32 × Option UInt32))) (named : Bool) (s : ReplState) (target : String)
    (how : Option IO.FS.Mode) (permissions : Nat) (targets : List UInt32) : IO (Except String Unit) := do
  let resolved ← if how matches some .read then resolveSandboxPath s target else resolveWritePath s target
  match resolved with
  | .error e => pure (.error e)
  | .ok full =>
    try
      if !named then
        for fd in targets do redirSave saved fd
      let source ← match how with
        | some mode => do
          if mode matches .readWrite then openRaw full 0o2000102 0o666 else openHigh full mode
        | none => do
          openRaw full 0o2000001 (USize.ofNat permissions)
      redirInstall source targets
      pure (.ok ())
    catch e =>
      pure (.error s!"{target}: {ioErrorText e}")
where
  openRaw (full : String) (flags mode : USize) : IO UInt32 := do
    let fd ← pathCall full fun p => Posix.syscall6 2 p flags mode 0 0 0
    if fd > 0x7fffffff then
      throw (match (0 - fd).toNat with
        | 2 => .noFileOrDirectory full 2 ""
        | 21 => .inappropriateType none 21 ""
        | 6 => .otherError 6 "no such device or address"
        | _ => .permissionDenied none 13 "permission denied")
    moveHigh fd.toUInt32

def sameVars (old s : ReplState) : ReplState :=
  { s with vars := old.vars, env := old.env, arrays := old.arrays, x.assocs := old.x.assocs, lastBgPid := old.lastBgPid }

theorem sameVars_reads (old s : ReplState) (k : String) (h : s.x.namerefs = old.x.namerefs) :
    getShellVar (sameVars old s) k = getShellVar old k ∧ (sameVars old s).lastExit = s.lastExit := by
  simp [getShellVar, getShellVarRaw, refName, sameVars, h]

def fileUse : SRedirOp → Option (Bool × FileRules.Op)
  | .outT => some (false, .replace)
  | .outForce => some (false, .force)
  | .outA => some (false, .append)
  | .bothT => some (true, .replace)
  | .bothA => some (true, .append)
  | _ => none

theorem fileUse_some (op : SRedirOp) : (fileUse op).isSome = true ↔ op = .outT ∨ op = .outForce ∨ op = .outA ∨ op = .bothT ∨ op = .bothA := by
  cases op <;> simp [fileUse]

def nameOf : Option SPart → Option String
  | some (.param n _ _) | some (.arrElem n _ _ _) => some n
  | _ => none

theorem nameOf_some (p : Option SPart) (n : String) :
    nameOf p = some n ↔ (∃ op args, p = some (.param n op args)) ∨ ∃ i op args, p = some (.arrElem n i op args) := by
  unfold nameOf
  split <;> simp_all

def ambiguousText (r : SRedir) (words : List String) : String :=
  let shown := match nameOf r.into, r.target with
    | some name, _ => name
    | _, [.param name "" _] => "$" ++ name
    | _, [.lit text] => text
    | _, _ => String.intercalate " " words
  shown ++ ": ambiguous redirect"

theorem ambiguousText_named (r : SRedir) (words : List String) (n : String) (h : nameOf r.into = some n) :
    ambiguousText r words = n ++ ": ambiguous redirect" := by
  simp [ambiguousText, h]

inductive CopyUse where
  | shut
  | copy (n : Nat)
  | file (path : String)
  | refuse
  | nothing

def copyUse (move mayOpen : Bool) : List String → CopyUse
  | [w] =>
    if w == "-" then .shut
    else if w.isEmpty then .nothing
    else if w.all Char.isDigit then .copy (w.toNat?.getD 0)
    else if mayOpen && !move then .file w else .refuse
  | _ => if move then .shut else .refuse

theorem copyUse_file (move mayOpen : Bool) (words : List String) (p : String) :
    copyUse move mayOpen words = .file p ↔
      words = [p] ∧ mayOpen = true ∧ move = false ∧ p ≠ "-" ∧ p.isEmpty = false ∧ p.all Char.isDigit = false := by
  unfold copyUse
  split
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all
        · split <;> simp_all; intro h; simp_all
  · rename_i h
    split <;> simp <;> intro e <;> exact absurd e (h p)

def streamAt (fd : Nat) : Option {s : FileRules.Stream // fd = if s = .out then 1 else 2} :=
  if h : fd = 1 then some ⟨.out, by simp [h]⟩ else if h : fd = 2 then some ⟨.err, by simp [h]⟩ else none

def closingFd (text : String) : Option {n : Nat // n ≤ 0x7fffffff} :=
  let text := text.trimAscii.toString
  let digits := if text.startsWith "+" then (text.drop 1).toString else text
  if digits.all Char.isDigit then digits.toNat?.bind fun n => if h : n ≤ 0x7fffffff then some ⟨n, h⟩ else none else none

@[inline] def aimAt (land : ReplState → SPart → String → IO (ReplState × Except String Unit)) (stay : Bool)
    (saved : IO.Ref (List (UInt32 × Option UInt32))) (undo : IO.Ref (Option (ReplState × UInt32 × Option String))) (r : SRedir) (st : ReplState)
    (go : ReplState → SRedir → IO (ReplState × FileRules.Item String SRedir)) : IO (ReplState × FileRules.Item String SRedir) := do
  let some p := r.into | go st r
  let name := (nameOf r.into).getD ""
  if isReadonly st (refName st name) then return (st, .settled (.error (name ++ ": readonly variable")))
  let n ← moveHigh (← memfd)
  let (st', landed) ← land st p (toString n)
  let late := match landed with
    | .ok () => none
    | .error e => some e
  undo.set (some (st, n, late))
  if !stay && late.isNone then saved.modify ((n, none) :: ·)
  let (after, item) ← go st' { r with fd := n.toNat }
  match late, item with
  | some e, .settled (.ok ()) => pure (after, .settled (.error e))
  | _, _ => pure (after, item)

theorem aimAt_plain land stay saved undo (r : SRedir) (st : ReplState) go (h : r.into = none) :
    aimAt land stay saved undo r st go = go st r := by
  simp [aimAt, h]

theorem aimAt_readonly land stay saved undo (r : SRedir) (st : ReplState) go (n : String) (h : nameOf r.into = some n)
    (locked : isReadonly st (refName st n) = true) :
    aimAt land stay saved undo r st go = pure (st, .settled (.error (n ++ ": readonly variable"))) := by
  cases hp : r.into with
  | none => simp [hp, nameOf] at h
  | some p => rw [hp] at h; simp [aimAt, hp, h, locked]

def closeTarget (expandWord : ReplState → SWord → IO (ReplState × Except String String)) (st : ReplState) (r : SRedir) :
    IO (ReplState × Option Nat) := do
  let some p := r.into | return (st, some r.fd)
  let (st, found) ← expandWord st [match p with | .param n _ _ => .param n "-" [] | .arrElem n i _ _ => .arrElem n i "-" [] | p => p]
  let whole := match p with | .arrElem n [.lit i] _ _ => (i == "@" || i == "*") && !isAssocName st n | _ => false
  pure (st, if whole then none else (closingFd (found.toOption.getD "")).map (·.1))

theorem closeTarget_plain expandWord (st : ReplState) (r : SRedir) (h : r.into = none) :
    closeTarget expandWord st r = pure (st, some r.fd) := by
  simp [closeTarget, h]

@[inline] def suppliedText (expandWord : ReplState → SWord → IO (ReplState × Except String String))
    (expandHd : ReplState → String → IO (ReplState × String)) (st : ReplState) (r : SRedir) : IO (ReplState × Except String String) := do
  let .heredoc _ body expand := r.op | do
    let (st, found) ← expandWord st r.target
    match found with
    | .ok text => return (st, .ok (text ++ "\n"))
    | .error e => return (st, .error (tagExpansion e))
  if !expand then return (st, .ok body)
  let (st, text) ← expandHd st body
  if st.x.abort.isSome then return (st, .error "")
  if !st.x.bodyFault.isEmpty then return ({ st with x.bodyFault := "" }, .error st.x.bodyFault)
  return (st, .ok text)

theorem suppliedText_quoted expandWord expandHd (st : ReplState) (r : SRedir) delim (body : String) (h : r.op = .heredoc delim body false) :
    suppliedText expandWord expandHd st r = pure (st, .ok body) := by
  simp [suppliedText, h]

def lateResult (opened : Except String Unit) : Option (ReplState × UInt32 × Option String) → Except String Unit
  | some (_, _, some e) => opened.bind fun _ => .error e
  | _ => opened

theorem lateResult_ok (opened : Except String Unit) (late : Option (ReplState × UInt32 × Option String)) :
    lateResult opened late = .ok () ↔ opened = .ok () ∧ ∀ st n e, late ≠ some (st, n, some e) := by
  unfold lateResult
  split
  · cases opened <;> simp [Except.bind]
  · rename_i no
    exact ⟨fun h => ⟨h, fun st n e eq => no st n e eq⟩, And.left⟩

def supplyAt (saved : IO.Ref (List (UInt32 × Option UInt32))) (text : String) (st : ReplState) (r : SRedir) :
    IO (ReplState × FileRules.Item String SRedir) := do
  try
    if r.into.isNone then redirSave saved (UInt32.ofNat r.fd)
    redirInstall (← dataFd (encode text)) [UInt32.ofNat r.fd]
    pure (st, .settled (.ok ()))
  catch e =>
    if (leftCode e).isSome then throw e
    pure (st, .settled (.error s!"here-document: {e}"))

theorem supplyAt_named (saved other : IO.Ref (List (UInt32 × Option UInt32))) (text : String) (st : ReplState) (r : SRedir)
    (h : r.into.isSome = true) : supplyAt saved text st r = supplyAt other text st r := by
  cases hp : r.into with
  | none => simp [hp] at h
  | some p => simp [supplyAt, hp]

def applyRedirsLoop
    (expandWord : ReplState → SWord → IO (ReplState × Except String String))
    (expandFields : ReplState → SWord → IO (ReplState × Except String (List String)))
    (expandHd : ReplState → String → IO (ReplState × String))
    (land : ReplState → SPart → String → IO (ReplState × Except String Unit)) (stay : Bool)
    (saved : IO.Ref (List (UInt32 × Option UInt32)))
    (s : ReplState) (redirs : List SRedir) : IO (ReplState × Except String Unit) := do
  if redirs.isEmpty then return (s, .ok ())
  let badFd := fun (n : Nat) => s!"{n}: Bad file descriptor"
  let duplicate := fun (named : Bool) (to n : UInt32) => do
    if to == n then pure (.ok ())
    else if !(← isOpen n) then pure (.error (badFd n.toNat))
    else
      if !named then redirSave saved to
      let _ ← Posix.dup2 n to
      pure (.ok ())
  let undo ← IO.mkRef (none : Option (ReplState × UInt32 × Option String))
  let opening := FileRules.openAll {
    look := fun p => do
      match ← resolveWritePath s p with
      | .error _ => pure .missing
      | .ok full => try pure (if (← System.FilePath.metadata full).type matches .file then .regular else .other) catch _ => pure .missing
    opens := fun r o =>
      if r.into.isNone then redirOpen saved false s o.1.path (FileRules.modeFor o.1) o.1.mode (if o.1.which = .both then [1, 2] else [UInt32.ofNat r.fd])
      else do
        let done ← redirOpen saved true s o.1.path (FileRules.modeFor o.1) o.1.mode (if o.1.which = .both then [1, 2] else [UInt32.ofNat r.fd])
        return lateResult done (← undo.get)
    again := fun r w => do
      let fd := match w with | .both => 1 | _ => UInt32.ofNat r.fd
      try pure (if (← System.FilePath.metadata (fdPath fd)).type matches .file then .regular else .other) catch _ => pure .regular
    join := fun a b => duplicate false (match a with | .out => 1 | .err => 2) (match b with | .out => 1 | .err => 2)
    why := fun r file => fun
      | some p => s!"{p}: cannot overwrite existing file"
      | none => ambiguousText r file.words } s.x.noclobber (fun (cur : ReplState) (r : SRedir) => do
    undo.set none
    if let (none, [.lit "1"], .dupOut 1) := (r.into, r.target, r.op) then
      if r.fd == 2 then return (cur, .step (.join .err .out) r)
    if r.into.isNone then
      if let some (both, op) := fileUse r.op then
        let (cur', tr) ← expandFields cur r.target
        return match tr with
          | .error e => (cur', .settled (.error (tagExpansion e)))
          | .ok words => (cur', .step (.file ⟨if both then .both else if r.fd == 2 then .err else .out, op, words⟩) r)
    let aim := aimAt land stay saved undo r
    let supply := fun (st : ReplState) (text : String) =>
      if r.into.isNone then supplyAt saved text st r else aim st (supplyAt saved text)
    let shut := fun (st : ReplState) => do
      let (st, known) ← closeTarget expandWord st r
      let some n := known | return (st, .settled (.error (ambiguousText r [])))
      redirSave saved (UInt32.ofNat n)
      closeFd (UInt32.ofNat n)
      pure (st, .settled (.ok ()))
    let copy := fun (st : ReplState) (n : Nat) (move : Bool) => do
      if let (true, false, some ⟨a, _⟩, some ⟨b, _⟩) := (r.into.isNone, move, streamAt r.fd, streamAt n) then return (st, .step (.join a b) r)
      if n > 0x7fffffff then return (st, .settled (.error (badFd n)))
      if r.into.isSome && !(← isOpen (UInt32.ofNat n)) then return (st, .settled (.error (badFd n)))
      aim st fun st r => do
        let done ← duplicate r.into.isSome (UInt32.ofNat r.fd) (UInt32.ofNat n)
        if move && r.fd != n && done matches .ok () && (r.into.isNone || ((← undo.get).bind (·.2.2)).isNone) then
          redirSave saved (UInt32.ofNat n)
          closeFd (UInt32.ofNat n)
        pure (st, .settled done)
    match r.op with
    | .heredoc .. | .herestr =>
      let (cur', tr) ← suppliedText expandWord expandHd cur r
      match tr with
      | .error e => pure (cur', .settled (.error e))
      | .ok text => supply cur' text
    | .closeFd => shut cur
    | .dupOut n | .dupIn n => copy cur n false
    | op =>
      let (cur', tr) ← expandFields cur r.target
      match tr, op with
      | .error e, _ => pure (cur', .settled (.error (tagExpansion e)))
      | .ok words, .dup out move =>
        match copyUse move (out && r.fd == 1 && r.into.isNone) words with
        | .shut => shut cur'
        | .copy n => copy cur' n move
        | .file path => pure (cur', .step (.file ⟨.both, .replace, [path]⟩) r)
        | .refuse => pure (cur', .settled (.error (ambiguousText r words)))
        | .nothing => pure (cur', .settled (.error ": Bad file descriptor"))
      | .ok words, op =>
        match fileUse op, words with
        | none, [path] => aim cur' fun st r => do pure (st, .settled (← redirOpen saved r.into.isSome cur' path (some (if op matches .inout then .readWrite else .read)) 0 [UInt32.ofNat r.fd]))
        | some (both, op), [_] => aim cur' fun st r => pure (st, .step (.file ⟨if both then .both else if r.fd == 2 then .err else .out, op, words⟩) r)
        | _, _ => pure (cur', .settled (.error (ambiguousText r words)))) s redirs
  let (st, done) ← opening
  let .error e := done | return (st, done)
  writeErr (encode (errRes e).stderr)
  let quiet : Except String Unit := .error (if tagged e then (e.take 1).toString else "")
  let some (old, n, _) ← undo.get | pure (st, quiet)
  closeFd n
  pure (old, quiet)

def emitRes (r : ReplState × EvalResult) (argv : List String := []) : IO (ReplState × EvalResult) := do
  if r.2.stdout.isEmpty && r.2.stderr.isEmpty && r.2.mixed.isEmpty then return r
  let name := match argv with
    | "command" :: word :: _ | "builtin" :: word :: _ => if word.startsWith "-" then "command" else word
    | word :: _ => word
    | [] => "leash"
  let out := if r.2.stdout.isEmpty then [] else [(.out, encode r.2.stdout)]
  let last := if r.2.stderr.isEmpty then out else (.err, encode r.2.stderr) :: out
  let says := if r.2.mixed.isEmpty then last else r.2.mixed.map (fun (s, text) => (s, encode text)) ++ last
  let (code, failed) ← FileRules.emit writeOut name r.2.exitCode says
  match failed with
  | none => pure (r.1, { r.2 with stdout := "", stderr := "", mixed := [] })
  | some e =>
    if !["command", "complete", "help", "jobs", "kill"].contains name then
      writeErr (encode s!"{name}: write error: {ioErrorText e}\n")
    pure (setLastExit r.1 code, { r.2 with ok := code == 0, exitCode := code, stdout := "", stderr := "", mixed := [] })

def stageStdin (s : ReplState) (piped : Bool) : SCmd → Nat
  | .simple _ _ _ | .at _ _ (.simple _ _ _) => s.x.jobStdin
  | _ => if piped then 2 else s.x.jobStdin

def steadyPart : SPart → Bool
  | .lit _ | .sq _ => true
  | .param _ op _ => op.isEmpty
  | .dq ps => ps.attach.all fun ⟨p, _⟩ => steadyPart p
  | _ => false

def steady (s : ReplState) (r : SRedir) : Bool :=
  r.into.isNone && match r.target with
    | [] | [.lit _] => true
    | [.param _ op _] | [.dq [.param _ op _]] => op.isEmpty && s.x.namerefs.isEmpty
    | ps => s.x.namerefs.isEmpty && ps.all steadyPart

theorem steady_named (s : ReplState) (r : SRedir) (h : r.into.isSome = true) : steady s r = false := by
  cases hp : r.into <;> simp_all [steady]

def readsStdin (rs : List SRedir) : Bool :=
  rs.any (fun r => r.fd == 0 && r.into.isNone && (fileUse r.op).isNone)

def keptTraps (s : ReplState) : List (String × String) :=
  s.traps.filter (fun (k, cmd) => cmd.isEmpty || (k == "ERR" && s.x.errtrace) || (k == "DEBUG" && s.x.functrace))

def subTraps (s : ReplState) : ReplState :=
  { s with traps := keptTraps s, x.inner := true,
           x.shownTraps := if s.x.shownTraps.isEmpty then s.traps else s.x.shownTraps
           x.place := if s.x.place.on then { s.x.place with depth := s.x.place.depth + 1, reseed := true } else s.x.place }

def promptBlocked : Nat := [2, 3, 15, 20, 21, 22].foldl (fun m n => m ||| signalBit n) 0

def syncPrompt (old new : ReplState) : IO ReplState := do
  let now := (trapSignals new).filter (·.1 != 2)
  for (n, _) in trapSignals old do
    if n != 2 && (now.lookup n).isNone then
      let _ ← Posix.signal (UInt32.ofNat n) (if n == 3 && new.x.quitOff then 1 else 0)
  for (n, cmd) in now do
    let _ ← Posix.signal (UInt32.ofNat n) (if cmd.isEmpty then 1 else 0)
  let caught := (now.filter (!·.2.isEmpty)).foldl (fun m (n, _) => m ||| signalBit n) 0
  let fatal := if (getTrap new "EXIT").any (!·.isEmpty) && (now.lookup 1).isNone then signalBit 1 else 0
  setSignalMask (promptBlocked ||| caught ||| fatal)
  pure { new with x.sigMask := signalBit 2 ||| caught, x.fatalMask := fatal }

def wakeMask (s : ReplState) : Nat := s.x.sigMask ||| s.x.fatalMask ||| signalBit 15

def syncSignals (old new0 : ReplState) : IO ReplState := do
  if old.traps.isEmpty && new0.traps.isEmpty then return new0
  let known ← match new0.x.ignored with
    | some n => pure n
    | none => ignoredSignals
  let new1 := { new0 with x.ignored := some known }
  let dropsQuit := (lookupAssoc "QUIT" old.traps).isSome && (lookupAssoc "QUIT" new1.traps).isNone
  let new := { new1 with x.fatalMask := endingMask new1, x.quitOff := new1.x.quitOff || (dropsQuit && new1.x.inner) }
  if new.x.session != .none then
    let _ ← Posix.signal 2 (if (trapSignals new).lookup 2 == some "" then 1 else 0)
    let held := { new with x.holdTraps := new.x.holdTraps && new.traps == old.traps }
    if new.x.session != .command then
      return ← if new.x.inner then pure { held with x.fatalMask := 0 } else syncPrompt old held
    for (n, cmd) in trapSignals new do
      let _ ← Posix.signal (UInt32.ofNat n) (if cmd.isEmpty then 1 else 0)
    for (n, _) in trapSignals old do
      if ((trapSignals new).lookup n).isNone then
        let _ ← Posix.signal (UInt32.ofNat n) (if n == 3 && (new.x.quitOff || known.testBit 2) then 1 else 0)
    let mask := signalMask new ||| signalBit 2
    setSignalMask mask
    return { held with x.sigMask := mask }
  if new.interactiveTty then return new
  let was := trapSignals old
  let now := trapSignals new
  let mask := signalMask new
  if mask == old.x.sigMask && was == now then return new
  setSignalMask (mask ||| old.x.sigMask)
  for (n, cmd) in now do
    let _ ← Posix.signal (UInt32.ofNat n) (if cmd.isEmpty then 1 else 0)
  for (n, _) in was do
    if (now.lookup n).isNone then
      let _ ← Posix.signal (UInt32.ofNat n) (if n == 3 && (new.x.quitOff || known.testBit 2) then 1 else 0)
  setSignalMask mask
  pure { new with x.sigMask := mask, x.holdTraps := false }

def reportSyntax (what : String) (e : SynErr) : IO Unit :=
  writeErr (encode s!"leash: {what}: syntax error: {e.msg}\n")

def priorTo (sig : Nat) (before : Int) (s : ReplState) : Option Int :=
  some (if s.lastExit == Int.ofNat (128 + sig) then before else s.lastExit)

def pollTraps (run : ReplState → SCmd → IO (ReplState × EvalResult)) (before : Int) :
    Nat → ReplState × EvalResult → IO (ReplState × EvalResult)
  | 0, r => pure r
  | n + 1, (s, res) => do
    let some sig ← takeSignal s.x.sigMask | pure (s, res)
    match (trapSignals s).lookup sig with
    | none =>
      let code := Int.ofNat (128 + sig)
      let next := if s.x.session == .none && s.x.fatalMask == 0 then setLastExit s code else (abortEval code s).1
      let next := if sig == 2 && s.x.session != .none then next else { next with x.killedBy := sig, x.prior := priorTo sig before s }
      pure (next, { res with ok := false, exitCode := code, shouldExit := true, flow := .exit code })
    | some act =>
      let (s, res) :=
        if s.x.abort.isNone then (s, res)
        else (setLastExit { s with x.abort := none } 130, { res with exitCode := 130, shouldExit := false, flow := .none })
      match parseScript act (if s.x.place.on then some 1 else none) with
      | .error e =>
        reportSyntax "trap" e
        pure (s, res)
      | .ok c =>
        let (s2, tr) ← settleFault <$> run { s with x.trapExit := some s.lastExit } c
        let s2 := { s2 with x.trapExit := s.x.trapExit }
        if tr.shouldExit || tr.flow != .none then
          pure (s2, { tr with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })
        else
          pollTraps run before n (setLastExit s2 s.lastExit,
            { res with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })

structure ReadOpts where
  raw : Bool := false
  delim : UInt8 := 10
  limit : Option Nat := none
  exact : Bool := false
  fd : Nat := 0
  array : Option String := none
  names : List String := []
  timeout : Option Nat := none

def parseTimeout (text : String) : Option Nat :=
  match text.splitOn "." with
  | [whole] => if whole.isEmpty then some 0 else if whole.all Char.isDigit then whole.toNat?.map (· * 1000000000) else none
  | [whole, frac] =>
    if !(whole ++ frac).all Char.isDigit then none
    else
      let digits := String.ofList ((frac.toList ++ List.replicate 9 '0').take 9)
      some ((whole.toNat?.getD 0) * 1000000000 + digits.toNat?.getD 0)
  | _ => none

def parseReadOpts : Nat → ReadOpts → List String → Except String ReadOpts
  | 0, o, _ => .ok o
  | _, o, [] => .ok o
  | fuel + 1, o, arg :: rest =>
    if arg == "--" then .ok { o with names := rest }
    else if !arg.startsWith "-" || arg.length < 2 then .ok { o with names := arg :: rest }
    else
      let flag := (arg.toList.drop 1).headD ' '
      let tailText := String.ofList (arg.toList.drop 2)
      let again := if tailText.isEmpty then rest else ("-" ++ tailText) :: rest
      if flag == 'r' then parseReadOpts fuel { o with raw := true } again
      else if flag == 's' || flag == 'e' then parseReadOpts fuel o again
      else if "dnNuapti".toList.contains flag then
        let (value, more) := if tailText.isEmpty then (rest.head?, rest.drop 1) else (some tailText, rest)
        match value with
        | none => .error s!"read: -{flag}: option requires an argument"
        | some v =>
          if flag == 'd' then
            parseReadOpts fuel { o with delim := (encode v)[0]?.getD 0 } more
          else if flag == 'n' || flag == 'N' then
            match v.toNat? with
            | some n => parseReadOpts fuel { o with limit := some n, exact := flag == 'N' } more
            | none => .error s!"read: {v}: invalid number"
          else if flag == 'u' then
            match v.toNat? with
            | some n => parseReadOpts fuel { o with fd := n } more
            | none => .error s!"read: {v}: invalid file descriptor specification"
          else if flag == 't' then
            match parseTimeout v with
            | some limit => parseReadOpts fuel { o with timeout := some limit } more
            | none => .error s!"read: {v}: invalid timeout specification"
          else if flag == 'a' then parseReadOpts fuel { o with array := some v } more
          else parseReadOpts fuel o more
      else .error s!"read: -{flag}: invalid option"

def settleBeforeRead (run : ReplState → SCmd → IO (ReplState × EvalResult)) (s : ReplState) (args : List String) (started : Nat) :
    IO (ReplState × EvalResult) := do
  let trapped := ((trapSignals s).filter (fun (n, act) => n != 2 && !act.isEmpty)).foldl (fun m (n, _) => m ||| signalBit n) 0 &&& s.x.sigMask
  if trapped == 0 || s.x.holdTraps then return (s, okRes)
  let (fd, deadline) ← match parseReadOpts (args.foldl (fun n a => n + a.length + 1) 16) {} args with
    | .error _ => return (s, okRes)
    | .ok o => pure (UInt32.ofNat o.fd, o.timeout.map (started + ·))
  if !(← isOpen fd) then return (s, okRes)
  let urgent := readMask s
  let mut st := s
  let mut acc := okRes
  repeat
    if !(← awaitWithin deadline fd (urgent ||| trapped)) then break
    if (← pendingSignal urgent).isSome || (← pendingSignal trapped).isNone then break
    let (st', acc') ← pollTraps run st.lastExit 64 (st, acc)
    st := st'
    acc := acc'
    if acc.shouldExit || acc.flow != .none then break
  pure (st, acc)

def settleSignals (run : ReplState → SCmd → IO (ReplState × EvalResult)) (before : Int) (r : ReplState × EvalResult) :
    IO (ReplState × EvalResult) := do
  let (s, res) := r
  if s.x.fatalMask != 0 && s.x.abort.isNone then
    if let some sig ← pendingSignal s.x.fatalMask then
      let code := Int.ofNat (128 + sig)
      return ({ (abortEval code s).1 with x.killedBy := sig, x.prior := priorTo sig before s }, { res with ok := false, exitCode := code, shouldExit := true, flow := .exit code })
  if (s.x.holdTraps && s.x.session == .none) || !(← signalsPending) then return r
  if s.x.holdTraps then
    if s.x.abort.isSome || (← trappedSignal s).isNone then return r
    return ((abortEval 130 s).1, { res with ok := false, exitCode := 130, shouldExit := true, flow := .exit 130 })
  if s.x.abort.isNone || (s.x.session != .none && s.x.abort == some 130) then pollTraps run before 64 r else pure r

def runExitTrap (run : ReplState → SCmd → IO (ReplState × EvalResult)) (r : ReplState × EvalResult) :
    IO (ReplState × EvalResult) := do
  let (s, res) := r
  match getTrap s "EXIT" with
  | none => pure r
  | some act =>
    if act.isEmpty then return r
    match parseScript act (if s.x.place.on then some 1 else none) with
    | .error e =>
      reportSyntax "exit trap" e
      pure r
    | .ok cmd =>
      let status := s.x.prior.getD res.exitCode
      let s ← if s.x.killedBy == 0 || s.x.sigMask == 0 then pure s else do
        let _ ← Posix.signal (UInt32.ofNat s.x.killedBy) 1
        for _ in [0:8] do
          if (← takeSignal s.x.sigMask).isNone then break
        let caught := ((trapSignals s).filter (!·.2.isEmpty)).foldl (fun m (n, _) => m ||| signalBit n) 0
        setSignalMask caught
        pure { s with x.sigMask := caught }
      let (s1, tr) ← settleFault <$> run { setLastExit (clearTrap s "EXIT") status with
                             x.abort := none, x.discard := false, x.fatalMask := 0, x.prior := none, x.trapExit := some status } cmd
      let code := match tr.flow with
        | .exit c => c
        | _ => res.exitCode
      pure (setLastExit { s1 with x.abort := s.x.abort, x.discard := s.x.discard } code,
        { res with ok := code == 0, exitCode := code, stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })

def startSession (s : ReplState) (mode : Session) : IO ReplState := do
  let _ ← Posix.signal 2 0
  setSignalMask (if mode == .command then signalBit 2 else promptBlocked)
  let started := { s with x.session := mode, x.sigMask := signalBit 2 }
  if mode == .command || s.traps.isEmpty then pure started
  else syncSignals { started with traps := [] } started

def dieOf (sig : Nat) : IO Unit := do
  let _ ← Posix.signal (UInt32.ofNat sig) 0
  let _ ← sendSignal (← selfPid) sig
  setSignalMask 0

def dieInterrupted : IO Unit := dieOf 2

def ownProcess (s : ReplState) : IO ReplState := do
  if !s.x.shared then return s
  (← IO.getStdout).flush
  let pid ← Posix.fork
  if failed pid then throw (IO.userError "fork failed")
  if pid == 0 then
    setSignalMask 0
    if hidesQuit s then restoreQuit s
    let own := { s with x.openJobs := s.x.session == .nested, x.shared := false, x.quitOff := false, x.jobPid := (← selfPid).toNat, x.sigMask := 0, x.fatalMask := 0, x.session := .none, x.holdTraps := false }
    let own ← if s.x.session == .none then pure own else startSession own .command
    return ← syncSignals { own with traps := [] } own
  let code ← watchChild pid.toNat (watchMask s)
  childEnded s code
  let _ ← syncSignals s { s with traps := [] }
  throw (IO.userError s!"{leftMark}{code}")

def settleDrains (known : List Nat) (deadline : Nat) (s : ReplState) : IO ReplState := do
  let mut st := s
  repeat
    let pids := (st.jobs.filter (fun j => j.drains && !known.contains j.pid)).flatMap pendingMembers
    match ← watchFds pids with
    | [] => break
    | fd :: rest =>
      let woken ← awaitWithin (some deadline) fd 0 rest
      for own in fd :: rest do closeFd own
      st ← settleJobs st
      if !woken then break
  pure st

def drainGrace : Nat := 500000000

def finishDrains (known : List Nat) (s : ReplState) : IO ReplState := do
  if s.x.replies && s.jobs.any (·.drains) then settleDrains known ((← IO.monoNanosNow) + drainGrace) s
  else pure s

def leaveProcess (r : ReplState × EvalResult) : IO Unit := do
  let (s, res) ← emitRes r
  let _ ← finishDrains [] s
  if s.x.session == .command && (s.x.abort == some 130 || (← pendingSignal (readMask s)).isSome) then dieInterrupted
  let _ ← Posix.syscall6 231 (USize.ofNat (res.exitCode % 256).toNat) 0 0 0 0 0

def withinShell (sub : ReplState) (act : IO (ReplState × EvalResult)) : IO (ReplState × EvalResult) := do
  let entered ← selfPid
  let restored := do
    try act
    finally
      let _ ← Posix.syscall6 95 (USize.ofNat sub.umask) 0 0 0 0 0
  let r ← try restored catch e =>
    if (← selfPid) != entered then pure (sub, errRes s!"leash: {e}")
    else match leftCode e with
      | some code => pure ({ sub with traps := [], lastExit := code }, { ok := code == 0, exitCode := code, stdout := "", stderr := "" })
      | none => throw e
  if (← selfPid) != entered then leaveProcess r
  pure r

def skipsExitTrap (outer : ReplState) (r : ReplState × EvalResult) : Bool :=
  r.1.x.abort.isSome && !r.1.x.discard && (r.1.x.killedBy == 0 || (r.1.x.shared && outer.x.jobPid == 0))

def namesProcess (text : String) : Bool :=
  containsSubstr text "BASHPID" || containsSubstr text "PPID"

def opensSubshell : SCmd → Bool
  | .subshell _ => true
  | .redir c _ | .at _ _ c => opensSubshell c
  | _ => false

def forkStages (run : ReplState → SCmd → IO (ReplState × EvalResult)) (enter : Nat → IO Unit) (s : ReplState) :
    Option UInt32 → List UInt32 → List SCmd → IO (List UInt32)
  | _, pids, [] => pure pids.reverse
  | prev, pids, stage :: rest => do
    let link ← if rest.isEmpty then pure none else pure (some (← pipe))
    let pid ← forkChild do
      defaultSigpipe ((trapSignals s).lookup 13 == some "")
      if hidesQuit s then restoreQuit s
      enter (pids.getLastD 0).toNat
      if let some fd := prev then
        let _ ← Posix.dup2 fd 0
        closeFd fd
      if let some p := link then
        let _ ← Posix.dup2 p.wr 1
        closeFd p.wr
        closeFd p.rd
      let self ← Posix.syscall6 39 0 0 0 0 0 0
      let start := { subTraps s with
        x.jobPid := self.toNat, x.sigMask := 0, x.fatalMask := 0, x.session := .none, x.shared := false, x.quitOff := false
        x.place.depth := s.x.place.depth + (if opensSubshell stage || stage matches .at _ _ (.simple _ _ _) then 0 else 1)
        x.direct := if opensSubshell stage then 1 else 0
        x.execTail := stage matches .simple _ _ _ | .at _ _ (.simple _ _ _)
        x.jobStdin := stageStdin s prev.isSome stage }
      let (ended, res) ← runExitTrap run (landed (← run start stage))
      let _ ← finishDrains [] ended
      pure res.exitCode
    if let some fd := prev then closeFd fd
    if let some p := link then closeFd p.wr
    forkStages run enter s (link.map (·.rd)) (pid :: pids) rest

def ownInterrupts (run : ReplState → SCmd → IO (ReplState × EvalResult)) (s : ReplState) (cmd : SCmd) :
    IO (ReplState × EvalResult) := do
  if cmd matches .simple _ _ _ | .at _ _ (.simple _ _ _) then return ← run s cmd
  let r ← run (← startSession s .command) cmd
  if r.1.x.abort == some 130 || (← pendingSignal (readMask r.1)).isSome then dieInterrupted
  pure r

def runPipeline (run : ReplState → SCmd → IO (ReplState × EvalResult)) (s : ReplState)
    (stages : List SCmd) : IO (ReplState × EvalResult) := do
  let inner := { detachJobs s false with interactiveTty := false }
  if jobControl s then
    return ← runForeground s s.x.line fun enter => forkStages (ownInterrupts run) enter inner none [] stages
  let (s, codes) ← watchChildren s (watchMask s) ((← forkStages run (fun _ => pure ()) inner none [] stages).map (·.toNat))
  childEnded s (codes.getLastD 0)
  let code := if s.pipefail then codes.foldl (fun acc c => if c != 0 then c else acc) 0 else codes.getLastD 0
  pure (s, { ok := code == 0, exitCode := code, stdout := "", stderr := "", codes := codes })

def enterJob (control ignore : Bool) (outs : List (UInt32 × UInt32)) : IO Unit := do
  for sig in [2, 3] do
    let _ ← Posix.signal sig (if ignore then 1 else 0)
  if control then
    for sig in [20, 21, 22] do
      let _ ← Posix.signal sig 0
    let _ ← Posix.syscall6 109 0 0 0 0 0 0
  for (fd, own) in outs do
    let _ ← Posix.dup2 own fd

def launchJob (run : ReplState → SCmd → IO (ReplState × EvalResult)) (s0 : ReplState)
    (cmd : SCmd) (src : String) : IO ReplState := do
  let s ← settleJobs s0
  let control := s.interactiveTty && (s.x.hooks || jobControl s)
  let stages :=
    match cmd with
    | .pipe _ cs => if control && cs.length > 1 then [.pipe false cs] else cs
    | _ => [cmd]
  let outs ← claimCaptures s.x.hooks
  try
    let input ← if control || s.x.jobStdin != 0 then pure none else some <$> openHigh "/dev/null" .read
    let inner := { detachJobs s true with interactiveTty := false, x.holdTraps := false, x.ignored := none }
    let pids ← forkStages (fun st c => do closeInternalFds; run { st with x.place.depth := s.x.place.depth } c) (fun _ => enterJob control (!control && s.x.session != .nested && !s.x.openJobs) outs) inner input [] stages
    if control then
      for pid in pids do
        let _ ← Posix.syscall6 109 pid.toUSize pid.toUSize 0 0 0 0
    let members := pids.map (·.toNat)
    let kept := s.jobs.filter (fun j => j.id != 0 || !members.contains j.pid)
    let kept := kept.map (fun j => if j.status.isDone && !j.sub then { j with aged := true } else j)
    let kept := if kept.length > 1024 then kept.filter (·.id != 0) else kept
    let ready := { s with jobs := kept, nextJobId := nextFreeJobId s }
    pure (addJob ready (members.getLastD 0) src .running (members.map (·, none)) s.pipefail control).1
  finally
    for (_, own) in outs do closeFd own

def adoptStatuses (outer inner : ReplState) : ReplState :=
  { outer with jobs := outer.jobs.map (fun j =>
      match inner.jobs.find? (fun k => k.foreign && k.pid == j.pid) with
      | some k => { j with members := k.members, status := k.status }
      | none => j) }

def freshLocals (s : ReplState) : ReplState :=
  { s with locals := s.locals.map (fun _ => []), localArrays := s.localArrays.map (fun _ => []) }

def formatSeconds (micros places : Nat) (long : Bool) : String :=
  let secs := micros / 1000000
  let digits := (toString (1000000 + micros % 1000000)).toList.drop 1
  let frac := if places == 0 then "" else "." ++ String.ofList (digits.take places)
  if long then s!"{secs / 60}m{secs % 60}{frac}s" else s!"{secs}{frac}"

def formatTimes (real user sys : Nat) : List Char → List Char → Except String String
  | [], out => .ok (String.ofList out.reverse)
  | '%' :: '%' :: rest, out => formatTimes real user sys rest ('%' :: out)
  | '%' :: 'P' :: rest, out =>
    let share := if real == 0 then 0 else (user + sys) * 10000 / real
    let text := s!"{share / 100}." ++ String.ofList ((toString (100 + share % 100)).toList.drop 1)
    formatTimes real user sys rest (text.toList.reverse ++ out)
  | '%' :: rest, out =>
    let digit := match rest with
      | c :: _ => c.isDigit
      | [] => false
    let places := if digit then min 6 ((rest.headD '0').toNat - 48) else 3
    let tail := if digit then rest.drop 1 else rest
    let long := tail.headD ' ' == 'l'
    let tail := if long then tail.drop 1 else tail
    let value := match tail.headD ' ' with
      | 'R' => some real
      | 'U' => some user
      | 'S' => some sys
      | _ => none
    match value with
    | some v =>
      formatTimes real user sys (rest.drop ((if digit then 1 else 0) + (if long then 1 else 0) + 1)) ((formatSeconds v places long).toList.reverse ++ out)
    | none => .error s!"TIMEFORMAT: `{tail.headD ' '}': invalid format character"
  | c :: rest, out => formatTimes real user sys rest (c :: out)
termination_by cs => cs.length
decreasing_by all_goals simp_wf <;> (try simp) <;> omega

def timeReport (s : ReplState) (posix : Bool) (real user sys : Nat) : String :=
  let format := if posix then "real %2R\nuser %2U\nsys %2S"
    else (getShellVar s "TIMEFORMAT").getD "\nreal\t%3lR\nuser\t%3lU\nsys\t%3lS"
  if format.isEmpty then "" else
    match formatTimes real user sys format.toList [] with
    | .ok text => text ++ "\n"
    | .error e => e ++ "\n"

def killListing : String :=
  let names := (List.range 64).filterMap (fun i => (signalName (i + 1)).map (i + 1, ·))
  String.join (names.zipIdx.map (fun ((n, name), i) =>
    (if n < 10 then " " else "") ++ s!"{n}) SIG{name}" ++ (if i % 5 == 4 then "\n" else if i + 1 == names.length then "\t\n" else "\t")))

def killLookup (spec : String) : Except String String :=
  let bad := s!"kill: {spec}: invalid signal specification\n"
  let word := spec.trimAscii.toString
  match (if word.startsWith "+" then (word.drop 1).toString else word).toNat? with
  | some n0 =>
    let n := if n0 > 128 then n0 - 128 else n0
    if n == 0 then .ok "EXIT\n"
    else if n > 64 then .error bad
    else .ok (((signalName n).map (· ++ "\n")).getD "")
  | none =>
    let up := word.toUpper
    match (if up.startsWith "SIG" then (up.drop 3).toString else up) with
    | "EXIT" => .ok "0\n"
    | "DEBUG" => .ok "65\n"
    | "ERR" => .ok "66\n"
    | "RETURN" => .ok "67\n"
    | name => match signalOf name with
      | some (_, n) => .ok s!"{n}\n"
      | none => .error bad

def killList (args : List String) : EvalResult :=
  match args with
  | "--" :: rest => describe rest
  | _ => describe args
where
  describe (specs : List String) : EvalResult :=
    if specs.isEmpty || (specs.headD "").startsWith "-" then okRes killListing
    else
      let results := specs.map killLookup
      let ok := results.all (·.toOption.isSome)
      { okRes with ok := ok, exitCode := if ok then 0 else 1, mixed := results.map fun | .ok t => (.out, t) | .error t => (.err, t) }

def execTailPos : SCmd → Bool
  | .at _ _ c => execTailPos c
  | .simple _ _ _ => true
  | .subshell body => execTailPos body
  | _ => false

def closeProcSubs (psRef : IO.Ref (List UInt32)) : IO Unit := do
  let fds ← psRef.get
  psRef.set []
  for fd in fds do closeFd fd

def closeRedirSubs (psRef : IO.Ref (List UInt32)) (redirs : List SRedir) (before : List UInt32) : IO Unit := do
  let fds ← psRef.get
  if fds.length > before.length && !redirs.any (·.op matches .herestr) then
    psRef.set before
    for fd in fds.take (fds.length - before.length) do closeFd fd

def withProcSubs {α : Type} (act : IO.Ref (List UInt32) → IO α) : IO α := do
  let psRef ← IO.mkRef []
  try act psRef
  finally closeProcSubs psRef

def startProcSub (body trap : ReplState → SCmd → IO (ReplState × EvalResult)) (s : ReplState) (src : String)
    (reads : Bool) (siblings : List UInt32) : IO (ReplState × UInt32) := do
  let outs ← claimCaptures s.x.hooks
  try
    let link ← pipe
    let (kept, given) := if reads then (link.rd, link.wr) else (link.wr, link.rd)
    let pid ← try forkChild do
        defaultSigpipe
        enterJob false (!s.x.prompting) outs
        let _ ← Posix.dup2 given (if reads then 1 else 0)
        for fd in siblings do closeFd fd
        closeInternalFds
        match parseScript src (if s.x.place.on then some s.x.place.line else none) with
        | .error e =>
          reportSyntax "process substitution" e
          pure 2
        | .ok cmd =>
          let start := { detachJobs (freshLocals (subTraps s)) false with
            interactiveTty := false, x.jobPid := (← selfPid).toNat, x.sigMask := 0, x.fatalMask := 0, x.session := .none
            x.shared := false, x.quitOff := false, x.holdTraps := false, x.ignored := none
            x.direct := if opensSubshell cmd then 1 else 0
            x.execTail := cmd matches .simple _ _ _ | .at _ _ (.simple _ _ _) }
          let (ended, res) ← runExitTrap trap (landed (← body start cmd))
          let _ ← finishDrains [] ended
          pure res.exitCode
      catch e =>
        closeFd kept
        closeFd given
        throw e
    closeFd given
    pure (addProcSub s pid.toNat !reads, ← exposeFd kept)
  finally
    for (_, own) in outs do closeFd own

def escapeRegexLit (s : String) : String :=
  String.ofList (s.toList.flatMap (fun c =>
    if ".^$*+?()[]{}\\|".toList.contains c then ['\\', c] else [c]))

def isPlainLiteralRegex (pat : String) : Bool :=
  pat.toList.all (fun c => !(".^$*+?()[]{}\\|".toList.contains c))

def sliceList (off : Int) (lenOpt : Option Int) (xs : List String) : List String :=
  let len := xs.length
  let startNat := if off < 0 then (max 0 (Int.ofNat len + off)).toNat else off.toNat
  let tail := xs.drop startNat
  match lenOpt with
  | none => tail
  | some l =>
    if l < 0 then tail.take (max 0 (Int.ofNat tail.length + l)).toNat
    else tail.take l.toNat

def parseArraySubscript (s : String) : Option (String × String) :=
  match s.splitOn "[" with
  | name :: rest@(_ :: _) =>
    let tail := String.intercalate "[" rest
    if Leash.ShellParse.isValidVarName name && tail.endsWith "]" && tail.length > 1 then
      some (name, (tail.dropEnd 1).toString)
    else none
  | _ => none

def arithText (raw : String) : String :=
  if raw.contains '"' then String.ofList (raw.toList.filter (· != '"')) else raw

def evalArithInt (s : ReplState) (raw : String) : Except Failed (ReplState × Int) :=
  let text := arithText raw
  let before := arithVarEnv s text.toList
  match Leash.ShellArith.evalArithIn (arithCtx s) text before with
  | .ok (v, after) => (applyArithUpdates s before after).map (·, v)
  | .error (after, e) =>
    match applyArithUpdates s before after with
    | .ok s1 | .error (s1, _) => .error (s1, e)

theorem evalArithInt_keeps (s : ReplState) (raw : String) :
    ∃ out, Leash.ShellArith.Evaluates (arithCtx s) 1024 (arithText raw) (arithVarEnv s (arithText raw).toList) out ∧
      match out with
      | .ok (v, after) =>
        evalArithInt s raw = (applyArithUpdates s (arithVarEnv s (arithText raw).toList) after).map (·, v.1)
      | .error (after, e) => ∃ s1, evalArithInt s raw = .error (s1, e) ∧
        (applyArithUpdates s (arithVarEnv s (arithText raw).toList) after = .ok s1 ∨
          ∃ why, applyArithUpdates s (arithVarEnv s (arithText raw).toList) after = .error (s1, why)) := by
  obtain ⟨out, h, he⟩ := Leash.ShellArith.evalArithIn_follows (arithCtx s) (arithText raw) (arithVarEnv s (arithText raw).toList)
  refine ⟨out, h, ?_⟩
  rcases out with ⟨after, e⟩ | ⟨v, after⟩
  · simp only [evalArithInt, he, Except.map]
    rcases applyArithUpdates s (arithVarEnv s (arithText raw).toList) after with ⟨s1, why⟩ | s1
    · exact ⟨s1, rfl, .inr ⟨why, rfl⟩⟩
    · exact ⟨s1, rfl, .inl rfl⟩
  · simp only [evalArithInt, he, Except.map]

def varIsSet (s : ReplState) (arg : String) : Except Failed (ReplState × Bool) :=
  match parseArraySubscript arg with
  | some (name, idx) =>
    if let some m := getAssocArr s name then .ok (s, (assocGet idx m).isSome)
    else if idx == "@" || idx == "*" then .ok (s, getArrayLen s name > 0)
    else do
      let (s1, i) ← (evalArithInt s idx).mapError (Prod.map id tagSubscript)
      .ok (s1, (getArrayElem s1 name i).isSome)
  | none =>
    if !arg.isEmpty && arg.toList.all Char.isDigit then .ok (s, (arg.toNat?.getD 0) ≤ s.posArgs.length)
    else if let some m := getAssocArr s arg then .ok (s, (assocGet "0" m).isSome)
    else if let some a := getArray s arg then .ok (s, (lookupSparseElem 0 a).isSome)
    else .ok (s, Leash.ShellParse.isValidVarName arg && (getSpecialParam s arg).isSome)

def splitSubstrSpec (depth asked : Nat) (before : List SPart) : List SPart → List SPart × Option (List SPart)
  | [] => (before.reverse, none)
  | .lit t :: rest =>
    match colon depth asked 0 t.toList with
    | .inl (depth, asked) => splitSubstrSpec depth asked (.lit t :: before) rest
    | .inr n => ((.lit (String.ofList (t.toList.take n)) :: before).reverse, some (.lit (String.ofList (t.toList.drop (n + 1))) :: rest))
  | p :: rest => splitSubstrSpec depth asked (p :: before) rest
where
  colon : Nat → Nat → Nat → List Char → (Nat × Nat) ⊕ Nat
    | d, q, _, [] => .inl (d, q)
    | d, q, n, '\\' :: _ :: rest => colon d q (n + 2) rest
    | d, q, n, c :: rest =>
      if c == '(' then colon (d + 1) q (n + 1) rest
      else if d > 0 then colon (if c == ')' then d - 1 else d) q (n + 1) rest
      else if c == ':' then (if q == 0 then .inr n else colon d (q - 1) (n + 1) rest)
      else colon d (if c == '?' then q + 1 else q) (n + 1) rest

def evalSubstrRange (expand : ReplState → List SPart → IO (ReplState × Except String String)) (s : ReplState) (spec : List SPart)
    (reads : ReplState → Int → Bool) : IO (ReplState × Except String (Option (Int × Option Int))) := do
  let (off, len) := splitSubstrSpec 0 0 [] spec
  let number : ReplState → List SPart → IO (ReplState × Except String Int) := fun s ps => do
    let (s, r) ← expand s ps
    pure (match r with
      | .error e => (s, .error e)
      | .ok text => match evalArithInt s text with
        | .error (s, e) => (s, .error e)
        | .ok (s, n) => (s, .ok n))
  let (s, r) ← number s off
  match r, len with
  | .error e, _ => pure (s, .error e)
  | .ok o, len =>
    if !reads s o then return (s, .ok none)
    let some len := len | return (s, .ok (some (o, none)))
    let (s, r) ← number s len
    pure (s, r.map fun n => some (o, some n))

def substrOf (off : Int) (lenOpt : Option Int) (v : String) : Except String String :=
  let cs := v.toList
  let len : Int := Int.ofNat cs.length
  let start := if off < 0 then off + len else off
  if start < 0 || start > len then .ok ""
  else
    let tail := cs.drop start.toNat
    match lenOpt with
    | none => .ok (String.ofList tail)
    | some l =>
      if l ≥ 0 then .ok (String.ofList (tail.take l.toNat))
      else if len + l < start then .error s!"{l}: substring expression < 0"
      else .ok (String.ofList (tail.take (len + l - start).toNat))

def sliceIndexed (off : Int) (lenOpt : Option Int) (top : Nat) (xs : List (Nat × String)) :
    Except String (List String) :=
  let start := if off < 0 then off + Int.ofNat top else off
  if start < 0 then .ok []
  else
    let tail := (xs.dropWhile (fun p => Int.ofNat p.1 < start)).map (·.2)
    match lenOpt with
    | none => .ok tail
    | some l => if l < 0 then .error s!"{l}: substring expression < 0" else .ok (tail.take l.toNat)

def substrVal (expand : ReplState → List SPart → IO (ReplState × Except String String)) (s : ReplState) (spec : List SPart) (v : String) :
    IO (ReplState × Except String (Option String)) := do
  let (s1, r) ← evalSubstrRange expand s spec (fun _ o => o ≤ v.length && 0 ≤ o + v.length)
  pure (s1, r >>= fun range => match range with
    | none => .ok none
    | some (off, len) => some <$> substrOf off len v)

def sliceArray (expand : ReplState → List SPart → IO (ReplState × Except String String)) (s : ReplState) (spec : List SPart) (name : String) :
    IO (ReplState × Except String (List String)) := do
  let vals := arrayVals s name
  if (getArray s name).isSome then
    let top := fun (st : ReplState) => ((getArray st name).bind sparseMaxIdx).elim 0 (· + 1)
    let (s1, r) ← evalSubstrRange expand s spec (fun st o => o < top st && 0 ≤ o + top st)
    pure (s1, r >>= fun range => match range with
      | none => .ok []
      | some (off, len) => sliceIndexed off len (top s1) ((getArray s1 name).getD []))
  else if isAssocName s name then
    let (s1, r) ← evalSubstrRange expand s spec (fun _ o => o ≤ vals.length && 0 ≤ o + vals.length + 1)
    pure (s1, r >>= fun range => match range with
      | none => .ok []
      | some (off, len) =>
        let start := max 0 ((if off < 0 then off + vals.length + 1 else off) - 1)
        match len with
        | some l =>
          if l < 0 then .error s!"{l}: substring expression < 0"
          else .ok (sliceList start (some (max 1 l)) (arrayVals s1 name))
        | none => .ok (sliceList start none (arrayVals s1 name)))
  else
    let (s1, r) ← substrVal expand s spec (vals.headD "")
    pure (s1, r.map Option.toList)

def sliceParams (expand : ReplState → List SPart → IO (ReplState × Except String String)) (s : ReplState) (spec : List SPart) :
    IO (ReplState × Except String (List String)) := do
  let (s1, r) ← evalSubstrRange expand s spec (fun st o => o ≤ st.posArgs.length + 1 && 0 ≤ o + st.posArgs.length + 1)
  let xs := (lookupParamVal s1 "0").getD "" :: s1.posArgs
  pure (s1, r >>= fun range => match range with
    | none => .ok []
    | some (off, len) => sliceIndexed off len xs.length ((List.range xs.length).zip xs))

def splitTarget (name : String) : Option (String × Option String) :=
  let base := String.ofList (name.toList.takeWhile (· != '['))
  let rest := (name.drop base.length).toString
  if !Leash.ShellParse.isValidVarName base then none
  else if rest.isEmpty then some (base, none)
  else if rest.length > 2 && rest.endsWith "]" then some (base, some ((rest.drop 1).dropEnd 1).toString)
  else none

def appendedVal (s : ReplState) (k old v : String) : Except Failed (ReplState × String) :=
  if isIntVar s k then do
    let (s1, a) ← (evalArithInt s old).mapError (Prod.map id tagSubscript)
    let (s2, b) ← (evalArithInt s1 v).mapError (Prod.map id tagSubscript)
    .ok (s2, toString (Leash.ShellArith.wrap64 (a + b)))
  else .ok (s, shaped s k (old ++ v))

def intVal (s : ReplState) (k v : String) : Except Failed (ReplState × String) :=
  if isIntVar s k then appendedVal s k "" v else .ok (s, shaped s k v)

def elemZero (s : ReplState) (k : String) : String :=
  (match getAssocArr s k with
    | some m => assocGet "0" m
    | none => getArrayElem s k 0).getD ""

def assignElemZero (s : ReplState) (k v : String) : ReplState :=
  if isAssocName s k then assignAssocElem s k "0" v
  else if (getArray s k).isSome then (setArrayElem s k 0 v).getD s
  else assignShellVar s k v

def assignTypedVarChecked (s : ReplState) (k0 v : String) : Except Failed ReplState := do
  let k := if s.x.namerefs.isEmpty || refCycle s k0 then k0 else refName s k0
  if k == "FUNCNAME" then return s
  let (s1, val) ← intVal s k v
  if isReadonly s1 k then .error (s, s!"{k}: readonly variable")
  else if (!s1.arrays.isEmpty && (getArray s1 k).isSome) || (!s1.x.assocs.isEmpty && isAssocName s1 k) then
    .ok (assignElemZero s1 k val)
  else (assignShellVarChecked s1 k val).mapError (s1, ·)

def assignTarget (s : ReplState) (name : String) (key : Option String) (v : String) : Except Failed ReplState := do
  let some key := key | assignTypedVarChecked s name v
  let target := refName s name
  if isReadonly s target then .error (s, s!"{name}: readonly variable")
  if isAssocName s target then
    if key.isEmpty then .error (s, s!"{name}[{key}]: bad array subscript")
    let (s1, val) ← intVal s target v
    return assignAssocElem s1 target key val
  if key == "@" || key == "*" then .error (s, s!"{name}[{key}]: bad array subscript")
  let (s1, i) ← (evalArithInt s key).mapError (Prod.map id tagSubscript)
  if (sparseResolveIdx (arrayBase s1 target) i).isNone then .error (s1, s!"{name}[{key}]: bad array subscript")
  let (s2, val) ← intVal s1 target v
  match setArrayElem s2 target i val with
  | some s3 => .ok s3
  | none => .error (s2, s!"{name}[{key}]: bad array subscript")
where
  aimed (value : String) : SPart → Except String SPart
    | p =>
      let whole := match Leash.ShellParse.scanParamBrace { cs := (value ++ "}").toList.toArray, pos := 0 } with
        | .ok (.param n "" [], after) => if Leash.ShellParse.pEof after then some (SPart.param n "" []) else none
        | .ok (.arrElem n idx "" [], after) => if Leash.ShellParse.pEof after then some (SPart.arrElem n idx "" []) else none
        | _ => none
      let put := fun (op : String) (arg : List SPart) => match whole with
        | some (.arrElem n idx _ _) => SPart.arrElem n idx op arg
        | some (.param n _ _) => if op == ":sub" then .substr n arg else .param n op arg
        | _ => .lit ""
      if whole.isNone then .error s!"\x03{value}: invalid variable name"
      else match p with
        | .param _ op arg | .arrElem _ _ op arg => .ok (put op arg)
        | .substr _ spec => .ok (put ":sub" spec)
        | .each _ op arg rep => .ok (.each (put "" []) op arg rep)
        | p => .ok p
  follow (ask : SPart → IO (ReplState × Except String String)) (s : ReplState) (p : SPart) : IO (ReplState × Except String SPart) := do
    match source s p with
    | .inr target => pure (s, match p with
      | .param _ op arg =>
        if op == "" || op.endsWith "-" || op.endsWith "=" || op.endsWith "?" then .ok (.sq target)
        else if op.endsWith "+" then .ok (.dq arg)
        else .error s!"\x03{label p}: an operator on the name of a reference is not supported"
      | .arrElem _ _ _ _ => aimed target p
      | _ => .error s!"\x03{label p}: an operator on the name of a reference is not supported")
    | .inl part =>
      let (s, r) ← ask part
      pure (s, r >>= fun value => if value == "\x00" then .error s!"\x03{label p}: invalid indirect expansion" else aimed value p)
  source (s : ReplState) : SPart → SPart ⊕ String
    | .each p _ _ _ => source s p
    | .arrElem n idx _ _ => .inl (.arrElem n idx "-" [.lit "\x00"])
    | .param n _ _ | .substr n _ =>
      match s.x.namerefs.find? (·.2.1 == n) with
      | some (_, _, target) => .inr target
      | none => .inl (.param n "-" [.lit "\x00"])
    | p => .inl p
  label : SPart → String
    | .each p _ _ _ => label p
    | .param n _ _ | .arrElem n _ _ _ | .substr n _ => n
    | _ => ""
  orElse (p : SPart) : SPart × Option (List SPart) := match p with
    | .param name op arg => if isElse op then (.param name op [.lit "\x00"], some arg) else (p, none)
    | .arrElem name idx op arg => if isElse op then (.arrElem name idx op [.lit "\x00"], some arg) else (p, none)
    | _ => (p, none)
  plain (s : ReplState) : SPart → Option String
    | .param name "" _ =>
      if (s.x.place.on && (name == "RANDOM" || name == "SRANDOM")) || (s.x.shared && name == "BASHPID") || (s.posArgs.isEmpty && (name == "@" || name == "*")) then none
      else lookupParamVal s name
    | .arrElem name [.lit "@"] "" _ => match arrayVals s name with
      | [] => none
      | elems => some (" ".intercalate elems)
    | _ => none
  direct (s : ReplState) (special : List Char → List Char) (w : SWord) : Option (List (String × List Char)) :=
    let read : SPart → Option String := fun p => match p with
      | .param name "" _ => if name == "@" || name == "*" then none else plain s p
      | _ => none
    let all := fun (ts : List String) => if ts.isEmpty then none else some (ts.map (·, []))
    match w with
    | [.dq [.param "@" "" _]] => all s.posArgs
    | [.dq [.arrElem name [.lit "@"] "" _]] => all (arrayVals s name)
    | [.dq [p]] => (read p).map fun t => [(t, [])]
    | [p] => (read p).bind fun t =>
      let ifs := (getShellVar s "IFS").getD " \t\n"
      if t.isEmpty || t.any (fun (c : Char) => ifs.contains c) then none else some [(t, special t.toList)]
    | _ => none
  counted : Nat → List SPart → List SPart
    | 0, ps => ps
    | n + 1, ps => ps.map fun p => match p with
      | .tilde user => .lit ("~" ++ user)
      | .sq t => .lit ("'" ++ t ++ "'")
      | .param name op arg => if arg.isEmpty then p else .param name op (counted n arg)
      | .arrElem name idx op arg => if arg.isEmpty then p else .arrElem name idx op (counted n arg)
      | p => p
  subscript (s : ReplState) (name : String) (idx : List SPart) : List SPart := match idx with
    | [.param _ "" _] => idx
    | [.lit t] => if t.startsWith "~" && isAssocName s name then Leash.ShellParse.expandAssignTilde false idx else idx
    | _ => if isAssocName s name then Leash.ShellParse.expandAssignTilde false idx else counted 32 idx
  homed (mode : WordMode) (put keep : WordFields → String → WordFields) (user home : String) (o : WordFields) : WordFields :=
    if (mode matches .instead | .pieces) && !user.isEmpty && home == "~" ++ user then put o home else keep o home
  cut (s : ReplState) (op : String) (p : SPart) (ts : List String) : Option (List String) := match p with
    | .arrElem name _ _ _ =>
      if ts.isEmpty || !(op.startsWith "#" || op.startsWith "%") || getShellVar s "IFS" != some "" then none
      else some (if isAssocName s name || (getArray s name).isSome then ts.map (·.replace " " "\x01 ") else ts)
    | _ => none
  which : SPart → String
    | .param n _ _ | .substr n _ | .each (.param n _ _) _ _ _ | .arrElem _ [.lit n] _ _ | .arrKeys _ n | .each (.arrElem _ [.lit n] _ _) _ _ _ => n
    | _ => ""
  listed (ps : List SPart) : Bool := ps.any fun p => match p with
    | .lit _ => false
    | .param n _ [] => n == "@"
    | p => within (fun _ p => which p == "@") 32 false [p]
  spaced : SPart → SPart
    | .param "*" op arg => .param "@" op arg
    | .substr "*" spec => .substr "@" spec
    | .each (.param "*" o arg) op pat rep => .each (.param "@" o arg) op pat rep
    | p => p
  within (leaf : Bool → SPart → Bool) : Nat → Bool → List SPart → Bool
    | 0, _, _ => false
    | n + 1, inner, ps => ps.any fun p => leaf inner p || match p with
      | .param _ _ arg | .arrElem _ _ _ arg => within leaf n true arg
      | .dq ps => within leaf n inner ps
      | _ => false
  next (o : WordFields) : WordFields :=
    if o.edge matches .inside then { done := o.cur :: o.done, lists := o.lists, startsBlank := o.startsBlank, blankField := o.blankField, named := o.named } else o
  keep (empties : Bool) (o : WordFields) (t : String) : WordFields :=
    { o with cur := if t.isEmpty && !empties then o.cur else (t, true) :: o.cur, edge := .inside }
  put (quoted whole apart : Bool) (st : ReplState) (o : WordFields) (t : String) : WordFields :=
    if t.isEmpty then o else if quoted then keep (whole || apart) o t else if whole then { o with cur := (t, false) :: o.cur }
    else splitIn ((getShellVar st "IFS").getD " \t\n") o t
  splitIn (ifs : String) (o : WordFields) (t : String) : WordFields :=
    let bare := o.done.isEmpty && o.cur.isEmpty && o.edge matches .fresh
    let o := if bare && [" ", "\t", "\n"].any (t.startsWith ·) then { o with startsBlank := true } else o
    match splitIfs ifs o.edge t with
    | ([], rest, edge) => { o with cur := if rest.isEmpty then o.cur else (rest, false) :: o.cur, edge }
    | (first :: more, rest, edge) =>
      { o with
        done := more.foldl (fun d x => [(x, false)] :: d) (((first, false) :: o.cur) :: o.done)
        cur := if rest.isEmpty then [] else [(rest, false)], edge, noItems := false, blankField := o.blankField || (bare && o.startsBlank && first.isEmpty) }
  joined (sep : String) (ts : List String) (q : Bool) : List (String × Bool) := (ts.map (·, q)).intersperse (sep, false)
  pieced (ifs : String) (o : WordFields) (ps : List (String × Bool)) : List (List (String × Bool)) :=
    let o := ps.foldl (fun o x => if x.2 then { o with cur := x :: o.cur, edge := .inside } else splitIn ifs o x.1) o
    (if o.edge matches .inside then o.cur :: o.done else o.done).reverse
  flat (ifs : String) (o : WordFields) : List (String × Bool) :=
    let first := (ifs.take 1).toString
    let pieces := o.cur.reverse.filter fun x => x.2 || !x.1.isEmpty
    if !o.lists || pieces.isEmpty || (first == " " && !o.quotedLists) then pieces else
    let blank := (pieces.head?.filter (!·.2)).any fun x => [" ", "\t", "\n"].any (x.1.startsWith ·)
    let fields := (pieced ifs { edge := if blank then .blank else .fresh } pieces).map fun field =>
      match field.reverse.filter (!·.1.isEmpty) with
      | [] => if o.quotedLists || (field.filter (·.2)).length < 2 then [("", true)] else []
      | some_ => some_
    let whole := (fields.intersperse [(if o.quotedLists then first else " ", false)]).flatten
    if whole.isEmpty && !o.quotedLists then [("", true)] else whole
  resplit (ifs : String) (o : WordFields) : List (List (String × Bool)) :=
    if !o.told then [o.cur.map fun x => (x.1, true)] else
    (pieced (if ifs.isEmpty then " " else ifs) {} o.cur.reverse).map (·.map fun x => (x.1, true))
  parted (ifs : String) (ps : List SPart) : Bool :=
    let ifs := if ifs.isEmpty then " " else ifs
    within (fun inner p => match p with
      | .lit t => (loose inner t.toList).any fun x => !x.2 && ifs.contains x.1.front
      | .param _ _ _ => false
      | .arrElem _ _ op _ => op == ":sub" && which p == "*"
      | p => which p == "*") 32 false ps
  spread (ifs : String) (base o : WordFields) : WordFields :=
    let start := { base with noItems := o.noItems, lists := base.lists || o.lists, told := base.told || o.told, named := base.named || o.named }
    if o.cur.isEmpty then start else
    match (resplit ifs o).map (·.filter (!·.1.isEmpty)) with
    | [] => { start with noItems := true }
    | first :: more => more.foldl (fun o field => { next o with cur := field, edge := .inside }) { start with cur := first ++ start.cur, edge := .inside }
  loose (inner : Bool) : List Char → List (String × Bool)
    | '\\' :: c :: rest => ("\\", false) :: (String.singleton c, !inner) :: loose inner rest
    | c :: rest => (String.singleton c, !(if inner then ":<=>[\\~" else "'<>[\\~").contains c) :: loose inner rest
    | [] => []
  isElse (op : String) : Bool := !op.isEmpty && (op == ":-" || op == "-" || op == ":+" || op == "+")
  instead (name : String) (key : Option String) (op : String) : ReplState × Except String String → IO (ReplState × Except String String)
    | (s, r) =>
      if op == ":=" || op == "=" then
        if key.isNone && !Leash.ShellParse.isValidVarName name then pure (s, r >>= fun _ => .error s!"${name}: cannot assign in this way") else
        match r with
        | .error e => pure (s, .error e)
        | .ok v =>
          match assignTarget s name key v with
          | .ok next => pure (next, .ok (if key.isSome then v else (lookupParamVal next name).getD v))
          | .error (next, e) => pure (next, .error e)
      else
        let shown := match key with | some k => s!"{name}[{k}]" | none => name
        pure (s, r >>= fun m => .error s!"\x01{shown}: {m}")

def appendVar (s : ReplState) (k v : String) : Except Failed ReplState := do
  let target := refName s k
  if isReadonly s target then .error (s, s!"{k}: readonly variable")
  if refCycle s k then .error (s, s!"warning: {k}: circular name reference")
  let (s1, val) ← appendedVal s target (elemZero s target) v
  .ok (assignElemZero s1 target val)

def assignWordChecked (s : ReplState) (k v : String) : Except Failed ReplState :=
  match Leash.ShellParse.appendName k with
  | some name => appendVar s name v
  | none => assignTypedVarChecked s k v

def exportAppend (s : ReplState) (k v : String) : Except Failed ReplState := do
  .ok (exportShellVar (← appendVar s k v) (refName s k))

def prefixReadonly (s : ReplState) (k : String) : Bool :=
  isReadonly s (refName s ((Leash.ShellParse.appendName k).getD k))

def prefixVal (s : ReplState) (cmdEnv : List (String × String)) (k v : String) :
    Except Failed (ReplState × List (String × String)) := do
  match Leash.ShellParse.appendName k with
  | none => .ok (s, setAssoc (refName s k) v cmdEnv)
  | some name =>
    let target := refName s name
    let (s1, val) ← appendedVal s target ((lookupAssoc target cmdEnv).getD (elemZero s target)) v
    .ok (s1, setAssoc target val cmdEnv)

def evalExportArgs (s : ReplState) : List String → Except Failed ReplState
  | [] => .ok s
  | assign :: rest =>
    match splitEq assign with
    | some (k0, v) =>
      let app := Leash.ShellParse.appendName k0
      let k := app.getD k0
      if Leash.ShellParse.isValidVarName k then
        if isReadonly s k then
          .error (s, k ++ ": readonly variable")
        else if app.isSome then do
          evalExportArgs (← exportAppend s k v) rest
        else do
          let (s1, val) ← intVal s k v
          evalExportArgs (setEnvVar { s1 with vars := unsetAssoc k s1.vars } k val) rest
      else
        .error (s, s!"export: invalid identifier: {k}")
    | none =>
      if Leash.ShellParse.isValidVarName assign then
        evalExportArgs (exportShellVar s assign) rest
      else
        .error (s, s!"export: invalid identifier: {assign}")

def prefixNames (s : ReplState) (assigns : List (String × SWord)) : List String :=
  assigns.map (fun (k, _) => refName s ((Leash.ShellParse.appendName k).getD k))

def seesPrefix (s : ReplState) (cmd : String) : Bool :=
  (getFunc s cmd).isSome || cmd == "eval" || cmd == "source" || cmd == "."

def splitUnsetFlags (args : List String) : List Char :=
  (args.takeWhile (fun a => a.startsWith "+" || a.startsWith "-")).flatMap (fun a =>
    if a.startsWith "+" then (a.drop 1).toString.toList else [])

def setAttrs (s : ReplState) (k0 : String) (on off : List Char) : ReplState :=
  let k := refName s k0
  let st := if on.contains 'i' then markIntVar s k
    else if off.contains 'i' then { s with intVars := s.intVars.filter (· != k) } else s
  let st := if off.contains 'x' then unexportVar st k else st
  let up := on.contains 'u'
  let low := on.contains 'l'
  if !up && !low && !off.contains 'u' && !off.contains 'l' then st
  else
    let others := st.x.caseVars.filter (·.1 != k)
    { st with x.caseVars := if up != low then (k, up) :: others else others }

def enterPrefix (s : ReplState) (cmdEnv : List (String × String)) (names : List String) : ReplState :=
  { dropAttrs s names with env := cmdEnv, vars := s.vars.filter (fun p => !names.contains p.1) }

def leavePrefix (outer s : ReplState) (names : List String) : ReplState :=
  let put := fun (old cur : List (String × String)) => names.foldl (fun acc k =>
    match lookupAssoc k old with
    | some v => setAssoc k v acc
    | none => unsetAssoc k acc) cur
  { restoreAttrs outer s names with env := put outer.env s.env, vars := put outer.vars s.vars }

@[inline] def evalCmdEnvM {m : Type → Type} [Monad m]
    (expandWord : ReplState → SWord → m (ReplState × Except String String))
    (s : ReplState) (cmdEnv : List (String × String)) :
    List (String × SWord) → m (ReplState × Except String (List (String × String)))
  | [] => pure (s, .ok cmdEnv)
  | (k, vw) :: rest => do
    let (s', vr) ← expandWord s vw
    match vr with
    | .error e => pure (s', .error e)
    | .ok v =>
      match prefixVal s' cmdEnv k v with
      | .error (s'', e) => pure (s'', .error e)
      | .ok (s'', env) => evalCmdEnvM expandWord s'' env rest

def evalDeclareFlags : List Char → (Bool × Bool × Bool × Bool × Bool × List Char)
  | [] => (false, false, false, false, false, [])
  | 'a' :: r => let (_, i, ro, x, p, u) := evalDeclareFlags r; (true, i, ro, x, p, u)
  | 'i' :: r => let (a, _, ro, x, p, u) := evalDeclareFlags r; (a, true, ro, x, p, u)
  | 'r' :: r => let (a, i, _, x, p, u) := evalDeclareFlags r; (a, i, true, x, p, u)
  | 'x' :: r => let (a, i, ro, _, p, u) := evalDeclareFlags r; (a, i, ro, true, p, u)
  | 'p' :: r => let (a, i, ro, x, _, u) := evalDeclareFlags r; (a, i, ro, x, true, u)
  | c :: r => let (a, i, ro, x, p, u) := evalDeclareFlags r; (a, i, ro, x, p, c :: u)

def parseDeclArgs (args : List String) : (Bool × Bool × Bool × Bool × Bool × List String) :=
  let rec go (isA isI isR isX isP : Bool) (rest : List String) : List String → (Bool × Bool × Bool × Bool × Bool × List String)
    | [] => (isA, isI, isR, isX, isP, rest.reverse)
    | arg :: tl =>
      if arg == "--" then (isA, isI, isR, isX, isP, rest.reverse ++ tl)
      else if arg.startsWith "-" && arg.length > 1 then
        let (a, i, ro, x, p, _) := evalDeclareFlags (arg.drop 1).toString.toList
        go (isA || a) (isI || i) (isR || ro) (isX || x) (isP || p) rest tl
      else
        go isA isI isR isX isP (arg :: rest) tl
  go false false false false false [] args

def escapeDeclVal (v : String) : String :=
  String.ofList (v.toList.flatMap (fun c =>
    if c == '"' || c == '\\' || c == '$' || c == '`' then ['\\', c] else [c]))

def caseFlag (s : ReplState) (name : String) : String :=
  match s.x.caseVars.find? (·.1 == name) with
  | some (_, up) => if up then "u" else "l"
  | none => ""

def formatDeclareVar (s : ReplState) (name : String) : Option String :=
  match s.x.namerefs.find? (·.2.1 == name) with
  | some (_, _, t) => some s!"declare -n {name}=\"{t}\""
  | none =>
  match getAssocArr s name with
  | some m =>
    let elems := String.join (m.map (fun (_, k, v) => s!"[{if quoteWord k == k && k != "@" then k else "\"" ++ escapeDeclVal k ++ "\""}]=\"{escapeDeclVal v}\" "))
    let fl := (if isReadonly s name then "r" else "")
    some s!"declare -A{fl}{caseFlag s name} {name}=({elems})"
  | none =>
  match getArray s name with
  | some arr =>
    let elems := arr.map (fun (i, v) => s!"[{i}]=\"{escapeDeclVal v}\"")
    let fl := (if isReadonly s name then "r" else "") ++ (if (lookupAssoc name s.env).isSome then "x" else "")
    let flags := "a" ++ (if isIntVar s name then "i" else "") ++ fl ++ caseFlag s name
    some s!"declare -{flags} {name}=({String.intercalate " " elems})"
  | none =>
    match getShellVar s name with
    | none => none
    | some v =>
      let fl :=
        (if isIntVar s name then "i" else "") ++
        (if isReadonly s name then "r" else "") ++
        (if (lookupAssoc name s.env).isSome then "x" else "") ++ caseFlag s name
      let flags := if fl.isEmpty then "-" else fl
      some s!"declare -{flags} {name}=\"{escapeDeclVal v}\""

def isFuncKey (k : String) : Bool := k.startsWith "BASH_FUNC_" && k.endsWith "%%"

def exportListing (s : ReplState) : String :=
  let names := s.env.map (·.1) ++ s.x.toExport.filter (fun k => (lookupAssoc k s.env).isNone)
  let known := names.filter Leash.ShellParse.isValidVarName
  unlines ((sortStrings known).map (fun k => (formatDeclareVar s k).getD s!"declare -x {k}"))

structure ExportOpts where
  drop : Bool := false
  funcs : Bool := false
  print : Bool := false

def parseExportFlags (o : ExportOpts) : List String → Except String (ExportOpts × List String)
  | [] => .ok (o, [])
  | "--" :: rest => .ok (o, rest)
  | arg :: rest =>
    if !arg.startsWith "-" || arg.length < 2 then .ok (o, arg :: rest)
    else match (arg.drop 1).toString.toList.find? (fun c => !"nfp".toList.contains c) with
      | some c => .error s!"export: -{c}: invalid option"
      | none => parseExportFlags { drop := o.drop || arg.contains 'n', funcs := o.funcs || arg.contains 'f', print := o.print || arg.contains 'p' } rest

def exportFuncs (s : ReplState) (drop : Bool) (names : List String) : ReplState × EvalResult :=
  names.foldl (fun (st, r) name =>
    if (getFunc st name).isNone then (st, { ok := false, exitCode := 1, stdout := "", stderr := r.stderr ++ s!"export: {name}: not a function\n" })
    else if drop then ({ st with env := unsetAssoc (funcKey name) st.env }, r)
    else (exportFunc st name, r)) (s, okRes)

def evalExportCmd (s : ReplState) (args : List String) : ReplState × EvalResult :=
  match parseExportFlags {} args with
  | .error e => (s, errRes e 2)
  | .ok (o, names) =>
    if o.funcs then
      if names.isEmpty then
        let shown := s.env.filter (isFuncKey ·.1)
        (s, okRes (String.join (shown.map (fun (k, v) => let name := ((k.drop 10).dropEnd 2).toString; s!"{name} {v}\ndeclare -fx {name}\n"))))
      else exportFuncs s o.drop names
    else if names.isEmpty then (s, okRes (exportListing s))
    else
      eachName (fun st arg => match evalExportArgs st [arg] with
        | .error (st, e) => if tagged e then fault st e else (st, errRes e)
        | .ok st =>
          let k := (splitEq arg).elim arg (·.1)
          (if o.drop then unexportVar st ((Leash.ShellParse.appendName k).getD k) else st, okRes)) s names
where
  eachName (step : ReplState → String → ReplState × EvalResult) (s : ReplState) (names : List String) : ReplState × EvalResult :=
    names.foldl (fun (st, r) name =>
      if r.shouldExit then (st, r) else
      let (st, r') := step st name
      (st, if r'.ok then r else { r' with stderr := r.stderr ++ r'.stderr })) (s, okRes)

def evalShoptArgs (s : ReplState) (args : List String) : ReplState × EvalResult :=
  match args with
  | [] | ["-p"] =>
    let lines := (allShopts s).map (fun (n, on) =>
      if on then s!"shopt -s {n}" else s!"shopt -u {n}")
    (s, okRes (String.intercalate "\n" lines ++ "\n"))
  | "-s" :: names =>
    let rec goSet (st : ReplState) : List String → ReplState × EvalResult
      | [] => (st, okRes)
      | n :: rest =>
        match setShopt st n true with
        | some st' => goSet st' rest
        | none => (st, errRes s!"shopt: {n}: invalid shell option name\n" 1)
    goSet s names
  | "-u" :: names =>
    let rec goUnset (st : ReplState) : List String → ReplState × EvalResult
      | [] => (st, okRes)
      | n :: rest =>
        match setShopt st n false with
        | some st' => goUnset st' rest
        | none => (st, errRes s!"shopt: {n}: invalid shell option name\n" 1)
    goUnset s names
  | "-q" :: names =>
    let rec goQuery : List String → EvalResult
      | [] => okRes
      | n :: rest =>
        match getShopt s n with
        | some true => goQuery rest
        | some false => { ok := false, exitCode := 1, stdout := "", stderr := "" }
        | none => errRes s!"shopt: {n}: invalid shell option name\n" 1
    (s, goQuery names)
  | "-p" :: names =>
    let rec goPrint (acc : List String) : List String → ReplState × EvalResult
      | [] =>
        let out := unlines acc.reverse
        let off := names.any (fun n => getShopt s n == some false)
        (s, { okRes out with ok := !off, exitCode := if off then 1 else 0 })
      | n :: rest =>
        match getShopt s n with
        | some true => goPrint (s!"shopt -s {n}" :: acc) rest
        | some false => goPrint (s!"shopt -u {n}" :: acc) rest
        | none => (s, errRes s!"shopt: {n}: invalid shell option name\n" 1)
    goPrint [] names
  | _ => (s, errRes "shopt: unsupported options\n" 2)


def evalShoptCmd (s : ReplState) (args : List String) : ReplState × EvalResult :=
  match args with
  | n :: rest =>
    if n.startsWith "-" then
      let given := args.takeWhile (·.startsWith "-")
      if given.any (·.contains 'o') then goOptions (String.join given) (args.drop given.length)
      else evalShoptArgs s args
    else
      let rec goShow (acc : List (FileRules.Stream × String)) (code : Int) : List String → ReplState × EvalResult
        | [] => (s, { okRes with ok := code == 0, exitCode := code, mixed := acc.reverse })
        | m :: more =>
          match getShopt s m with
          | some on =>
            let pad := String.ofList (List.replicate (20 - m.length) ' ')
            goShow ((.out, m ++ pad ++ "\t" ++ (if on then "on" else "off") ++ "\n") :: acc) (if on then code else 1) more
          | none => goShow ((.err, s!"shopt: {m}: invalid shell option name\n") :: acc) 1 more
      goShow [] 0 (n :: rest)
  | [] => goTable
where
  goTable : ReplState × EvalResult := (s, okRes (String.join ((allShopts s).map fun (n, on) =>
    n ++ String.ofList (List.replicate (20 - n.length) ' ') ++ "\t" ++ (if on then "on" else "off") ++ "\n")))
  goOptions (flag : String) (names : List String) : ReplState × EvalResult :=
    let turned := if flag.contains 's' then some true else if flag.contains 'u' then some false else none
    match turned, names with
    | some on, _ :: _ => names.foldl (fun (st, r) n => match setOptName st n on with
        | some st' => (st', r)
        | none => (st, { errRes s!"shopt: {n}: invalid option name" with stderr := r.stderr ++ s!"shopt: {n}: invalid option name\n" })) (s, okRes)
    | _, _ =>
      let known := optionStates s
      let asked := if names.isEmpty then known.filter (fun (_, on) => turned.all (· == on)) else names.filterMap (fun n => (known.lookup n).map (n, ·))
      let missing := names.filter (fun n => (known.lookup n).isNone)
      let good := missing.isEmpty && (names.isEmpty || asked.all (·.2))
      let line := fun ((n, on) : String × Bool) =>
        if flag.contains 'p' then s!"set {if on then "-" else "+"}o {n}\n"
        else n ++ String.ofList (List.replicate (20 - n.length) ' ') ++ "\t" ++ (if on then "on" else "off") ++ "\n"
      (s, { ok := good, exitCode := if good then 0 else 1
            stdout := if flag.contains 'q' then "" else String.join (asked.map line)
            stderr := String.join (missing.map fun n => s!"shopt: {n}: invalid option name\n") })

def evalCatFast (s : ReplState) (files : Proven.Apart) : IO (Option EvalResult) := do
  let args := files.args
  let mut files : List String := []
  let mut stopOpts := false
  for a in args do
    if !stopOpts && a == "--" then
      stopOpts := true
    else if !stopOpts && a == "-" then
      files := "-" :: files
    else if !stopOpts && a.startsWith "-" then
      return none
    else
      files := a :: files
  let fileList := files.reverse
  if fileList.isEmpty then
    return none
  let mut says : List (FileRules.Stream × String) := []
  let mut code : Int := 0
  for f in fileList do
    if f == "-" then
      return none
    else
      match ← resolveSandboxPath s f with
      | .error e =>
        says := (.err, s!"cat: {f}: {e}\n") :: says
        code := 1
      | .ok full =>
        try
          let data ← IO.FS.readFile full
          says := (.out, data) :: says
        catch _ =>
          says := (.err, s!"cat: {f}: No such file or directory\n") :: says
          code := 1
  return some { okRes with ok := code == 0, exitCode := code, mixed := says.reverse }

def parseLineCountFlags (args : List String) : Option (Nat × Option String) :=
  let rec go (n : Nat) (fileOpt : Option String) (stopOpts : Bool) : List String → Option (Nat × Option String)
    | [] => some (n, fileOpt)
    | "--" :: rest => go n fileOpt true rest
    | "-n" :: numStr :: rest =>
      if stopOpts then
        match fileOpt with
        | none => go n (some "-n") true (numStr :: rest)
        | some _ => none
      else
        match numStr.toNat? with
        | some k => go k fileOpt false rest
        | none => none
    | a :: rest =>
      if !stopOpts && a.startsWith "-n" && a.length > 2 then
        match (a.drop 2).toString.toNat? with
        | some k => go k fileOpt false rest
        | none => none
      else if !stopOpts && a.startsWith "-" && a.length > 1 && (a.drop 1).toString.toList.all Char.isDigit then
        match (a.drop 1).toString.toNat? with
        | some k => go k fileOpt false rest
        | none => none
      else if !stopOpts && a.startsWith "-" && a != "-" then
        none
      else
        match fileOpt with
        | none => go n (some a) stopOpts rest
        | some _ => none
  go 10 none false args

def splitKeepNewlines (content : String) : List String :=
  if content.isEmpty then []
  else
    let rec go (cs : List Char) (cur acc : List Char) (res : List String) : List String :=
      match cs with
      | [] =>
        if cur.isEmpty then res.reverse
        else (String.ofList cur.reverse :: res).reverse
      | '\n' :: rest =>
        go rest [] [] (String.ofList ('\n' :: cur).reverse :: res)
      | c :: rest =>
        go rest (c :: cur) acc res
    go content.toList [] [] []

def evalTailFast (s : ReplState) (files : Proven.Apart) : IO (Option EvalResult) := do
  let args := files.args
  match parseLineCountFlags args with
  | none => return none
  | some (n, fileOpt) =>
    let dataRes ←
      match fileOpt with
      | none | some "-" => return none
      | some f =>
        match ← resolveSandboxPath s f with
        | .error e => pure (Except.error s!"tail: {f}: {e}\n")
        | .ok full =>
          try pure (Except.ok (← IO.FS.readFile full))
          catch _ => pure (Except.error s!"tail: {f}: No such file or directory\n")
    match dataRes with
    | .error e => return some (errRes e 1)
    | .ok content =>
      let lines := splitKeepNewlines content
      let dropN := if lines.length > n then lines.length - n else 0
      return some (okRes (String.join (lines.drop dropN)))

def countWords (content : String) : Nat :=
  let rec go (inWord : Bool) (acc : Nat) : List Char → Nat
    | [] => acc
    | c :: rest =>
      let ws := c == ' ' || c == '\t' || c == '\n' || c == '\r'
      if ws then go false acc rest
      else go true (if inWord then acc else acc + 1) rest
  go false 0 content.toList

def evalWcFast (s : ReplState) (files : Proven.Apart) : IO (Option EvalResult) := do
  let args := files.args
  let mut wantL := false
  let mut wantW := false
  let mut wantC := false
  let mut fileOpt : Option String := none
  let mut stopOpts := false
  for a in args do
    if !stopOpts && a == "--" then
      stopOpts := true
    else if !stopOpts && a.startsWith "-" && a.length > 1 then
      for c in (a.drop 1).toString.toList do
        match c with
        | 'l' => wantL := true
        | 'w' => wantW := true
        | 'c' => wantC := true
        | _ => return none
    else
      match fileOpt with
      | none => fileOpt := some a
      | some _ => return none
  let (useL, useW, useC) :=
    if !wantL && !wantW && !wantC then (true, true, true) else (wantL, wantW, wantC)
  if useL && !useW && !useC then
    if let some f := fileOpt then
      if f != "-" then
        match ← resolveSandboxPath s f with
        | .error e => return some (errRes s!"wc: {f}: {e}\n" 1)
        | .ok full =>
          try
            let buf ← IO.FS.readBinFile full
            let lc := Leash.FastScan.countNewlines buf
            return some (okRes s!"{lc} {f}\n")
          catch _ =>
            return some (errRes s!"wc: {f}: No such file or directory\n" 1)
  let (dataRes, labelOpt) ←
    match fileOpt with
    | none | some "-" => return none
    | some f =>
      match ← resolveSandboxPath s f with
      | .error e => pure (Except.error s!"wc: {f}: {e}\n", some f)
      | .ok full =>
        try pure (Except.ok (← IO.FS.readFile full), some f)
        catch _ => pure (Except.error s!"wc: {f}: No such file or directory\n", some f)
  match dataRes with
  | .error e => return some (errRes e 1)
  | .ok content =>
    let lc := content.toList.filter (· == '\n') |>.length
    let wc := countWords content
    let bc := content.utf8ByteSize
    let mut parts : List String := []
    if useL then parts := parts ++ [toString lc]
    if useW then parts := parts ++ [toString wc]
    if useC then parts := parts ++ [toString bc]
    let line :=
      match labelOpt with
      | some lbl =>
        let width := if parts.length > 1 then (toString bc).length else 0
        String.intercalate " " (parts.map fun p => String.ofList (List.replicate (width - p.length) ' ') ++ p) ++ " " ++ lbl ++ "\n"
      | none => String.intercalate " " parts ++ "\n"
    return some (okRes line)

def evalGrepFast (s : ReplState) (files : Proven.Apart) : IO (Option EvalResult) := do
  let args := files.args
  let mut fixed := false
  let mut lineNum := false
  let mut countOnly := false
  let mut ci := false
  let mut quiet := false
  let mut stopOpts := false
  let mut pos : List String := []
  for a in args do
    if !stopOpts && a == "--" then
      stopOpts := true
    else if !stopOpts && a.startsWith "-" && a.length > 1 then
      for c in (a.drop 1).toString.toList do
        match c with
        | 'F' => fixed := true
        | 'n' => lineNum := true
        | 'c' => countOnly := true
        | 'i' => ci := true
        | 'q' => quiet := true
        | _ => return none
    else
      pos := a :: pos
  match pos.reverse with
  | [_] => return none
  | [pat, f] =>
    if !fixed && !isPlainLiteralRegex pat || pat.contains '\n' || ci && pat.toList.any (fun (c : Char) => c.toNat > 127) then return none
    if f == "-" then return none
    match ← resolveSandboxPath s f with
    | .error e => return some (errRes s!"grep: {f}: {e}\n" 2)
    | .ok full =>
      try
        if !ci && !pat.isEmpty then
          let buf ← IO.FS.readBinFile full
          let patBytes := pat.toUTF8
          if quiet then
            let cnt := Leash.FastScan.grepFastCount buf patBytes
            return some { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := "", stderr := "" }
          else if countOnly then
            let cnt := Leash.FastScan.grepFastCount buf patBytes
            return some { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := s!"{cnt}\n", stderr := "" }
          else
            let (out, cnt) := Leash.FastScan.grepFastLines buf patBytes lineNum
            return some { ok := cnt > 0, exitCode := if cnt > 0 then 0 else 1, stdout := out, stderr := "" }
        else
          let content ← IO.FS.readFile full
          let (lines, count) := grepContent ci lineNum countOnly pat "" content
          if quiet then
            return some { ok := count > 0, exitCode := if count > 0 then 0 else 1, stdout := "", stderr := "" }
          else if countOnly then
            return some { ok := count > 0, exitCode := if count > 0 then 0 else 1, stdout := toString count ++ "\n", stderr := "" }
          else
            let out := unlines lines
            return some { ok := count > 0, exitCode := if count > 0 then 0 else 1, stdout := out, stderr := "" }
      catch _ =>
        return some (errRes s!"grep: {f}: No such file or directory\n" 2)
  | _ => return none

def evalLsFast (s : ReplState) (args : List String) : IO (Option EvalResult) := do
  let mut showAll := false
  let mut almostAll := false
  let mut stopOpts := false
  let mut targetOpt : Option String := none
  for a in args do
    if !stopOpts && a == "--" then
      stopOpts := true
    else if !stopOpts && a.startsWith "-" && a.length > 1 then
      for c in (a.drop 1).toString.toList do
        match c with
        | '1' => pure ()
        | 'a' => showAll := true
        | 'A' => almostAll := true
        | _ => return none
    else
      match targetOpt with
      | none => targetOpt := some a
      | some _ => return none
  let target := targetOpt.getD "."
  match ← resolveSandboxPath s target with
  | .error e => return some (errRes s!"ls: {target}: {e}\n" 2)
  | .ok full =>
    let fp := System.FilePath.mk full
    let isD ← try fp.isDir catch _ => pure false
    if !isD then return none
    try
      let entries ← fp.readDir
      let mut names : List String := []
      if showAll then
        names := ["..", "."]
      for e in entries do
        let nm := e.fileName
        if showAll then names := nm :: names
        else if almostAll then
          if nm != "." && nm != ".." then names := nm :: names
        else
          if !nm.startsWith "." then names := nm :: names
      let sorted := sortStrings names
      let out := unlines sorted
      return some (okRes out)
    catch _ =>
      return some (errRes s!"ls: cannot open directory '{target}': Permission denied\n" 2)

@[inline] def forArithRound {m : Type → Type} [Monad m]
    (expandPs : ReplState → List SPart → m (ReplState × Except String String))
    (evalOne : ReplState → SCmd → m (ReplState × EvalResult))
    (condPs stepPs : List SPart) (body : SCmd) (st : LoopSt) : m LoopStep := do
  let arith := fun (s : ReplState) (ps : List SPart) => do
    let (s1, r) ← expandPs s ps
    match r with
    | .error e => pure (s1, Except.error (tagExpansion e))
    | .ok raw =>
      match evalArithInt s1 raw with
      | .error (s2, e) => pure (s2, Except.error e)
      | .ok (s2, v) => pure (s2, Except.ok (v != 0))
  let fail := fun (s : ReplState) (out err e : String) =>
    let (s1, r) := arithFault s e
    leaveLoop s1 out (err ++ r.stderr) r r.flow r.shouldExit
  let (s1, go) ← if condPs.isEmpty then pure (st.cur, Except.ok true) else arith st.cur condPs
  match go with
  | .error e => pure (fail s1 st.out st.err e)
  | .ok false => pure (finishLoop s1 st.out st.err st.code)
  | .ok true =>
    let (s2, rb) ← evalOne s1 body
    let out2 := st.out ++ rb.stdout
    let err2 := st.err ++ rb.stderr
    if rb.shouldExit then pure (leaveLoop s2 out2 err2 rb rb.flow true)
    else match flowAfterBody rb.flow with
      | some fl => pure (leaveLoop s2 out2 err2 rb fl)
      | none =>
        let (s3, r) ← if stepPs.isEmpty then pure (s2, Except.ok true) else arith s2 stepPs
        match r with
        | .error e => pure (fail s3 out2 err2 e)
        | .ok _ => pure (.inl ⟨s3, out2, err2, rb.exitCode⟩)

def isKeyedWord : SWord → Bool
  | [.keyed _ _ _] => true
  | _ => false

abbrev GlobField := String × List Char

def expandGlobPattern (expanded : IO (ReplState × Except String (List GlobField))) :
    IO (ReplState × Except String (List String)) := do
  let (s, r) ← expanded
  match r with
  | .error e => pure (s, .error e)
  | .ok fields =>
    if fields.all (·.2.isEmpty) then pure (s, .ok (fields.map (·.1))) else
    expandWordsM (fun s (plain, pat) => do
      let pat := if s.noglob then [] else pat
      let found ← if Leash.ShellGlob.hasGlobMeta pat || (s.x.extglob && Leash.ShellGlob.hasExtOp pat) then do
          let (isAbs, rest) := match pat with
            | '/' :: r => (true, r)
            | r => (false, r)
          let hits ← expandGlobSegs (workDir s) isAbs (Leash.ShellGlob.splitSlash rest) s.sandboxRoot s.dotglob s.x.extglob s.x.globstar s.x.nocaseglob
          pure (sortStrings hits)
        else pure [plain]
      if found.isEmpty && s.x.failglob then return (s, .error s!"no match: {plain}")
      pure (s, .ok (if found.isEmpty && !s.nullglob then [plain] else found))) s [] fields

def collectArrOps
    (expandIdx : ReplState → List SPart → IO (ReplState × Except String String))
    (expandWs : ReplState → List SWord → IO (ReplState × Except String (List GlobField)))
    (cur : ReplState) (acc : List (Option (String × Bool) × GlobField)) :
    List SWord → IO (ReplState × Except String (List (Option (String × Bool) × GlobField)))
  | [] => pure (cur, .ok acc.reverse)
  | w :: rest => do
    match w with
    | [.keyed idxPs valPs app] =>
      let (c1, kr) ← expandIdx cur [.dq idxPs]
      let (c2, vr) ← expandIdx c1 valPs
      match kr, vr with
      | .ok k, .ok v => collectArrOps expandIdx expandWs c2 ((some (k, app), (v, [])) :: acc) rest
      | .error e, _ | _, .error e => pure (c2, .error e)
    | _ =>
      let (c1, r) ← expandWs cur [w]
      match r with
      | .error e => pure (c1, .error e)
      | .ok vs => collectArrOps expandIdx expandWs c1 (vs.reverse.map (fun v => (none, v)) ++ acc) rest

def fillIndexed (name : String) (cur : ReplState) (arr : SparseArray) (next : Nat) :
    List (Option (String × Bool) × String) → Except Failed (ReplState × SparseArray)
  | [] => .ok (cur, arr)
  | (none, v) :: rest => do
    let (c, val) ← (intVal cur name v).mapError (Prod.map (setArraySparse · name arr) id)
    fillIndexed name c (insertSparseElem next val arr) (next + 1) rest
  | (some (k, app), v) :: rest => do
    let (c, i) ← (evalArithInt cur k).mapError (Prod.map (setArraySparse · name arr) tagSubscript)
    let some at_ := sparseResolveIdx arr i | .error (setArraySparse c name arr, s!"[{k}]={v}: bad array subscript")
    let (c1, val) ← (if app then appendedVal c name ((lookupSparseElem at_ arr).getD "") v else intVal c name v).mapError
      (Prod.map (setArraySparse · name arr) id)
    fillIndexed name c1 (insertSparseElem at_ val arr) (at_ + 1) rest

def assignArrayElems
    (expandIdx : ReplState → List SPart → IO (ReplState × Except String String))
    (expandWs : ReplState → List SWord → IO (ReplState × Except String (List GlobField)))
    (s : ReplState) (name : String) (append assoc : Bool) (elems : List SWord) :
    IO (ReplState × Except String Unit) := do
  if !assoc && !isIntVar s name && s.x.caseVars.isEmpty && !elems.any isKeyedWord then
    let (s1, er) ← expandGlobPattern (expandWs s elems)
    match er with
    | .error e => return (s1, .error e)
    | .ok vals => return ((if append then appendArrayList s1 name vals else setArrayList s1 name vals), .ok ())
  let elems := elems.map fun w => match w with
    | [.keyed idx val app] => [.keyed (if assoc then Leash.ShellParse.expandAssignTilde false idx else assignTarget.counted 32 idx) val app]
    | w => w
  let (cur, er) ← collectArrOps expandIdx expandWs s [] elems
  let (cur, er) ← match er with
    | .error e => pure (cur, .error e)
    | .ok ops => expandWordsM (fun st (key, field) => match key with
        | some _ => pure (st, .ok [(key, field.1)])
        | none => do
          let (st, r) ← expandGlobPattern (pure (st, .ok [field]))
          pure (st, r.map (·.map (none, ·)))) cur [] ops
  match er with
  | .error e => pure (cur, .error e)
  | .ok ops =>
    if assoc then
      let ops := ops.map (fun (ko, v) => (ko, if ko.isSome then shaped cur name v else v))
      let (m, pend) := ops.foldl (fun (m, pend) (ko, v) =>
        match ko, pend with
        | some (k, app), _ => (assocSet 1024 k (if app then (assocGet k m).getD "" ++ v else v) m, pend)
        | none, some k => (assocSet 1024 k (shaped cur name v) m, none)
        | none, none => (m, some v)) (if append then (getAssocArr s name).getD [] else [], none)
      pure (setAssocArr cur (name) (match pend with | some k => assocSet 1024 k "" m | none => m), .ok ())
    else
      let arr0 : SparseArray := if append then arrayBase s name else []
      match fillIndexed name cur arr0 (if append then ((sparseMaxIdx arr0).map (· + 1)).getD 0 else 0) ops with
      | .ok (c, arr) => pure (setArraySparse c name arr, .ok ())
      | .error (c, e) => pure (c, .error e)

def splitDeclArgs (args : List String) : List Char × List String :=
  let isOpt := fun (a : String) => (a.startsWith "-" || a.startsWith "+") && a.length > 1
  let fl := (args.filter (fun a => a.startsWith "-" && a.length > 1)).foldl (fun acc a => acc ++ (a.drop 1).toString.toList) []
  (fl, args.filter (fun a => !isOpt a))

def saveLocalAssocBinding (s : ReplState) (k : String) : ReplState :=
  match s.x.localAssocs with
  | [] => s
  | frame :: rest =>
    if frame.any (fun (n, _) => n == k) then s
    else { s with x.localAssocs := ((k, getAssocArr s k) :: frame) :: rest }

def restoreLocalAssocs (s : ReplState) (frame : List (String × Option AssocArr)) : ReplState :=
  frame.foldl (fun st (k, prev) =>
    match prev with
    | some m => setAssocArr st k m
    | none => unsetAssocArr st k) s

def taggedRes (kw e : String) : EvalResult :=
  { errRes (prefixError kw e) with stderr := prefixError kw e ++ "\n" }

def declOne (kw : String) (has : Char → Bool) (off : List Char) (mkLocal : Bool) (depth : Nat) (st0 : ReplState) (item : String) :
    Except (ReplState × EvalResult) ReplState :=
  let (k0, vOpt) := match splitEq item with
    | some (k, v) => (k, some v)
    | none => (item, none)
  let app := vOpt.isSome && (Leash.ShellParse.appendName k0).isSome
  let k := if app then (Leash.ShellParse.appendName k0).getD k0 else k0
  if !Leash.ShellParse.isValidVarName k then .error (st0, errRes s!"{kw}: `{item}': not a valid identifier" 1)
  else
  let fresh := app && mkLocal && !(st0.locals.headD []).any (·.1 == k)
  let st := if mkLocal then saveLocalAssocBinding (saveLocalArrayBinding (saveLocalBinding st0 k) k) k else st0
  let st := if mkLocal && k == "OPTIND" then { st with getoptsIdx := 1, getoptsPos := 0 } else st
  let st := if fresh then unsetAssocArr (unsetArray (unsetVar st k) k) k else st
  if has 'n' then
    if vOpt == some k then .error (st0, errRes s!"{kw}: {k}: nameref variable self references not allowed" 1)
    else .ok { st with x.namerefs := (depth, k, vOpt.getD "") :: st.x.namerefs.filter (fun e => !(e.1 == depth && e.2.1 == k)) }
  else
    let st := setAttrs st k (['i', 'u', 'l'].filter has) off
    let failed := fun ((s1, e) : Failed) => (if tagged e then s1 else st0, taggedRes kw e)
    let r : Except (ReplState × EvalResult) ReplState :=
      if app then
        let st :=
          if has 'A' && !isAssocName st k then setAssocArr st k []
          else if has 'a' && (getArray st k).isNone then setArraySparse st k (arrayBase st k)
          else st
        (appendVar st k (vOpt.getD "")).mapError failed
      else if has 'A' then
        let st := if mkLocal || !isAssocName st k then setAssocArr st k [] else st
        .ok (match vOpt with | some v => assignAssocElem st k "0" v | none => st)
      else if has 'a' then
        let st := if mkLocal || (getArray st k).isNone then setArraySparse st k [] else st
        .ok (match vOpt with | some v => (setArrayElem st k 0 v).getD st | none => st)
      else
        match vOpt with
        | some v => (assignTypedVarChecked st k v).mapError failed
        | none => .ok (if mkLocal then unsetVar st k else st)
    r.map (fun st => let st := if has 'r' then markReadonly st k else st; if has 'x' then exportShellVar st k else st)

def declAll (kw : String) (has : Char → Bool) (off : List Char) (mkLocal : Bool) (depth : Nat) :
    ReplState → List String → ReplState × EvalResult :=
  evalExportCmd.eachName fun st it =>
    let (k, vOpt) := match splitEq it with
      | some (k, v) => (k, some v)
      | none => (it, none)
    let app := vOpt.isSome && k.endsWith "+"
    let elem := if ["declare", "typeset", "local"].contains kw then parseArraySubscript (if app then (k.dropEnd 1).toString else k) else none
    let step : Except (ReplState × EvalResult) ReplState := match elem with
      | none => declOne kw has off mkLocal depth st it
      | some (base, idx) => do
        let here := (st.localArrays.headD []).any (·.1 == base) || (st.x.localAssocs.headD []).any (·.1 == base)
        let fresh := mkLocal && !here
        let has' := fun (c : Char) => c != 'r' && has c || c == 'a' && !has 'A' && (fresh || (vOpt.isNone && !isAssocName st base))
        let st1 ← declOne kw has' off fresh depth st base
        let st1 := if !has 'A' && vOpt.isSome && !fresh && !(isAssocName st base) && (getArray st base).isNone then setArraySparse st1 base (arrayBase st base) else st1
        let st2 ← match vOpt with
          | none => .ok st1
          | some v =>
            let failed := fun ((s1, e) : Failed) => (s1, taggedRes kw e)
            let old ← if !app then .ok none else match getAssocArr st1 base with
              | some m => .ok (assocGet idx m)
              | none => ((evalArithInt st1 idx).map fun (s1, i) => getArrayElem s1 base i).mapError failed
            let joined ← match old with
              | some o => (appendedVal st1 (refName st1 base) o v).mapError failed
              | none => .ok (st1, v)
            (assignTarget joined.1 base (some idx) joined.2).mapError failed
        .ok (if has 'r' then markReadonly st2 base else st2)
    match step with
    | .ok st' => (st', okRes)
    | .error (st', r) => if tagged r.stderr then fault st' r.stderr else (st', r)

def evalDeclareCmd (s : ReplState) (kw : String) (args : List String) : ReplState × EvalResult :=
  let (fl, items) := splitDeclArgs args
  let has := fun (c : Char) => fl.contains c
  let isLocalKw := kw == "local"
  if isLocalKw && s.locals.isEmpty then (s, errRes "local: can only be used in a function")
  else if has 'f' || has 'F' then
    let names := if items.isEmpty then sortStrings (s.funcs.map (·.1)) else items
    let found := names.map (fun n => (n, getFunc s n))
    let ok := found.all (·.2.isSome)
    (s, { okRes with ok := ok, exitCode := if ok then 0 else 1, mixed := found.filterMap fun (n, body) => body.map fun src =>
      (.out, if has 'F' then (if items.isEmpty then s!"declare -f {n}\n" else n ++ "\n") else s!"{n} () \n{src}\n") })
  else if has 'p' || (items.isEmpty && !isLocalKw) then
    let names := if items.isEmpty then sortStrings (s.vars.map (·.1) ++ s.arrays.map (·.1) ++ s.x.assocs.map (·.1)) else items
    let found := names.map (fun n => (n, formatDeclareVar s n))
    let ok := items.isEmpty || found.all (·.2.isSome)
    (s, { okRes with ok := ok, exitCode := if ok then 0 else 1, mixed := found.filterMap fun
      | (_, some l) => some (.out, l ++ "\n")
      | (n, none) => if items.isEmpty then none else some (.err, s!"{kw}: {n}: not found\n") })
  else
    let mkLocal := !s.locals.isEmpty && (isLocalKw || !has 'g')
    declAll kw has (splitUnsetFlags args) mkLocal (if mkLocal then s.locals.length else 0) s items

def mapfileSplit (delim : Char) (strip : Bool) : List Char → List Char → List String → List String
  | [], cur, acc => (if cur.isEmpty then acc else String.ofList cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == delim then mapfileSplit delim strip rest [] (String.ofList (if strip then cur.reverse else (c :: cur).reverse) :: acc)
    else mapfileSplit delim strip rest (c :: cur) acc

structure MapOpts where
  strip : Bool := false
  delim : Char := '\n'
  count : Nat := 0
  skip : Nat := 0
  origin : Option Nat := none
  name : String := "MAPFILE"

def parseMapfileArgs (o : MapOpts) : List String → MapOpts
  | [] => o
  | "-t" :: r => parseMapfileArgs { o with strip := true } r
  | "-d" :: d :: r => parseMapfileArgs { o with delim := d.toList.headD '\x00' } r
  | "-n" :: v :: r => parseMapfileArgs { o with count := v.toNat?.getD 0 } r
  | "-s" :: v :: r => parseMapfileArgs { o with skip := v.toNat?.getD 0 } r
  | "-O" :: v :: r => parseMapfileArgs { o with origin := v.toNat? } r
  | "-u" :: _ :: r | "-C" :: _ :: r | "-c" :: _ :: r => parseMapfileArgs o r
  | a :: r => parseMapfileArgs { o with name := a } r

def evalMapfile (s : ReplState) (args : List String) (data : String) : ReplState × EvalResult :=
  let { strip, delim, count, skip, origin, name } := parseMapfileArgs {} args
  if !Leash.ShellParse.isValidVarName name then (s, errRes s!"mapfile: `{name}': not a valid identifier" 1)
  else
    let lines0 := (mapfileSplit delim strip data.toList [] []).drop skip
    let lines := if count > 0 then lines0.take count else lines0
    match origin with
    | none => (setArrayList s name lines, okRes)
    | some o =>
      let st := ((List.range lines.length).zip lines).foldl (fun st (i, v) => (setArrayElem st name (Int.ofNat (o + i)) v).getD st) s
      (st, okRes)

def ctrlKeyChar (c : Char) : Char :=
  if c == '?' then Char.ofNat 127 else Char.ofNat (c.toUpper.toNat % 32)

def decodeKeySeq : List Char → List Char
  | [] => []
  | '\\' :: 'C' :: '-' :: c :: rest => ctrlKeyChar c :: decodeKeySeq rest
  | '\\' :: 'M' :: '-' :: rest => '\x1b' :: decodeKeySeq rest
  | '\\' :: 'e' :: rest => '\x1b' :: decodeKeySeq rest
  | '\\' :: 't' :: rest => '\t' :: decodeKeySeq rest
  | '\\' :: 'n' :: rest => '\n' :: decodeKeySeq rest
  | '\\' :: 'r' :: rest => '\r' :: decodeKeySeq rest
  | '\\' :: 'a' :: rest => '\x07' :: decodeKeySeq rest
  | '\\' :: c :: rest => c :: decodeKeySeq rest
  | c :: rest => c :: decodeKeySeq rest

def stripBindQuotes (cs : List Char) : String :=
  let t := cs.dropWhile (· == ' ')
  match t, t.getLast? with
  | q :: rest, some q' =>
    if (q == '"' || q == '\'') && q == q' && rest.length > 0 then String.ofList rest.dropLast
    else String.ofList t
  | _, _ => String.ofList t

def parseBindSpec (spec : String) : Option (String × String) :=
  match spec.toList with
  | '"' :: rest =>
    let seq := rest.takeWhile (· != '"')
    match (rest.dropWhile (· != '"')).drop 1 with
    | ':' :: cmd => some (String.ofList seq, stripBindQuotes cmd)
    | _ => none
  | cs =>
    let seq := cs.takeWhile (· != ':')
    match cs.dropWhile (· != ':') with
    | ':' :: cmd => some (String.ofList seq, stripBindQuotes cmd)
    | _ => none

def evalBindArgs (s : ReplState) (args : List String) : ReplState × EvalResult :=
  let warn := if s.x.hooks then "" else "bind: warning: line editing not enabled\n"
  let kb := s.x.keyBinds
  let keyOf := fun (n : String) => String.ofList (decodeKeySeq n.toList)
  let rec addAll (acc : List (String × String × String)) : List String → List (String × String × String) × String
    | [] => (acc, "")
    | sp :: rest =>
      match parseBindSpec sp with
      | some (n, c) => addAll ((keyOf n, n, c) :: acc.filter (·.1 != keyOf n)) rest
      | none => (acc, s!"bind: {sp}: missing colon separator\n")
  let (kb', out, err) : List (String × String × String) × String × String := match args with
    | ["-X"] => (kb, String.join (sortStrings (kb.map (fun ((_, n, c) : String × String × String) => s!"\"{n}\" \"{c}\"\n"))), "")
    | "-x" :: specs => let (k, e) := addAll kb specs; (k, "", e)
    | "-r" :: seqs =>
      let keys := seqs.map (fun q => keyOf (((parseBindSpec (q ++ ":")).map Prod.fst).getD q))
      (kb.filter (fun b => !keys.contains b.1), "", "")
    | _ => (kb, "", "")
  let code : Int := if err.isEmpty then 0 else 1
  ({ s with x.keyBinds := kb' }, { ok := code == 0, exitCode := code, stdout := out, stderr := warn ++ err })

def compOptsWithArg : List String := ["-o", "-W", "-A", "-G", "-C", "-X", "-P", "-S", "-a"]

def parseCompleteArgs : List String → Option String × Bool × List String
  | [] => (none, false, [])
  | "-F" :: fn :: rest => let (_, r, cs) := parseCompleteArgs rest; (some fn, r, cs)
  | "-r" :: rest => let (f, _, cs) := parseCompleteArgs rest; (f, true, cs)
  | o :: rest =>
    if o.startsWith "-" && o.length > 1 then
      if compOptsWithArg.contains o then (parseCompleteArgs (rest.drop 1)) else parseCompleteArgs rest
    else
      let (f, r, cs) := parseCompleteArgs rest
      (f, r, o :: cs)
termination_by xs => xs.length
decreasing_by all_goals simp_wf <;> (try simp) <;> omega

def evalCompleteArgs (s : ReplState) (args : List String) : ReplState × EvalResult :=
  let (args, words) := listed args
  let (fnOpt, rm, cmds) := parseCompleteArgs args
  if words.isNone && fnOpt.isNone && !rm && !cmds.isEmpty && !args.contains "-p" then
    (s, errRes s!"complete: {String.intercalate " " args}: only -F FUNCTION and -W WORDS are supported" 2) else
  if let some w := words then
    if !plain w then (s, errRes "complete: -W: a list with quotes, $, ` or \\ is not supported") else
    if cmds.isEmpty then (s, errRes "complete: usage: complete [-pr] [-F function] [-W wordlist] [name ...]" 2) else
    ({ s with x.compSpecs := cmds.foldl (fun m c => assocSet 512 c ("\x01" ++ w) m) s.x.compSpecs }, okRes)
  else
  let cs := s.x.compSpecs
  let says : List (FileRules.Stream × String) := (if cmds.isEmpty then cs.map (·.2.1) else cmds).map fun c =>
    match assocGet c cs with
    | some fn => (.out, if fn.startsWith "\x01" then s!"complete -W {inSingle (fn.drop 1).toString} {c}\n" else s!"complete -F {fn} {c}\n")
    | none => (.err, s!"complete: {c}: no completion specification\n")
  let (cs', mixed) : AssocArr × List (FileRules.Stream × String) :=
    match rm, fnOpt with
    | true, _ => (if cmds.isEmpty then [] else cmds.foldl (fun m c => assocDel c m) cs, says.filter (·.1 == .err))
    | false, some fn => (cmds.foldl (fun m c => assocSet 512 c fn m) cs, [])
    | false, none => (cs, says)
  let ok := mixed.all (·.1 == .out)
  ({ s with x.compSpecs := cs' }, { okRes with ok := ok, exitCode := if ok then 0 else 1, mixed := mixed })
where
  listed : List String → List String × Option String
    | "-W" :: w :: rest => let (more, _) := listed rest; (more, some w)
    | "-F" :: fn :: rest => let (more, w) := listed rest; ("-F" :: fn :: more, w)
    | a :: rest => let (more, w) := listed rest; (a :: more, w)
    | [] => ([], none)
  plain (w : String) : Bool := !w.toList.any ("'\"$`\\".toList.contains ·)
  inSingle (w : String) : String := "'" ++ w.replace "'" "'\\''" ++ "'"
  matching (words start : String) : List String :=
    (words.split Char.isWhitespace).toList.map (·.toString) |>.filter (fun w => !w.isEmpty && w.startsWith start)
  offered : List String → EvalResult
    | "-W" :: words :: rest =>
      match if rest.head? == some "--" then rest.drop 1 else rest with
      | [] => found words ""
      | [start] => found words start
      | _ => refused
    | _ => refused
  found (words start : String) : EvalResult :=
    if !plain words then errRes "compgen: -W: a list with quotes, $, ` or \\ is not supported" 2 else
    let hits := matching words start
    { okRes (unlines hits) with ok := !hits.isEmpty, exitCode := if hits.isEmpty then 1 else 0 }
  refused : EvalResult := errRes "compgen: only compgen -W WORDS [--] [PREFIX] is supported" 2

def hookFns (s : ReplState) (name : String) : List String :=
  (if (getFunc s name).isSome then [name] else []) ++
    ((getArray s (name ++ "_functions")).map sparseValues).getD []

def trapRank (sig : String) : Nat :=
  match sig with
  | "EXIT" => 0 | "HUP" => 1 | "INT" => 2 | "QUIT" => 3 | "TERM" => 15
  | "DEBUG" => 100 | "ERR" => 101 | "RETURN" => 102 | _ => ((signalOf sig).map (·.2)).getD 99

def trapLine (sig act : String) : String :=
  let q := String.join (act.toList.map (fun c => if c == '\'' then "'\\''" else String.singleton c))
  s!"trap -- '{q}' {if (signalOf sig).isSome then "SIG" ++ sig else sig}"

def leafPost (run : ReplState → SCmd → IO (ReplState × EvalResult)) (supp : Bool) (codes : List Int)
    (r : ReplState × EvalResult) (left : Nat := 0) : IO (ReplState × EvalResult) := do
  let (s0, res) := r
  let s := { s0 with x.pipeStatus := if codes.isEmpty then [res.exitCode] else codes }
  if supp || res.exitCode == 0 || res.shouldExit || res.flow != .none then return (s, res)
  if left != 0 && s.x.stageFuel == left then return (s, res)
  match getTrap s "ERR" with
  | none => pure (s, res)
  | some tc =>
    match parseScript tc (if s.x.place.on then some s.x.place.line else none) with
    | .error e =>
      reportSyntax "trap" e
      pure (s, res)
    | .ok c =>
      if tc.isEmpty then return (s, res)
      let (s2, tr) ← settleFault <$> run { setLastExit s res.exitCode with x.trapExit := some res.exitCode, x.place.trapping := true } c
      let s2 := { s2 with x.trapExit := s.x.trapExit, x.place := { s2.x.place with line := s.x.place.line, trapping := s.x.place.trapping } }
      if tr.shouldExit then
        return (s2, { tr with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })
      pure (setLastExit s2 res.exitCode, { res with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })

def runTrapCmd (run : ReplState → SCmd → IO (ReplState × EvalResult)) (sig : String)
    (s : ReplState) (res : EvalResult) : IO (ReplState × EvalResult) := do
  if s.x.abort.isSome then return (s, res)
  match getTrap s sig with
  | none => pure (s, res)
  | some tc =>
    if tc.isEmpty then return (s, res)
    match parseScript tc (if s.x.place.on then some s.x.place.line else none) with
    | .error e =>
      reportSyntax "trap" e
      pure (s, res)
    | .ok c =>
      let (s2, tr) ← settleFault <$> run { s with x.place.trapping := true } c
      let s2 := { s2 with x.place := { s2.x.place with line := s.x.place.line, trapping := s.x.place.trapping } }
      if tr.shouldExit then
        return (s2, { tr with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })
      pure (setLastExit s2 s.lastExit, { res with stdout := res.stdout ++ tr.stdout, stderr := res.stderr ++ tr.stderr })

def readStdinText : IO String := do
  pure (decode (← readAll 0))

def fastFilesOk (s : ReplState) (args : List String) : IO (Option Bool) := do
  let mut seen := false
  let mut failing := false
  for a in args do
    if a == "-" then return none
    if a.startsWith "-" then
      failing := failing || a == "--"
      continue
    match ← resolveSandboxPath s a with
    | .error _ => failing := true
    | .ok full =>
      let fp := System.FilePath.mk full
      if ← fp.pathExists then
        let md ← fp.metadata
        match md.type with
        | .file =>
          if md.byteSize > 1048576 then return none
          let bytes ← try IO.FS.readBinFile fp catch _ => return none
          if (String.fromUTF8? bytes).isNone || bytes.foldl (fun found x => found || x == 0) false then return none
          seen := true
        | _ => return none
      else failing := true
  pure (if seen then some failing else none)
where
  opening (path : String) (n : Nat) : IO ByteArray := do
    try (← IO.FS.Handle.mk path .read).read (USize.ofNat n) catch _ => pure (encode "\x7fELF")
  own (env : List (String × String)) (cmd : String) : IO Bool := do
    if env.any (fun (k, _) => k == "POSIXLY_CORRECT" || cmd == "tail" && k == "_POSIX2_VERSION") then return false
    match ← findInPathExt env cmd with
    | none => pure true
    | some path => pure ((← opening path 4).toList == [127, 69, 76, 70])

def utf8Tail (b : UInt8) : Nat :=
  if b ≥ 0xC2 && b < 0xE0 then 1 else if b ≥ 0xE0 && b < 0xF0 then 2 else if b ≥ 0xF0 && b < 0xF5 then 3 else 0

def readCharsLoop (deadline : Option Nat) (mask : Nat) (fd : UInt32) (delim : Option UInt8) (raw : Bool) : Nat → ByteArray → IO (ByteArray × Bool)
  | 0, acc => pure (acc, true)
  | left + 1, acc => do
    match ← readByte fd mask deadline with
    | none => pure (acc, false)
    | some b =>
      if delim == some b then return (acc, true)
      if !raw && b == 92 then
        match ← readByte fd mask deadline with
        | none => return (acc, false)
        | some next =>
          if next == 10 then return ← readCharsLoop deadline mask fd delim raw (left + 1 - 1) acc
          return ← readCharsLoop deadline mask fd delim raw left ((acc.push 92).push next)
      let mut out := acc.push b
      for _ in [0:utf8Tail b] do
        match ← readByte fd mask deadline with
        | some c => out := out.push c
        | none => return (out, false)
      readCharsLoop deadline mask fd delim raw left out

def oddBackslashes (b : ByteArray) : Bool :=
  (b.toList.reverse.takeWhile (· == 92)).length % 2 == 1

def readLineLoop (deadline : Option Nat) (mask : Nat) (fd : UInt32) (delim : UInt8) (raw : Bool) : Nat → ByteArray → IO (ByteArray × Bool)
  | 0, acc => pure (acc, false)
  | fuel + 1, acc => do
    let (chunk, found) ← readDelim fd delim mask deadline
    let joined := acc ++ chunk
    if !raw && found && oddBackslashes joined then
      let kept := joined.extract 0 (joined.size - 1)
      readLineLoop deadline mask fd delim raw fuel (if delim == 10 then kept else kept.push delim)
    else pure (joined, found)

def settleBeside (s : ReplState) (fd : UInt32) (mask : Nat) (deadline : Option Nat) : IO ReplState := do
  let mut st := s
  repeat
    let others := pendingSubs st
    if others.isEmpty then break
    if ← inputWaiting fd then break
    let beside ← watchFds others
    let woken ← awaitWithin deadline fd mask beside
    for other in beside do closeFd other
    st ← settleJobs st
    if !woken || (pendingSubs st).length == others.length then break
  pure st

def evalShellRead (s : ReplState) (args : List String) (prefixIfs : Option String) (started : Nat) :
    IO (ReplState × EvalResult) := do
  match parseReadOpts (args.foldl (fun n a => n + a.length + 1) 16) {} args with
  | .error e => pure (s, errRes e (if e.endsWith "timeout specification" then 1 else 2))
  | .ok o =>
    let fd := UInt32.ofNat o.fd
    if !(← isOpen fd) then return (s, errRes s!"read: {o.fd}: invalid file descriptor: Bad file descriptor")
    let mask := readMask s
    if o.timeout == some 0 then
      let ready ← awaitWithin o.timeout fd 0
      return (s, { okRes with ok := ready, exitCode := if ready then 0 else 1 })
    let deadline := o.timeout.map (started + ·)
    let s ← settleBeside s fd mask deadline
    let (bytes, complete) ← match o.limit with
      | some n => readCharsLoop deadline mask fd (if o.exact then none else some o.delim) o.raw n ByteArray.empty
      | none => readLineLoop deadline mask fd o.delim o.raw (1 <<< 40) ByteArray.empty
    let ended ← if complete || s.x.fatalMask == 0 then pure 0 else pure ((← pendingSignal s.x.fatalMask).getD 0)
    let late ← if complete || ended != 0 then pure false else match deadline with
      | some limit => pure ((← IO.monoNanosNow) ≥ limit)
      | none => pure false
    let ended := if late then 14 else ended
    let line := decode (dropNul bytes)
    let ifs := if o.exact || (o.names.isEmpty && o.array.isNone) then "" else prefixIfs.getD ((getShellVar s "IFS").getD " \t\n")
    let status := fun (st : ReplState) =>
      if ended != 0 then (st, { ok := false, exitCode := Int.ofNat (128 + ended), stdout := "", stderr := "" })
      else if complete then (st, okRes) else (st, { ok := false, exitCode := 1, stdout := "", stderr := "" })
    match o.array with
    | some name =>
      if !Leash.ShellParse.isValidVarName name then return (s, errRes s!"read: not a valid identifier: {name}" 1)
      pure (status (setArrayList s name (splitReadFields ifs o.raw 0 line)))
    | none =>
      let targets := if o.names.isEmpty then ["REPLY"] else o.names
      let vals := splitReadFields ifs o.raw targets.length line
      let mut st := s
      for (vn, val) in targets.zip vals do
        if !Leash.ShellParse.isValidVarName vn then
          return (st, errRes s!"read: not a valid identifier: {vn}" 1)
        match assignTypedVarChecked st vn val with
        | .ok st' => st := st'
        | .error (st', e) => return arithFault st' (prefixError "read" e)
      pure (status st)

def mapfileUnit : Nat → List String → Nat × List String
  | 0, args => (0, args)
  | _, [] => (0, [])
  | fuel + 1, "-u" :: v :: rest => (v.toNat?.getD 0, (mapfileUnit fuel rest).2)
  | fuel + 1, a :: rest =>
    let (fd, others) := mapfileUnit fuel rest
    (fd, a :: others)

def readRecords (mask : Nat) (fd : UInt32) (delim : UInt8) : Nat → ByteArray → IO ByteArray
  | 0, acc => pure acc
  | n + 1, acc => do
    let (chunk, found) ← readDelim fd delim mask
    if found then readRecords mask fd delim n ((acc ++ chunk).push delim)
    else pure (acc ++ chunk)

def cutRecordsAtNul (delim : UInt8) (data : ByteArray) : ByteArray :=
  if !data.foldl (fun found x => found || x == 0) false then data
  else (data.foldl (fun (acc, skipping) x =>
    if x == delim then (acc.push x, false)
    else if skipping || x == 0 then (acc, true)
    else (acc.push x, false)) (ByteArray.empty, false)).1

def evalMapfileFd (s : ReplState) (args : List String) : IO (ReplState × EvalResult) := do
  let (unit, rest) := mapfileUnit (args.length + 1) args
  let fd := UInt32.ofNat unit
  if !(← isOpen fd) then return (s, errRes s!"mapfile: {unit}: invalid file descriptor: Bad file descriptor")
  let opts := parseMapfileArgs {} rest
  let delim := (encode (String.singleton opts.delim))[0]?.getD 0
  let data ← if opts.count > 0 then readRecords (readMask s) fd delim (opts.count + opts.skip) ByteArray.empty else readAll fd (readMask s)
  pure (evalMapfile s rest (decode (if delim == 0 then data else cutRecordsAtNul delim data)))


def runsOutside (s : ReplState) (name : String) : Bool :=
  (getFunc s name).isNone && ((findBuiltinKind name).isNone || ["env", "expr", "clear", "reset"].contains name)

def splitsShell (s : ReplState) (last : Bool) (argv : List String) : Bool :=
  let name := argv.headD ""
  if name == "kill" then true
  else argv.any namesProcess && (name == "let" || (!last && runsOutside s name))

def runLets (s : ReplState) : Int → List String → ReplState × EvalResult
  | v, [] =>
    let code := Leash.ShellArith.arithExitCode v
    (s, { ok := code == 0, exitCode := code, stdout := "", stderr := "" })
  | _, e :: rest =>
    match evalArithInt s e with
    | .error (st, msg) => arithFault st (prefixError "let" msg)
    | .ok (st, v) => runLets st v rest

def applyPatOp (expandPart : ReplState → SPart → IO (ReplState × Except String String))
    (expandPat : ReplState → SWord → (String → String) → IO (ReplState × Except String String))
    (expandText : ReplState → String → IO (ReplState × String)) (s : ReplState) (p : SPart) (quoted : Bool) (apart : Bool := false) :
    IO (ReplState × Except String (Bool × List String)) := do
  let .each target op patPs repPs := p | return (s, .ok (false, []))
  if op == ":" then return (s, .error "\x03bad substitution")
  let (name, idx, isElem) := match target with
    | .param n _ _ => (n, n, false)
    | .arrElem n [.lit i] _ _ => (n, i, true)
    | .arrElem n _ _ _ => (n, "", true)
    | _ => ("", "", false)
  let isList := idx == "@" || idx == "*"
  let oneWord := quoted && !apart && idx == "*"
  let unset := [SPart.lit "\x00"]
  let (s, found) ← if isList then pure (s, .ok "") else expandPart s <| match target with
    | .arrElem n i _ _ => .arrElem n i (if s.nounset then "" else "-") unset
    | _ => .param name (if s.nounset then "" else "-") unset
  let .ok value := found | return (s, found.map fun _ => (false, []))
  let items := if isList then (if isElem then arrayVals s name else s.posArgs) else if value == "\x00" then [] else [value]
  let idle := items.isEmpty || (items == [""] && !(isList && quoted) && (op.startsWith "%" || op.startsWith "#"))
  let plain := fun (t : String) => String.ofList (t.toList.flatMap fun c => if c == '&' || c == '\\' then ['\\', c] else [c])
  let (s, r) ← if idle then pure (s, .ok "") else expandPat s patPs fun t => (if op == "/" && (t.startsWith "#" || t.startsWith "%") then "\\" else "") ++ Leash.ShellGlob.escapeLit t
  let .ok pat := r | return (s, r.map fun _ => (false, []))
  let ends := if op == "/" && (pat.startsWith "#" || pat.startsWith "%") then 1 else 0
  let op := op ++ (pat.take ends).toString
  let pat := (pat.drop ends).toString
  let (s, r) ← if idle then pure (s, .ok "") else expandPat s repPs plain
  let .ok rep := r | return (s, r.map fun _ => (false, []))
  let var := refName s name
  let quote := fun (t : String) =>
    if t == "'" then "\\'" else if (quoteWord t).startsWith "$'" then quoteWord t else "'" ++ t.replace "'" "'\\''" ++ "'"
  let isArr := fun (_ : Unit) => isAssocName s var || (getArray s var).isSome
  let flagsOf := fun (_ : Unit) => if !Leash.ShellParse.isValidVarName var then "" else
    String.ofList (([('A', isAssocName s var), ('a', !isAssocName s var && isArr ()), ('i', isIntVar s var), ('r', isReadonly s var),
      ('x', (lookupAssoc var s.env).isSome)].filter (·.2)).map (·.1)) ++ caseFlag s var
  let rec fill : List Char → List Char → List Char
    | '\\' :: c :: rest, hit => if c == '&' || c == '\\' then c :: fill rest hit else '\\' :: fill (c :: rest) hit
    | c :: rest, hit => if c == '&' then hit ++ fill rest hit else c :: fill rest hit
    | [], _ => []
  let rec prompt : Nat → List Char → IO String
    | f + 1, '\\' :: c :: rest => do
      let time := fun (format : String) => do
        match ← formatTime s.env format "" with | .ok t | .error t => pure t
      let read := fun (path : String) => do try pure ((← IO.FS.readFile path).splitOn "\n") catch _ => pure []
      let host := do pure (((← read "/proc/sys/kernel/hostname")[0]?).getD "")
      let uid := do pure (((← read "/proc/self/status").find? (·.startsWith "Uid:")).map fun l => (l.splitOn "\t").getD 2 "")
      let last := fun (path : String) => (path.splitOn "/").getLastD ""
      let octal := ((c :: rest).take 3).takeWhile Leash.ShellParse.isOctalDigit
      let fixed := [('a', "\x07"), ('e', "\x1b"), ('n', "\n"), ('r', "\r"), ('\\', "\\"), ('"', "\""), ('[', ""), (']', ""),
        ('!', "1"), ('#', "1"), ('v', "5.3"), ('V', "5.3"), ('s', last s.x.place.arg0)]
      let clocks := [('d', "%a %b %d"), ('t', "%H:%M:%S"), ('T', "%I:%M:%S"), ('@', "%I:%M %p"), ('A', "%H:%M")]
      if let some text := fixed.lookup c then return text ++ (← prompt f rest)
      if let some format := clocks.lookup c then return (← time format) ++ (← prompt f rest)
      let (text, rest) ← match c with
        | 'D' =>
          if rest.head? == some '{' then
            let format := (rest.drop 1).takeWhile (· != '}')
            pure (← time (String.ofList format), rest.drop (format.length + 2))
          else pure ("\\D", rest)
        | 'h' => pure (((← host).splitOn ".").headD "", rest) | 'H' => pure (← host, rest)
        | 'j' => pure (toString (s.jobs.filter (·.id != 0)).length, rest)
        | 'l' =>
          let tty ← try pure (← IO.FS.realPath "/proc/self/fd/0").toString catch _ => pure ""
          pure (if tty.startsWith "/dev/pts/" || tty.startsWith "/dev/tty" then last tty else "tty", rest)
        | 'u' =>
          let uid ← uid
          pure ((((← read "/etc/passwd").map (·.splitOn ":")).find? (·[2]? == uid)).bind (·[0]?) |>.getD "", rest)
        | '$' => pure (if (← uid) == some "0" then "#" else "\\$", rest)
        | 'w' | 'W' =>
          let dir := tildeDir s s.cwd
          let shown := if c == 'w' || dir == "/" then dir else last dir
          pure (String.ofList (shown.toList.flatMap fun c => if "$`\\".contains c then ['\\', c] else [c]), rest)
        | _ =>
          if octal.isEmpty then pure (String.ofList ['\\', c], rest)
          else pure (Leash.ShellParse.decodeAnsiC (String.ofList ('\\' :: octal)), (c :: rest).drop octal.length)
      pure (text ++ (← prompt f rest))
    | f + 1, c :: rest => do pure (String.singleton c ++ (← prompt f rest))
    | _, _ => pure ""
  let finish := fun (ts : List String) =>
    if oneWord then (false, [String.intercalate (((getShellVar s "IFS").getD " ").take 1).toString ts]) else (isList, ts)
  if op == "@P" then
    let mut cur := s
    let mut shown := []
    for v in items do
      let (cur', text) ← expandText cur (← prompt v.length v.toList)
      cur := cur'
      shown := text :: shown
    return (cur, .ok (finish shown.reverse))
  let locale := (["LC_ALL", "LC_CTYPE", "LANG"].findSome? fun k => (getShellVar s k).filter (!·.isEmpty)).getD ""
  let wide := ["utf-8", "utf8"].any (containsSubstr (toLowerStr locale))
  let shift := fun (up : Bool) (c : Char) => if wide || c.toNat < 0x80 then shiftCase up c else c
  let cased := fun (op pat v : String) => Leash.ShellGlob.caseModStr op v pat shift
  let done : Except String (List String) := match if op.startsWith "@" then op else (op.take 1).toString with
    | "%" => .ok (items.map fun v => String.ofList (Leash.ShellGlob.trimSuffixChars (op == "%%") pat.toList v.toList s.x.extglob))
    | "#" => .ok (items.map fun v => String.ofList (Leash.ShellGlob.trimPrefixChars (op == "##") pat.toList v.toList s.x.extglob))
    | "/" => .ok (items.map fun v => String.ofList (Leash.ShellGlob.replaceModeChars
        (if op == "/#" then 1 else if op == "/%" then 2 else 0) (op == "//") pat.toList (fill rep.toList) v.toList s.x.extglob s.x.nocasematch))
    | "^" | "," => .ok (if pat.isEmpty && patPs.any (· matches .dq _ | .sq _) then items else items.map (cased op pat))
    | "@U" => .ok (items.map (cased "^^" ""))
    | "@L" => .ok (items.map (cased ",," ""))
    | "@u" => .ok (items.map (cased "^" ""))
    | "@Q" => .ok (items.map quote)
    | "@E" => .ok (items.map Leash.ShellParse.decodeAnsiC)
    | "@a" => .ok (if isList then items.map (fun _ => flagsOf ()) else [flagsOf ()])
    | "@A" =>
      let flags := flagsOf ()
      let ifs := (getShellVar s "IFS").getD " "
      let apart := ifs.startsWith " " || (ifs.isEmpty && !oneWord)
      let words := fun (lead : List String) (xs : List String) =>
        match xs with
        | [] => []
        | x :: more => if apart then lead ++ x :: more else String.intercalate " " (lead ++ [x]) :: more
      if name == "@" || name == "*" then .ok (words ["set", "--"] (items.map quote))
      else if isList && isArr () then
        let shown := fun (t : String) => if (quoteWord t).startsWith "$'" then quoteWord t else "\"" ++ escapeDeclVal t ++ "\""
        let pairs := ((arrayKeyList s var).zip items).map fun (k, v) => s!"[{if quoteWord k == k && k != "@" then k else shown k}]={shown v}"
        let text := if isAssocName s var then String.join (pairs.map (· ++ " ")) else String.intercalate " " pairs
        .ok (words ["declare", "-" ++ flags] [s!"{var}=({text})"])
      else
        let lead := if flags.isEmpty then "" else s!"declare -{flags} "
        .ok (match items with
          | v :: _ => if Leash.ShellParse.isValidVarName var then [lead ++ var ++ "=" ++ quote v] else [""]
          | [] => if flags.isEmpty then [] else [lead ++ var])
    | _ => if items.isEmpty then .ok [] else .error s!"\x01{name}: bad substitution"
  pure (s, done.map finish)

mutual
def expandPartsFlatFuel (fuel : Nat) (s : ReplState) (ps : List SPart)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) (quoted assigns : Bool := false) :
    IO (ReplState × Except String String) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 => match ps with
    | [.lit t] => pure (s, .ok t)
    | [p] => expandPartFlatFuel f s p psRefOpt quoted assigns
    | ps => expandPartsFlatM (fun st p => expandPartFlatFuel f st p psRefOpt quoted assigns) s "" ps

def expandCondPatFuel (fuel : Nat) (s : ReplState) (w : SWord) (esc : String → String)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) (firstOnly : Bool := false) :
    IO (ReplState × Except String String) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 => do
    let mut cur := s
    let mut acc := ""
    for p in w do
      match p with
      | .lit t => acc := acc ++ t
      | .sq t => acc := acc ++ esc t
      | other =>
        if let (true, .dq ps) := (firstOnly, other) then
          if assignTarget.listed ps && getShellVar cur "IFS" != some "" then
            let (cur', r) ← expandWordFieldsFuel f cur .quoted ps {} psRefOpt
            cur := cur'
            match r.map fun o => ((if o.edge matches .inside then o.cur :: o.done else o.done).reverse.map fun ts => String.join (ts.reverse.map (·.1))) with
            | .error e => return (cur, .error e)
            | .ok (t :: _ :: _) => acc := acc ++ esc t ++ "\x00"
            | .ok ts => acc := acc ++ esc (ts.headD "")
            continue
        let (asked, instead) := assignTarget.orElse other
        let (cur', r) ← expandPartFlatFuel f cur asked psRefOpt
        let (cur', r) ← match r, instead with
          | .ok "\x00", some arg =>
            if getShellVar cur' "IFS" != some "" then expandCondPatFuel f cur' arg esc psRefOpt firstOnly
            else if arg.any (· matches .param "*" _ _ | .substr "*" _ | .each (.param "*" _ _) _ _ _) then do
              let mut st := cur'
              let mut o : WordFields := {}
              for q in arg do
                let (st', r) ← if (assignTarget.orElse q).2.isNone || assignTarget.which q == "*" then pure (st, .ok q) else do
                  let (st', r) ← expandCondPatFuel f st [q] esc psRefOpt
                  pure (st', r.map .lit)
                let (st', r) ← match r with
                  | .error e => pure (st', .error e)
                  | .ok q => expandWordFieldsFuel f st' .plain [q] o psRefOpt
                st := st'
                match r with
                | .error e => return (st, .error e)
                | .ok o' => o := o'
              pure (st, .ok (" ".intercalate ((if o.edge matches .inside then o.cur :: o.done else o.done).reverse.map
                fun ts => String.join (ts.reverse.map fun x => if x.2 then esc x.1 else x.1))))
            else expandCondPatFuel f cur' (arg.map fun p => match p with
              | .arrElem name [.lit "*"] op arg => .arrElem name [.lit "@"] op arg
              | .each (.arrElem name [.lit "*"] o arg) op pat rep => .each (.arrElem name [.lit "@"] o arg) op pat rep
              | p => p) esc psRefOpt firstOnly
          | _, _ => pure (cur', r)
        cur := cur'
        match r with
        | .error e => return (cur, .error e)
        | .ok t => acc := acc ++ (if other matches .dq _ | .tilde _ then esc t else t)
    pure (cur, .ok acc)

def evalCondExprFuel (fuel : Nat) (s : ReplState) (e : CondExpr)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) :
    IO (ReplState × Except String Bool) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 => do
    match e with
    | .group inner => evalCondExprFuel f s inner psRefOpt
    | .not inner =>
      let (s1, r) ← evalCondExprFuel f s inner psRefOpt
      match r with
      | .error err => pure (s1, .error err)
      | .ok b => pure (s1, .ok (!b))
    | .and l r =>
      let (s1, lr) ← evalCondExprFuel f s l psRefOpt
      match lr with
      | .error err => pure (s1, .error err)
      | .ok false => pure (s1, .ok false)
      | .ok true => evalCondExprFuel f s1 r psRefOpt
    | .or l r =>
      let (s1, lr) ← evalCondExprFuel f s l psRefOpt
      match lr with
      | .error err => pure (s1, .error err)
      | .ok true => pure (s1, .ok true)
      | .ok false => evalCondExprFuel f s1 r psRefOpt
    | .word w =>
      let (s1, wr) ← expandWordToStrFuel f s w psRefOpt
      match wr with
      | .error err => pure (s1, .error (tagExpansion err))
      | .ok v => pure (s1, .ok (!v.isEmpty))
    | .unary op w =>
      let (s1, wr) ← expandWordToStrFuel f s w psRefOpt
      match wr with
      | .error err => pure (s1, .error (tagExpansion err))
      | .ok arg =>
        if op == "-v" then
          return match varIsSet s1 arg with
            | .ok (s2, b) => (s2, .ok b)
            | .error (s2, err) => (s2, .error err)
        match ← evalTestUnary s1 op arg with
        | some b => pure (s1, .ok b)
        | none => pure (s1, .error s!"conditional unary operator expected: {op}")
    | .binary op l r =>
      let strOp := match op with
        | "==" | "=" | "!=" | "=~" | "<" | ">" => true
        | _ => false
      if !(strOp || (intTestOp op 0 0).isSome) then
        pure (s, .error s!"conditional binary operator expected: {op}")
      else
      let (s1, lr) ← expandWordToStrFuel f s l psRefOpt
      match lr with
      | .error err => pure (s1, .error (tagExpansion err))
      | .ok lv =>
      let (s2, rr) ← match op with
        | "==" | "=" | "!=" => expandCondPatFuel f s1 r Leash.ShellGlob.escapeLit psRefOpt
        | "=~" => expandCondPatFuel f s1 r escapeRegexLit psRefOpt
        | _ => expandWordToStrFuel f s1 r psRefOpt
      match rr with
      | .error err => pure (s2, .error (tagExpansion err))
      | .ok rv =>
      match op with
      | "=~" =>
        match Leash.ShellRegex.parseRegex rv with
        | none => pure (s2, .error s!"invalid regex: {rv}")
        | some _ =>
          match Leash.ShellRegex.regexMatch rv lv s2.x.nocasematch with
          | some groups => pure (setArrayList s2 "BASH_REMATCH" groups, .ok true)
          | none => pure (setArrayList s2 "BASH_REMATCH" [], .ok false)
      | "<" => pure (s2, .ok (lv < rv))
      | ">" => pure (s2, .ok (lv > rv))
      | "==" | "=" | "!=" => pure (s2, .ok ((op == "!=") != (if s2.x.nocasematch then Leash.ShellGlob.globMatch (rv.map (shiftCase false)) (lv.map (shiftCase false)) true
          else Leash.ShellGlob.globMatch rv lv true)))
      | _ =>
        match evalArithInt s2 lv with
        | .error (s3, err) => pure (s3, .error (if tagged err then err else "\x04" ++ err))
        | .ok (s3, li) =>
          match evalArithInt s3 rv with
          | .error (s4, err) => pure (s4, .error (if tagged err then err else "\x04" ++ err))
          | .ok (s4, ri) => pure (s4, .ok ((intTestOp op li ri).getD false))

def expandPartFlatFuel (fuel : Nat) (s : ReplState) (p : SPart)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) (quoted assigns : Bool := false) :
    IO (ReplState × Except String String) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 =>
    if let some t := assignTarget.plain s p then pure (s, .ok t) else do
    let apart := fun (st : ReplState) =>
      match ((getShellVar st "IFS").getD " ").toList with | c :: _ => String.singleton c | [] => " "
    let choose := fun (s : ReplState) (name : String) (key : Option String) (op : String) (arg : List SPart) (valOpt : Option String) (missing : Bool) (idx : List SPart) =>
      let v := valOpt.getD ""
      let useVal := !missing
      let arg := if assigns && !arg.isEmpty && !quoted && !op.endsWith "=" && s.posArgs != [""] && getShellVar s "IFS" == some "" then arg.map assignTarget.spaced else arg
      let expArg := expandPartsFlatFuel f s arg psRefOpt quoted (assigns || op.endsWith "=")
      match op with
      | ":-" | "-" => if useVal then pure (s, .ok v) else expArg
      | ":=" | "=" =>
        if useVal then pure (s, .ok v)
        else if key.isNone && !Leash.ShellParse.isValidVarName name then assignTarget.instead name key op (s, .ok "")
        else do
          let (s, r) ← expArg
          if r matches .error _ || idx.isEmpty then assignTarget.instead name key op (s, r) else
          match ← expandPartsFlatFuel f s idx psRefOpt true with
          | (s, .ok k) => assignTarget.instead name (some k) op (s, r)
          | (s, .error e) => pure (s, .error e)
      | ":?" | "?" =>
        if useVal then pure (s, .ok v)
        else if arg.isEmpty then assignTarget.instead name key op (s, .ok (if op == "?" then "parameter not set" else "parameter null or not set"))
        else if assigns && getShellVar s "IFS" == some "" then do assignTarget.instead name key op (← expandPartsFlatFuel f s arg psRefOpt)
        else do
          let (s, r) ← expandWordFieldsFuel f s .plain arg {} psRefOpt
          assignTarget.instead name key op (s, r.map fun o =>
            " ".intercalate ((if o.edge matches .inside then o.cur :: o.done else o.done).reverse.map fun ts => String.join (ts.reverse.map (·.1))))
      | ":+" | "+" => if useVal then expArg else pure (s, .ok "")
      | _ => pure (s, .ok v)
    match p with
    | .lit t => pure (s, .ok t)
    | .sq t => pure (s, .ok t)
    | .tilde u => pure (s, .ok (← expandHome s u))
    | .dq ps => expandPartsFlatFuel f s ps psRefOpt true
    | .cmdSub src =>
      let (out, s') ← runCmdSubFuel f s src
      pure (s', if s'.x.abort.isSome then .error "" else .ok out)
    | .procSubIn src | .procSubOut src =>
      let s ← ownProcess (← settleSubs s)
      try
        let siblings ← match psRefOpt with
          | some ref => ref.get
          | none => pure []
        let (s', fd) ← startProcSub (fun st c => evalSCmdFuel f st c none) (fun st c => evalSCmdFuel f st c none true)
          s src (p matches .procSubIn _) siblings
        if let some ref := psRefOpt then ref.modify (fd :: ·)
        pure (s', .ok s!"/dev/fd/{fd}")
      catch e =>
        pure (s, .error s!"process substitution: {e}")
    | .arith ps =>
      let ps := if ps.all (fun p => p matches .lit _ | .param _ "" _) then ps else assignTarget.counted 32 ps
      let (cur, res) ← expandPartsFlatFuel f s ps psRefOpt true
      match res with
      | .error e => pure (cur, .error e)
      | .ok raw =>
        let cur ← if cur.x.shared && namesProcess raw then ownProcess cur else pure cur
        let (cur, raw) := getSpecialParam.rolled cur raw
        match evalArithInt cur raw with
        | .error (cur', e) => pure (cur', .error e)
        | .ok (cur', v) => pure (cur', .ok (toString v))
    | .param name op arg =>
      let s := if s.x.place.on && (name == "RANDOM" || name == "SRANDOM") then getSpecialParam.roll s else s
      let s ← if s.x.shared && name == "BASHPID" then ownProcess s else pure s
      let valOpt := if s.posArgs.isEmpty && (name == "@" || name == "*") then none else lookupParamVal s name
      if op.isEmpty && (valOpt.isSome || !s.nounset) then pure (s, .ok (valOpt.getD "")) else
      let missing := if name == "*" && !assigns && s.posArgs == [""] then !paramUseVal op valOpt else if (op == ":=" || (assigns && !(name == "*" && getShellVar s "IFS" == some ""))) && (name == "@" || name == "*") && !quoted then valOpt.isNone else !paramUseVal op valOpt
      if s.nounset && valOpt.isNone && !isNounsetExempt name && !opAllowsUnset op then
        pure (s, .error s!"\x01{name}: unbound variable")
      else
      if op == "#len" then pure (s, .ok (toString (valOpt.getD "").length)) else choose s name none op arg valOpt missing []
    | .arrElem name idxPs op arg =>
      let all := idxPs matches [.lit "@"] | [.lit "*"]
      let idxPs := if all then idxPs else assignTarget.subscript s name idxPs
      let (s1, ir) ← expandPartsFlatFuel f s idxPs psRefOpt true
      match ir with
      | .error e => pure (s1, .error e)
      | .ok idxStr =>
        let joinSep := if idxStr == "*" then (match ((getShellVar s1 "IFS").getD " \t\n").toList with | c :: _ => String.singleton c | [] => "") else " "
        if all then
          let elems := arrayVals s1 name
          match op with
          | ":sub" =>
            if elems.isEmpty then return (s1, .ok "")
            let (s2, vs) ← sliceArray (expandPartsFlatFuel f · · psRefOpt true) s1 arg name
            pure (s2, vs.map (String.intercalate (if quoted && idxStr == "@" then apart s2 else joinSep)))
          | _ =>
            let valOpt := if elems.isEmpty then none else some (String.intercalate joinSep elems)
            let missing := if (op == ":=" || op == ":?" || assigns) && !quoted && (isAssocName s1 name || (getArray s1 name).isSome) then valOpt.isNone else !paramUseVal op valOpt
            choose s1 name (some idxStr) op arg valOpt missing []
        else
          let er : Except Failed (ReplState × Option String) :=
            match getAssocArr s1 name with
            | some m => .ok (s1, assocGet idxStr m)
            | none =>
              let (s1, idxStr) := getSpecialParam.rolled s1 idxStr
              match evalArithInt s1 idxStr with
              | .error (s2, e) => .error (s2, tagSubscript e)
              | .ok (s2, idx) => .ok (s2, getArrayElem s2 name idx)
          match er with
          | .error (s2, e) => pure (s2, .error e)
          | .ok (s2, valOpt) =>
            if s2.nounset && valOpt.isNone && !opAllowsUnset op then return (s2, .error s!"\x01{name}[{idxStr}]: unbound variable")
            if op != ":sub" then return ← choose s2 name (some idxStr) op arg valOpt (!paramUseVal op valOpt) idxPs
            let some v := valOpt | return (s2, .ok "")
            let (s3, r) ← substrVal (expandPartsFlatFuel f · · psRefOpt true) s2 arg v
            pure (s3, r.map (·.getD ""))
    | .arrLen name idxPs =>
      let whole := match idxPs with
        | [.lit "@"] | [.lit "*"] => true
        | _ => false
      let isArr := isAssocName s name || (getArray s name).isSome
      if s.nounset && !isArr then
        if whole then return (s, .error s!"\x03{name}: unbound variable")
        else return (s, .error s!"\x01{name}[]: unbound variable")
      if !isArr && (lookupParamVal s name).isNone then return (s, .ok "0")
      let (s1, ir) ← expandPartsFlatFuel f s (assignTarget.subscript s name idxPs) psRefOpt true
      match ir with
      | .error e => pure (s1, .error e)
      | .ok idxStr =>
        if whole then
          pure (s1, .ok (toString (getArrayLen s1 name)))
        else if let some m := getAssocArr s1 name then
          pure (s1, .ok (toString ((assocGet idxStr m).getD "").length))
        else
          match evalArithInt s1 idxStr with
          | .error (s2, e) => pure (s2, .error (tagSubscript e))
          | .ok (s2, idx) =>
            if idx < 0 && (sparseResolveIdx ((getArray s2 name).getD []) idx).isNone then
              pure (s2, .error s!"\x03[{idx}]: bad array subscript")
            else pure (s2, .ok (toString ((getArrayElem s2 name idx).getD "").length))
    | .arrKeys name idx =>
      let ifs := if idx == "*" then (getShellVar s "IFS").getD " " else if quoted then apart s else " "
      pure (s, .ok (String.intercalate (ifs.take 1).toString (arrayKeyList s name)))
    | .each target op _ _ =>
      let (cur, r) ← expandWordFieldsFuel f s .quoted [p] {} psRefOpt
      let mark := fun (ts : List String) => if !quoted && target matches .arrElem _ [.lit "@"] _ _ then (assignTarget.cut cur op target ts).getD ts else ts
      let sep := if quoted || !["/", "^", ","].any (fun c => op.startsWith c) then apart cur else " "
      pure (cur, r.map fun o =>
        let fields := if o.edge matches .inside then o.cur :: o.done else o.done
        String.intercalate sep (mark (fields.reverse.map fun ts => String.join (ts.reverse.map (·.1)))))
    | .substr name specPs =>
      let some v := lookupParamVal s name |
        pure (s, if s.nounset && !isNounsetExempt name then .error s!"\x01{name}: unbound variable" else .ok "")
      if name == "@" || name == "*" then
        let (s1, vs) ← sliceParams (expandPartsFlatFuel f · · psRefOpt true) s specPs
        let sep := if name == "@" then (if quoted then apart s1 else " ") else (((getShellVar s1 "IFS").getD " ").take 1).toString
        pure (s1, vs.map (String.intercalate sep))
      else
        let (s1, r) ← substrVal (expandPartsFlatFuel f · · psRefOpt true) s specPs v
        pure (s1, r.map (·.getD ""))
    | .keyed _ v _ => expandPartsFlatFuel f s v psRefOpt
    | .through p =>
      let (s, r) ← assignTarget.follow (fun ask => expandPartFlatFuel f s ask psRefOpt) s p
      match r with
      | .error e => pure (s, .error e)
      | .ok q => expandPartFlatFuel f s q psRefOpt quoted assigns

def expandWordToStrFuel (fuel : Nat) (s : ReplState) (w : SWord)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) (assigns : Bool := false) :
    IO (ReplState × Except String String) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 =>
    if !assigns && w.any (fun p => (assignTarget.orElse p).2.isSome) && getShellVar s "IFS" == some "" then expandCondPatFuel f s w id psRefOpt
    else expandPartsFlatFuel f s w psRefOpt false assigns

def expandWordFieldsFuel (fuel : Nat) (s : ReplState) (mode : WordMode) (w : SWord) (start : WordFields)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) :
    IO (ReplState × Except String WordFields) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 => do
    let apart := mode matches .apart | .apartDefault
    let quoted := apart || mode matches .quoted
    let whole := mode matches .pieces
    let ifsOf := fun (st : ReplState) => (getShellVar st "IFS").getD " \t\n"
    let keep := assignTarget.keep (whole || apart)
    let split := assignTarget.splitIn
    let next := assignTarget.next
    let put := assignTarget.put quoted whole apart
    let putPieces := fun (st : ReplState) (o : WordFields) (ps : List (String × Bool)) =>
      ps.foldl (fun o x => if x.2 then keep o x.1 else if x.1.isEmpty then o else split (ifsOf st) o x.1) o
    let first := fun (st : ReplState) => String.ofList ((ifsOf st).toList.take 1)
    let joined := assignTarget.joined
    let which := assignTarget.which
    let putAll := fun (st : ReplState) (o : WordFields) (p : SPart) (ts : List String) =>
      let star := which p == "*"
      let o := { o with lists := o.lists || !star, told := o.told || !star, named := o.named || !star || (mode matches .plain && match p with | .arrElem _ _ op _ => op != ":sub" | _ => false) }
      let filled := ts.dropWhile (·.isEmpty)
      let ts := if mode matches .instead && (p matches .param "*" _ _ | .each (.param "*" _ _) _ _ _ | .substr "*" _) && (ifsOf st).isEmpty && !filled.isEmpty && o.cur == start.cur && o.done == start.done then filled else ts
      if apart && !ts.isEmpty then
        let pieces := if star then (joined (first st) ts true).filter (!·.1.isEmpty) else joined (if (ifsOf st).isEmpty then " " else first st) ts true
        { o with cur := pieces.reverse ++ o.cur, edge := if pieces.isEmpty then o.edge else .inside }
      else
      match ts, mode, (ifsOf st).toList with
      | _, .pieces, _ =>
        let (sep, q) := match p with
          | .param _ _ _ => (first st, !star)
          | .arrElem _ _ op _ => if star || op == ":sub" then (first st, false) else (" ", true)
          | _ => (first st, false)
        { o with cur := (joined sep ts (q && first st != " ")).reverse ++ o.cur }
      | [], _, _ => { o with noItems := true }
      | t :: more, .quoted, _ => more.foldl (fun o x => keep (next o) x) (keep o t)
      | t :: more, _, [] => more.foldl (fun o x => put st (next o) x) (put st o t)
      | _, _, c :: _ =>
        let t := String.intercalate (String.singleton c) ts
        put st o t
    let merge := fun (st : ReplState) (out o : WordFields) =>
      let pieces := assignTarget.flat (ifsOf st) o
      let o' := { out with lists := out.lists || o.told, told := out.told || o.told, named := out.named || o.named }
      if pieces == [("", true)] then (if out.hadNull then out else keep o' "")
      else
        let o' := if whole then { o' with cur := pieces.reverse ++ out.cur } else putPieces st o' pieces
        { o' with hadNull := out.hadNull || (o.hadNull && !o.lists), quotedLists := out.quotedLists || (o.quotedLists && pieces.any (!·.2)) }
    let beside := fun (st : ReplState) (out o : WordFields) =>
      let ts := (if o.edge matches .inside then o.cur :: o.done else o.done).reverse.map fun ts => String.join (ts.reverse.map (·.1))
      let ts := if ts.isEmpty && !o.noItems then [""] else ts
      { out with cur := (joined (first st) ts true).reverse ++ out.cur, lists := out.lists || o.lists, hadNull := out.hadNull || ts == [""]
                 quotedLists := out.quotedLists || o.lists, told := out.told || (o.lists && !ts.isEmpty), named := out.named || (o.named && !ts.isEmpty) }
    let filled := fun (special : Bool) (st : ReplState) (out base o : WordFields) =>
      if special then merge st out o
      else if apart then
        let pieces := if o.told then ((assignTarget.resplit (ifsOf st) o).intersperse [(if (ifsOf st).isEmpty then " " else first st, false)]).reverse.flatten else o.cur
        { out with cur := pieces ++ out.cur, edge := if pieces.isEmpty then out.edge else .inside, noItems := out.noItems && !o.noItems, lists := out.lists || o.lists, told := out.told || o.told }
      else if !quoted && o.hadNull && out.hadNull && o.cur == base.cur && o.done == base.done then out
      else { o with noItems := out.noItems && !o.noItems, hadNull := out.hadNull || (o.hadNull && !o.lists), lists := out.lists || o.lists }
    let each := fun (idx : String) => idx == "@" || (idx == "*" && !quoted)
    let eachOf := fun (idx : String) => each idx || (apart && idx == "*")
    let mut cur := s
    let mut out := start
    for p0 in w do
      let (next, aim) ← match p0 with
        | .through q => assignTarget.follow (fun ask => expandPartFlatFuel f cur ask psRefOpt) cur q
        | p => pure (cur, .ok p)
      cur := next
      let .ok p := aim | return (cur, aim.map fun _ => out)
      let lone := match p with
        | .param name _ _ => (name == "@" || name == "*") && cur.posArgs == [""]
        | .arrElem name [.lit idx] _ _ => (idx == "@" || idx == "*") && arrayVals cur name == [""]
        | _ => false
      let bare := fun (which op : String) =>
        if !quoted && op.startsWith ":" && op != ":sub" && ((which == "@" && whole && !(lone && first cur == " ")) || ((which == "@" || which == "*") && !lone)) then (op.drop 1).toString else op
      let p : SPart := match p with
        | .param name op arg => if op.isEmpty then p else .param name (bare name op) arg
        | .arrElem name [.lit idx] op arg => if op.isEmpty then p else .arrElem name [.lit idx] (bare idx op) arg
        | p => p
      if out.lists && !(p matches .lit _ | .sq _ | .tilde _ | .dq _) then out := { out with told := true }
      match p with
      | .lit t =>
        out := if apart then { out with cur := (assignTarget.loose (mode matches .apartDefault) t.toList).reverse ++ out.cur, edge := .inside }
          else if !(mode matches .plain) then put cur out t
          else if t.isEmpty then out else { out with cur := (t, false) :: out.cur, edge := .inside }
      | .sq t => out := if quoted then put cur out t else { keep out t with hadNull := out.hadNull || t.isEmpty }
      | .tilde u =>
        let home ← expandHome cur u
        out := assignTarget.homed mode (put cur) keep u home out
      | .each target op _ _ =>
        let (cur', r) ← applyPatOp (expandPartFlatFuel f · · psRefOpt) (expandCondPatFuel f · · · psRefOpt) (expandHeredocBodyFuel f) cur p (quoted || (whole && which p == "@" && first cur != " ")) apart
        cur := cur'
        match r with
        | .error e => return (cur, .error e)
        | .ok (isList, ts) =>
          let strips := op.startsWith "%" || op.startsWith "#" || ["@E", "@P", "@a"].contains op
          let null := quoted && !isList && ts == [""] && which p != "*" &&
            (!strips || match target with | .param name _ _ => lookupParamVal cur name != some "" | _ => false)
          out := if isList then (match if quoted then none else assignTarget.cut cur op target ts with
              | some ts => put cur out (" ".intercalate ts)
              | none => putAll cur out p ts)
            else if null then keep out "" else put cur out (ts.headD "")
      | .keyed _ _ _ => pure ()
      | .dq ps =>
        if apart then
          let (cur', r) ← expandWordFieldsFuel f cur mode ps out psRefOpt
          cur := cur'
          match r with
          | .error e => return (cur, .error e)
          | .ok o => out := o
          continue
        let base := if whole then {} else { out with noItems := quoted && out.noItems }
        let (cur', r) ← if assignTarget.listed ps && assignTarget.parted (ifsOf cur) ps then do
            let (cur', r) ← expandWordFieldsFuel f cur .apart ps {} psRefOpt
            pure (cur', r.map (assignTarget.spread (ifsOf cur') base))
          else expandWordFieldsFuel f cur .quoted ps base psRefOpt
        cur := cur'
        match r with
        | .error e => return (cur, .error e)
        | .ok o =>
          let noChars := o.cur == base.cur && o.done == base.done
          let newInside := o.edge matches .inside && !(base.edge matches .inside)
          let nullOnly := noChars && !(o.noItems && !base.noItems && !newInside)
          let o' := if quoted || o.edge matches .inside || o.noItems then o else keep o ""
          out := if whole then beside cur out o else { o' with hadNull := base.hadNull || nullOnly, named := if mode matches .instead && noChars && o.noItems then base.named else o.named }
      | _ =>
        let slice := match p with
          | .substr name spec => if eachOf name then some (false, fun st => sliceParams (expandPartsFlatFuel f · · psRefOpt true) st spec) else none
          | .arrElem name [.lit idx] ":sub" spec =>
            if eachOf idx then some ((arrayVals cur name).isEmpty, fun st => sliceArray (expandPartsFlatFuel f · · psRefOpt true) st spec name) else none
          | _ => none
        if let some (isEmpty, take) := slice then
          if isEmpty then
            out := putAll cur out p []
            continue
          let (cur', r) ← take cur
          cur := cur'
          match r with
          | .error e => return (cur, .error e)
          | .ok ts => out := putAll cur out p ts
          continue
        let (asked, instead) := assignTarget.orElse p
        let (cur', r) ← expandPartFlatFuel f cur asked psRefOpt (quoted || lone)
        let fills := match p with
          | .param name op arg => (quoted || whole) && (op == "=" || op == ":=") && !paramUseVal op (lookupParamVal cur name) && arg.any (fun p => which p == "@" || match p with | .dq ps => whole && ps.any (which · == "@") | _ => false)
          | _ => false
        if fills then out := { out with lists := true, told := true }
        cur := cur'
        match r, instead with
        | .error e, _ => return (cur, .error e)
        | .ok "\x00", some arg =>
          let base := { out with noItems := false, hadNull := false }
          let special := whole || (!quoted && !(first cur).isEmpty && (first cur != " " || arg.any (fun p => match p with | .dq ps => assignTarget.listed ps | _ => false)))
          let (inner, base) := if special then (.pieces, {}) else if apart then (.apartDefault, {}) else (if quoted then .quoted else .instead, { base with lists := false })
          let (cur', r) ← expandWordFieldsFuel f cur inner arg base psRefOpt
          cur := cur'
          match r with
          | .error e => return (cur, .error e)
          | .ok o =>
            out := filled special cur out base o
        | .ok t, _ =>
          out := match p with
            | .procSubIn _ | .procSubOut _ => keep out t
            | .param name op _ =>
              if each name && op != "#len" then putAll cur out p cur.posArgs
              else if quoted && t.isEmpty && op == ":sub" && (lookupParamVal cur name).isSome then keep out t
              else put cur out t
            | .substr name _ => if quoted && name != "*" && t.isEmpty && (lookupParamVal cur name).isSome then keep out t else put cur out t
            | .arrElem name [.lit idx] op _ =>
              if each idx then putAll cur out p (arrayVals cur name)
              else if quoted && idx == "*" && op != ":sub" && t.isEmpty && !(arrayVals cur name).isEmpty then keep out ""
              else put cur out t
            | .arrKeys name idx => if eachOf idx then putAll cur out p (arrayKeyList cur name) else put cur out t
            | _ => put cur out t
    if mode matches .plain && out.blankField && out.named then out := { out with done := out.done.dropLast }
    pure (cur, .ok out)

def expandWordsFuel (fuel : Nat) (s : ReplState) (ws : List SWord)
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) :
    IO (ReplState × Except String (List GlobField)) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 =>
    let declared : SWord → Option (String × SWord)
      | [_] => none
      | w => match Leash.ShellParse.splitAssignWord w, ws with
        | some d, [.lit c] :: _ => if ["export", "local", "declare", "typeset", "readonly", "alias"].contains c then some d else none
        | none, [.lit c] :: _ =>
          if !["local", "declare", "typeset"].contains c then none else
          match w with
          | .lit t :: _ =>
            let base := (t.takeWhile (· != '[')).toString
            if base != t && Leash.ShellParse.isValidVarName base &&
              w.any (fun p => match p with | .lit t => containsSubstr t "]=" || containsSubstr t "]+=" | _ => false) then some ("", w) else none
          | _ => none
        | _, _ => none
    let endsBare := fun (w : SWord) =>
      let steady := fun (p : SPart) => p matches .lit _ | .sq _ | .tilde _ | .dq _
      !(w matches [_]) && w.any (fun p => match p with | .lit t => t.contains '$' | _ => false) && !w.all steady && (w.reverse.takeWhile steady).any (fun p => match p with | .lit t => t.contains '$' | _ => false) &&
        !assignTarget.within (fun _ p => assignTarget.which p == "@" || assignTarget.which p == "*") 32 false w
    let special := fun (cs : List Char) => if Leash.ShellGlob.hasGlobMeta cs || Leash.ShellGlob.hasExtOp cs then cs else []
    expandWordsM (fun st w => do
      if let [.lit t] := w then return (st, .ok (if t.isEmpty then [] else [(t, special t.toList)]))
      if let some out := assignTarget.direct st special w then return (st, .ok out)
      let (cur, r) ← match w, declared w with
        | _, some (name, value) => do
          let (cur, r) ← expandPartsFlatFuel f st value psRefOpt false true
          pure (cur, r.map fun v => { cur := [(if name.isEmpty then v else name ++ "=" ++ v, true)], edge := .inside })
        | _, none =>
          if endsBare w then do
            let (cur, r) ← expandWordFieldsFuel f st .pieces w {} psRefOpt
            pure (cur, r.map fun o => { o with edge := .inside })
          else expandWordFieldsFuel f st .plain w {} psRefOpt
      match r with
      | .error e => pure (cur, .error e)
      | .ok o =>
        pure (cur, .ok ((if o.edge matches .inside then o.cur :: o.done else o.done).foldl (fun out field =>
          let parts := field.reverse
          let plain := match parts with
            | [(t, _)] => t
            | _ => parts.foldl (fun acc (t, _) => acc ++ t) ""
          let pat := match parts with
            | [(t, q)] => if q then [] else t.toList
            | _ => if parts.all (·.2) then [] else (parts.foldl (fun acc (t, q) => acc ++ (if q then Leash.ShellGlob.escapeLit t else t)) "").toList
          (plain, special pat) :: out) []))) s [] (Leash.ShellBrace.expandBraceWords ws)

def expandHeredocBodyFuel (fuel : Nat) (s : ReplState) (body : String) :
    IO (ReplState × String) :=
  match fuel with
  | 0 => do pure (← limitHit s, body)
  | f + 1 =>
    let cs := body.toList.toArray
    expandHeredocLoop (fun st p => expandPartFlatFuel f st p none) (runCmdSubFuel f) cs (cs.size + 1) 0 s []

def runCmdSubFuel (fuel : Nat) (s : ReplState) (src : String) : IO (String × ReplState) :=
  match fuel with
  | 0 => do pure ("", ← limitHit s)
  | f + 1 => do
    if s.x.abort.isSome then return ("", s)
    match parseScript src (if s.x.place.on then some s.x.place.line else none) with
    | .error e =>
      reportSyntax "command substitution" e
      pure ("", setLastExit s 2)
    | .ok parsed =>
      let cmd := match parsed with
        | .at _ _ c@(.simple [] [] [_]) => c
        | c => c
      let s ← settleJobs s
      let sub : ReplState := { detachJobs (freshLocals (subTraps s)) false with
        interactiveTty := false, x.session := s.x.session.inner, x.holdTraps := true, x.shared := true
        errexit := s.errexit && s.x.inheritErrexit
        x.direct := if cmd matches .simple _ _ _ | .at _ _ (.simple _ _ _) then 1 else 0 }
      let body : SCmd := match cmd with
        | .simple [] [] [r] =>
          match r.op with
          | .inp => if r.fd == 0 && r.into.isNone then .redir (.simple [] [[.lit "cat"]] []) [r] else cmd
          | _ => cmd
        | _ => cmd
      let ((subAfter, res), raw) ← captureOut (intMask s) <| withinShell sub do
        let done ← landed <$> evalSCmdFuel f sub body none
        if skipsExitTrap { s with x.jobPid := 0 } done then pure done
        else runExitTrap (fun st c => evalSCmdFuel f st c none true) done
      if !subAfter.traps.isEmpty then
        let _ ← syncSignals subAfter s
      let clean := dropNul raw
      if clean.size != raw.size then
        writeErr "leash: warning: command substitution: ignored null byte in input\n".toUTF8
      pure (finishCmdSub (keepAbort s subAfter) { res with stdout := decode clean })

def applyRedirsFuel (fuel : Nat) (s : ReplState) (redirs : List SRedir)
    (saved : IO.Ref (List (UInt32 × Option UInt32)))
    (psRefOpt : Option (IO.Ref (List UInt32)) := none) (stay : Bool := true) :
    IO (ReplState × Except String Unit) :=
  match fuel with
  | 0 => do pure (← limitHit s, .error "")
  | f + 1 => do
    if redirs.isEmpty then return (s, .ok ())
    let s ← if s.x.shared && redirs.any (fun r => r.fd > 9 || r.into.isSome || r.op matches .dup _ true) then ownProcess s else pure s
    let land := fun (st : ReplState) (p : SPart) (text : String) => do
      let (st, name, key) ← match p with
        | .arrElem name idx _ _ => do
          if !isAssocName st name && idx matches [.lit "@"] | [.lit "*"] then return (st, .error s!"{name}: bad array subscript")
          let (st, found) ← expandPartsFlatFuel f st (assignTarget.subscript st name idx) none true
          match found with
          | .error e => return (st, .error e)
          | .ok key => pure (st, name, some key)
        | .param name _ _ => pure (st, name, none)
        | _ => pure (st, "", none)
      match assignTarget st name key text with
      | .error (st, e) => pure (st, .error e)
      | .ok st => pure (st, .ok ())
    applyRedirsLoop (fun st w => expandWordToStrFuel f st w psRefOpt true) (fun st w => expandGlobPattern (expandWordsFuel f st [w] psRefOpt)) (expandHeredocBodyFuel f) land stay saved s redirs

def callFunctionFuel (fuel : Nat) (s : ReplState) (name bodySrc : String) (args : List String)
    (stdinOpt : Option String) : IO (ReplState × EvalResult) :=
  match fuel with
  | 0 => do pure (abortEval 1 (← limitHit s))
  | f + 1 => do
    let home := if s.x.place.on then some ((s.x.place.bodies.lookup name).getD (1, "")) else none
    match ShellParse.parseBody bodySrc (home.map (·.1)) with
    | .error e => pure (setLastExit s 2, errRes s!"parse error in function: {e.msg}" 2)
    | .ok (body, _) =>
      let savedPos := s.posArgs
      let hidden := fun (k : String) => ((k == "RETURN" || k == "DEBUG") && !s.x.functrace) || (k == "ERR" && !s.x.errtrace)
      let saved := s.traps.filter (hidden ·.1)
      let entered : ReplState := { s with traps := s.traps.filter (!hidden ·.1), posArgs := args, locals := [] :: s.locals,
                                          localArrays := [] :: s.localArrays, x.localAssocs := [] :: s.x.localAssocs, x.callNames := name :: s.x.callNames, x.loops := 0 }
      let entered := match home with
        | some (_, file) => { entered with x.place := { s.x.place with file := file, calls := (s.x.place.line, file) :: s.x.place.calls } }
        | none => entered
      let entered ← if s.x.functrace && home.isSome && !s.x.place.trapping then
          pure (← runTrapCmd (fun st c => evalSCmdFuel f st c none true) "DEBUG" entered okRes).1
        else pure entered
      let (after1, res1) ← evalSCmdFuel f entered body stdinOpt
      let ends := after1.errexit && !after1.x.calm && res1.exitCode != 0 && !res1.shouldExit && res1.flow == .none &&
        !scmdHandlesOwnErrexit body && !(body matches .seq _ | .group (.seq _))
      let res1 := if ends then { res1 with shouldExit := true, flow := .exit res1.exitCode } else res1
      let (after0, res) ← runTrapCmd (fun st c => evalSCmdFuel f st c none true) "RETURN" after1 res1
      let after := { after0 with traps := saved.foldl (fun ts (k, v) => setAssoc k v ts) after0.traps }
      let (frame, restLocals) :=
        match after.locals with
        | fr :: fs => (fr, fs)
        | [] => ([], [])
      let (arrFrame, restLocalArrays) :=
        match after.localArrays with
        | afr :: afs => (afr, afs)
        | [] => ([], [])
      let (asFrame, restLocalAssocs) :=
        match after.x.localAssocs with
        | afr :: afs => (afr, afs)
        | [] => ([], [])
      let backAt := fun (st : ReplState) => if st.x.place.on then
          { st with x.place := { st.x.place with
              line := s.x.place.line, file := s.x.place.file, calls := s.x.place.calls
              started := if frame.any (·.1 == "SECONDS") then s.x.place.started else st.x.place.started } } else st
      let unnamed := { restoreAttrs s after (frame.map (·.1)) with x.callNames := s.x.callNames, x.loops := s.x.loops }
      let unnamed := if frame.any (·.1 == "OPTIND") then { unnamed with getoptsIdx := s.getoptsIdx, getoptsPos := s.getoptsPos } else unnamed
      let unref := { unnamed with
        posArgs := savedPos
        locals := restLocals
        localArrays := restLocalArrays
        x.localAssocs := restLocalAssocs
        x.namerefs := match after.x.namerefs with | [] => [] | rs => rs.filter (·.1 ≤ restLocals.length) }
      let restored := restoreLocalAssocs (restoreLocalArrays (restoreLocals unref frame) arrFrame) asFrame
      match res.flow with
      | .ret c =>
        let finalRes : EvalResult := { res with ok := c == 0, exitCode := c, flow := .none }
        pure (backAt (setLastExit restored c), finalRes)
      | .exit c =>
        pure (setLastExit (if after.x.hooks || after.x.abort.isSome then restored else after) c, { res with ok := c == 0, exitCode := c, shouldExit := true })
      | _ =>
        pure (backAt restored, { res with flow := .none })

def testVarSet (s : ReplState) : List String → Option (ReplState × EvalResult)
  | "!" :: rest =>
    (testVarSet s rest).map (fun (s1, r) =>
      if r.shouldExit then (s1, r) else (s1, { r with ok := !r.ok, exitCode := if r.ok then 1 else 0 }))
  | ["-v", name] =>
    some (match varIsSet s name with
      | .ok (s1, b) => (s1, { ok := b, exitCode := if b then 0 else 1, stdout := "", stderr := "" })
      | .error (s1, e) => fault s1 e)
  | _ => none

def evalArgvFuel (fuel : Nat) (s : ReplState) (cmdEnv : List (String × String))
    (argv : List String) (stdinOpt : Option String) : IO (ReplState × EvalResult) :=
  match fuel with
  | 0 => do pure (abortEval 1 (← limitHit s))
  | f + 1 => do
    match argv with
    | [] => pure (s, okRes)
    | cmd :: args =>
      match getFunc s cmd with
      | some bodySrc => callFunctionFuel f s cmd bodySrc args stdinOpt
      | none =>
        match cmd, args with
        | "echo", eargs => pure (s, okRes (evalEchoArgs eargs))
        | "cd", _ | "pushd", _ | "popd", _ | "dirs", _ =>
          let (s1, r) ← match cmd, args with
            | "cd", _ => evalCd.flagged s args
            | _, _ => evalPushPop s cmd args
          if !s1.x.hooks || s1.cwd == s.cwd then return (s1, r)
          let (s1, r) ← emitRes (s1, r) (cmd :: args)
          let mut st := s1
          for fn in hookFns s1 "chpwd" do
            st := (← evalArgvFuel f st cmdEnv [fn] none).1
          pure (setLastExit st r.exitCode, r)
        | "pwd", _ => evalCd.shown s args
        | "true", _ => pure (s, okRes)
        | ":", _ => pure (s, okRes)
        | "false", _ => pure (s, { ok := false, exitCode := 1, stdout := "", stderr := "" })
        | "return", _ :: _ :: _ => pure (s, errRes "return: too many arguments" 2)
        | "return", _ | "break", _ | "continue", _ => pure (abortEval.leaves s cmd args)
        | "shift", [] =>
          match s.posArgs with
          | [] => pure (s, errRes "shift: can't shift that many")
          | _ :: tl => pure ({ s with posArgs := tl }, okRes)
        | "shift", [ns] =>
          match ns.toNat? with
          | none => pure (s, errRes s!"shift: numeric argument required: {ns}")
          | some n =>
            if n > s.posArgs.length then pure (s, errRes "shift: can't shift that many")
            else pure ({ s with posArgs := s.posArgs.drop n }, okRes)
        | "local", largs => pure (evalDeclareCmd s "local" largs)
        | "declare", dargs | "typeset", dargs => pure (evalDeclareCmd s cmd dargs)
        | "mapfile", margs | "readarray", margs =>
          evalMapfileFd s margs
        | "complete", cargs => pure (evalCompleteArgs s cargs)
        | "bind", bargs => pure (evalBindArgs s bargs)
        | "shopt", sargs =>
          pure (evalShoptCmd s sargs)
        | "export", eargs => pure (evalExportCmd s eargs)
        | "set", [] =>
          let all := mergedVarEnv s
          let lines := sortStrings (all.map (fun (k, v) => s!"{k}={quoteWord.plainly v true}"))
          let out := unlines lines
          pure (s, okRes out)
        | "set", ["-o"] => pure (s, okRes (listOptions s false))
        | "set", ["+o"] => pure (s, okRes (listOptions s true))
        | "set", sargs =>
          match parseSetArgs s sargs with
          | .ok (s', _) => pure (s', okRes)
          | .error e => pure (s, errRes e 2)
        | "unset", uargs =>
          let mut st := s
          let mut unsetFuncsOnly := false
          let mut missing := ""
          let mut unsetRef := false
          for name in uargs do
            if name == "-f" then
              unsetFuncsOnly := true
            else if name == "-v" then
              unsetFuncsOnly := false
            else if name == "-n" then
              unsetRef := true
            else if unsetFuncsOnly || Leash.ShellParse.isValidVarName name then
              if unsetFuncsOnly then
                st := unsetFunc st name
              else if unsetRef && (st.x.namerefs.find? (·.2.1 == name)).isSome then
                st := { st with x.namerefs := st.x.namerefs.filter (·.2.1 != name) }
              else if ["UID", "EUID", "PPID"].contains (refName st name) then
                missing := missing ++ s!"unset: {name}: cannot unset: readonly variable\n"
              else
                match unsetVarChecked st name with
                | .ok st' =>
                  let own := refName st name
                  let st' := if ["RANDOM", "SRANDOM", "SECONDS", "LINENO", "BASHPID", "EPOCHSECONDS", "EPOCHREALTIME", "BASH_COMMAND", "BASH_SUBSHELL"].contains own && !st.locals.any (·.any (·.1 == own)) && !st.x.place.plain.contains own then { st' with x.place.plain := own :: st.x.place.plain } else st'
                  st := unsetAssocArr (unsetArray (unsetFunc (dropAttrs st' [refName st' name]) name) name) name
                  if !st.x.toExport.isEmpty then st := { st with x.toExport := st.x.toExport.filter (· != name) }
                  if name == "FUNCNAME" then st := { st with x.callNames := [] }
                | .error e => return (st, errRes s!"unset: {e}")
            else
              match parseArraySubscript name with
              | some (arrName, idxStr) =>
                if isReadonly st arrName then
                  return (st, errRes s!"unset: {arrName}: readonly variable")
                if let some m := getAssocArr st arrName then
                  st := setAssocArr st arrName (assocDel idxStr m)
                  continue
                if (getArray st arrName).isNone then continue
                match evalArithInt st idxStr with
                | .ok (st1, idx) =>
                  if (sparseResolveIdx (arrayBase st1 arrName) idx).isNone then
                    missing := missing ++ s!"unset: [{idx}]: bad array subscript\n"
                  st := unsetArrayElem st1 arrName idx
                | .error (st1, e) => return fault st1 (tagSubscript e)
              | none =>
                return (st, errRes s!"unset: invalid identifier: {name}")
          pure (st, if missing.isEmpty then okRes else errRes missing)
        | "readonly", rargs =>
          if rargs.isEmpty || rargs == ["-p"] then
            let lines := sortStrings (s.readonlyVars.map (fun k =>
              match getShellVar s k with
              | some v => s!"readonly {k}={v}"
              | none => s!"readonly {k}"))
            let out := unlines lines
            pure (s, okRes out)
          else
            pure <| evalExportCmd.eachName (fun st arg => Id.run do
              if arg == "-p" then return (st, okRes)
              match splitEq arg with
              | some (k0, v) =>
                let k := (Leash.ShellParse.appendName k0).getD k0
                if Leash.ShellParse.isValidVarName k then
                  match assignWordChecked st k0 v with
                  | .ok st' => return (markReadonly st' k, okRes)
                  | .error (st', e) => return if tagged e then fault st' e else (st', errRes s!"readonly: {e}")
                else
                  return (st, errRes s!"readonly: invalid identifier: {k}")
              | none =>
                if Leash.ShellParse.isValidVarName arg then
                  return (markReadonly st arg, okRes)
                else
                  return (st, errRes s!"readonly: invalid identifier: {arg}")) s rargs
        | "trap", targs =>
          match targs with
          | ["-l"] => pure (s, okRes killListing)
          | [] | ["-p"] =>
            let shown := if s.x.shownTraps.isEmpty then s.traps else s.x.shownTraps
            let sorted := (shown.toArray.qsort (fun a b => trapRank a.1 < trapRank b.1)).toList
            pure (s, okRes (String.join (sorted.map (fun (sig, act) => trapLine sig act ++ "\n"))))
          | "-p" :: sigs =>
            let out := String.join (sigs.filterMap (fun sg => (lookupAssoc (normTrapSig sg) (if s.x.shownTraps.isEmpty then s.traps else s.x.shownTraps)).map (fun act => trapLine (normTrapSig sg) act ++ "\n")))
            pure (s, okRes out)
          | act :: sigs =>
            if sigs.isEmpty then
              pure (← syncSignals s { clearTrap s act with x.shownTraps := [] }, okRes)
            else
              let mut st := s
              for sig in sigs do
                if act == "-" then st := clearTrap st sig
                else st := setTrap st sig act
              pure (← syncSignals s { st with x.shownTraps := [] }, okRes)
        | "umask", uargs =>
          match uargs with
          | [] => pure (s, okRes (formatUmask s.umask ++ "\n"))
          | ["-S"] => pure (s, okRes (formatUmaskSym s.umask ++ "\n"))
          | [maskStr] =>
            match parseOctalMask maskStr with
            | some m =>
              let _ ← Posix.syscall6 95 (USize.ofNat (m % 512)) 0 0 0 0 0
              pure ({ s with umask := m % 512 }, okRes)
            | none => pure (s, errRes s!"umask: invalid octal number: {maskStr}")
          | _ => pure (s, errRes "umask: too many arguments")
        | "times", _ =>
          let out ← evalTimesIO
          pure (s, okRes out)
        | "getopts", optstring :: varName :: gargs =>
          if !Leash.ShellParse.isValidVarName varName then
            pure (s, errRes s!"getopts: invalid identifier: {varName}" 2)
          else
            let targetArgs := if gargs.isEmpty then s.posArgs else gargs
            let envIdx := (getShellVar s "OPTIND").bind String.toNat?
            let (curIdx, curPos) :=
              match envIdx with
              | some i => if i != s.getoptsIdx then (max 1 i, 0) else (s.getoptsIdx, s.getoptsPos)
              | none => (s.getoptsIdx, s.getoptsPos)
            let setOpt := fun (opt : String) (argOpt : Option String) (nIdx nPos : Nat) =>
              let s1 := assignShellVar s varName (shaped s varName opt)
              let s2 := match argOpt with
                | some v => assignShellVar s1 "OPTARG" v
                | none => unsetVar s1 "OPTARG"
              { assignShellVar s2 "OPTIND" (toString nIdx) with getoptsIdx := nIdx, getoptsPos := nPos }
            match getoptsStep optstring targetArgs curIdx curPos with
            | .done nIdx => pure (setOpt "?" none nIdx 0, { ok := false, exitCode := 1, stdout := "", stderr := "" })
            | .ok opt argOpt nIdx nPos => pure (setOpt opt argOpt nIdx nPos, okRes)
            | .err opt argOpt msg nIdx nPos =>
              pure (setOpt opt argOpt nIdx nPos, { ok := true, exitCode := 0, stdout := "", stderr := msg })
        | "getopts", _ =>
          pure (s, errRes "getopts: usage: getopts optstring name [arg...]" 2)
        | "jobs", _ =>
          let s' ← settleJobs s
          let shown := visibleJobs s'
          let lines := if args.contains "-p" then shown.map (fun j => toString ((j.members.head?.map (·.1)).getD j.pid))
            else formatJobs shown
          let kept := s'.jobs.map (fun j => if j.status.isDone then { j with id := 0 } else j)
          pure ({ s' with jobs := kept }, okRes (unlines lines))
        | "wait", wargs => evalWait s wargs
        | "let", [] => pure (s, errRes "let: expression expected")
        | "let", largs =>
          pure (runLets s 0 largs)
        | "kill", "-l" :: specs | "kill", "-L" :: specs => pure (s, killList specs)
        | "kill", kargs =>
          match parseKillArgs kargs with
          | .error e => pure (s, errRes e)
          | .ok (_, []) => pure (s, errRes "kill: usage: kill [-s sig | -sig] pid|%job ..." 2)
          | .ok (sigNum, targets) =>
            let mut st ← settleJobs s
            let mut allOk := true
            let mut errAcc := ""
            for tgt in targets do
              match parseJobSpec st tgt with
              | some j =>
                if j.status.isDone && tgt.startsWith "%" then
                  pure ()
                else if j.status.isDone || !(← signalJob j sigNum) then
                  allOk := false
                  errAcc := errAcc ++ s!"kill: ({j.pid}): No such process\n"
                else if j.group && (sigNum == 19 || sigNum == 20) then
                  st := updateJobStatus st j.id .stopped
                else if sigNum == 18 then
                  st := updateJobStatus st j.id .running
              | none =>
                match tgt.toInt? with
                | some pid =>
                  let target := USize.ofNat pid.natAbs
                  if !(← sendSignal (if pid < 0 then 0 - target else target) sigNum) then
                    allOk := false
                    errAcc := errAcc ++ s!"kill: ({pid}): No such process\n"
                | none =>
                  allOk := false
                  errAcc := errAcc ++ s!"kill: {tgt}: invalid process or job\n"
            pure (st, { ok := allOk, exitCode := if allOk then 0 else 1, stdout := "", stderr := errAcc })
        | "bg", bargs =>
          let spec := bargs.head?.getD "%%"
          match parseJobSpec s spec with
          | none => pure (s, errRes s!"bg: {spec}: no such job")
          | some j =>
            let _ ← signalJob j 18
            let s' := updateJobStatus s j.id .running
            pure (s', okRes s!"[{j.id}]+ {j.cmd} &\n")
        | "fg", fargs =>
          let spec := fargs.head?.getD "%%"
          match parseJobSpec s spec with
          | none => pure (s, errRes s!"fg: {spec}: no such job")
          | some j =>
            let s1 := updateJobStatus s j.id .running
            if jobControl s && j.group then
              giveTerminal ((j.members.head?.map (·.1)).getD j.pid)
              let _ ← signalJob j 18
              awaitForeground s1 j.pid
            else
              let _ ← signalJob j 18
              let (s2, ec, out, err) ← waitForJob s1 j
              pure (s2, { ok := ec == 0, exitCode := ec, stdout := out, stderr := err })
        | "eval", [] => pure (s, okRes)
        | "eval", eargs =>
          let joined := String.intercalate " " eargs
          if joined.trimAscii.isEmpty then pure (s, okRes)
          else
            match parseLines joined (if s.x.place.on then some s.x.place.line else none) with
            | .error e => pure (setLastExit s 2, errRes s!"eval: {e.msg}" 2)
            | .ok cs => evalLines (fun st c => evalSCmdFuel f st c stdinOpt) s cs
        | "source", path :: sargs | ".", path :: sargs =>
          evalSourceFuel f s path sargs stdinOpt
        | "source", [] | ".", [] =>
          pure (s, errRes s!"{cmd}: filename argument required" 2)
        | "command", cargs =>
          let (optV, optCapV, optP, rest) := parseCommandFlags cargs
          let effEnv := if optP then setAssoc "PATH" "/bin:/usr/bin:/usr/local/bin" cmdEnv else cmdEnv
          if optV || optCapV then
            pure (s, ← describeCmds "command" s effEnv rest optCapV)
          else
            match rest with
            | [] => pure (s, okRes)
            | subCmd :: subArgs =>
              let sBypass := unsetFunc s subCmd
              let (s', res) ← evalArgvFuel f sBypass effEnv (subCmd :: subArgs) stdinOpt
              pure (match getFunc s subCmd with | some src => setFunc s' subCmd src | none => s', res)
        | "builtin", bargs =>
          match if bargs.head? == some "--" then bargs.drop 1 else bargs with
          | [] => pure (s, okRes)
          | name :: rest =>
            if (findBuiltinKind name).isNone || ["env", "expr", "clear", "reset"].contains name then
              pure (s, errRes s!"builtin: {name}: not a shell builtin")
            else
              let (s', res) ← evalArgvFuel f (unsetFunc s name) cmdEnv (name :: rest) stdinOpt
              pure (match getFunc s name with | some src => setFunc s' name src | none => s', res)
        | "exec", [] => pure (s, okRes)
        | "hash", hargs => pure (s, ← describeCmds.found s cmdEnv hargs)
        | "enable", eargs => pure (s, describeCmds.enabled eargs)
        | "caller", cargs => pure (s, describeCmds.callers s cargs)
        | "ulimit", uargs =>
          let s ← if s.x.shared then ownProcess s else pure s
          pure (s, ← evalTimesIO.limits uargs)
        | "disown", dargs => evalWait.disowned s dargs
        | "compgen", cargs => pure (s, evalCompleteArgs.offered cargs)
        | "type", targs =>
          let given := targs.takeWhile (fun a => a.startsWith "-" && a.length > 1 && a != "--")
          let flags := given.flatMap (fun a => (a.drop 1).toString.toList)
          let rest := targs.drop given.length
          match flags.find? (fun c => !"afptP".toList.contains c) with
          | some c => pure (s, errRes s!"type: -{c}: invalid option\ntype: usage: type [-afptP] name [name ...]" 2)
          | none => pure (s, ← describeCmds "type" s cmdEnv (if rest.head? == some "--" then rest.drop 1 else rest) true flags)
        | "[", targs =>
          match targs.reverse with
          | "]" :: revInner =>
            if let some r := testVarSet s revInner.reverse then return r
            match ← evalTestArgs s revInner.reverse with
            | some b => pure (s, { ok := b, exitCode := if b then 0 else 1, stdout := "", stderr := "" })
            | none =>
              match badTestInt revInner.reverse with
              | some x => pure (s, errRes s!"[: {x}: integer expected" 2)
              | none => evalExternalState s cmdEnv cmd targs stdinOpt
          | _ => pure (s, errRes "[: missing ']'" 2)
        | "test", targs =>
          if let some r := testVarSet s targs then return r
          match ← evalTestArgs s targs with
          | some b => pure (s, { ok := b, exitCode := if b then 0 else 1, stdout := "", stderr := "" })
          | none =>
            match badTestInt targs with
            | some x => pure (s, errRes s!"test: {x}: integer expected" 2)
            | none => evalExternalState s cmdEnv cmd targs stdinOpt
        | "env", [] =>
          if !(← fastFilesOk.own cmdEnv cmd) then return ← evalExternalState s cmdEnv cmd args stdinOpt
          let lines := sortStrings (cmdEnv.map (fun (k, v) => s!"{k}={v}"))
          let out := unlines lines
          pure (s, okRes out)
        | "env", _ =>
          evalExternalState s cmdEnv cmd args stdinOpt
        | "reset", [] =>
          pure (← resetShell s, { ok := true, exitCode := 0, stdout := "", stderr := "", didReset := true })
        | "history", [] =>
          let entries := historyEntries s
          let numbered := (List.range entries.length).zip entries
          let lines := numbered.map (fun (i, h) => s!"{i + 1}  {h}")
          let out := unlines lines
          pure (s, okRes out)
        | "help", [] => pure (s, okRes helpText)
        | "exit", [] =>
          let c := s.x.trapExit.getD s.lastExit
          pure (s, { ok := c == 0, exitCode := c, stdout := "", stderr := "", shouldExit := true, flow := .exit c })
        | "exit", [codeStr] =>
          match codeStr.toInt? with
          | some n =>
            let code := n % 256
            pure (s, { ok := code == 0, exitCode := code, stdout := "", stderr := "", shouldExit := true, flow := .exit code })
          | none => pure (s, { ok := false, exitCode := 2, stdout := "", stderr := s!"exit: numeric argument required: {codeStr}\n", shouldExit := true, flow := .exit 2 })
        | "exit", codeStr :: _ :: _ =>
          if codeStr.toInt?.isSome then pure (fault s "\x02exit: too many arguments" 2)
          else pure (s, { errRes s!"exit: numeric argument required: {codeStr}" 2 with shouldExit := true, flow := .exit 2 })
        | "read", rargs =>
          let (rawMode, names) := parseReadFlags rargs
          if rargs.isEmpty || rawMode || rargs.head?.any (·.startsWith "-") || (names.all Leash.ShellParse.isValidVarName && names.length ≥ 1 && names.head? != some "read") then
            let started ← IO.monoNanosNow
            let (s, early) ← settleBeforeRead (fun st c => evalSCmdFuel f st c none true) s rargs started
            if early.shouldExit || early.flow != .none then return (s, early)
            let (s', res) ← evalShellRead s rargs (lookupAssoc "IFS" cmdEnv) started
            pure (s', { res with stdout := early.stdout ++ res.stdout, stderr := early.stderr ++ res.stderr })
          else
            match rargs with
            | [path] => evalRead s path none
            | [path, range] => evalRead s path (some range)
            | _ => pure (s, errRes "read: usage: read <path> [start-end]")
        | "write", [path, content] => evalWrite s path content
        | "write", _ => pure (s, errRes "write: usage: write <path> <content>")
        | "patch", [path, oldStr, newStr] => evalPatch s path oldStr newStr
        | "patch", _ => pure (s, errRes "patch: usage: patch <path> <old> <new>")
        | "cat", cargs =>
          if !s.interactiveTty then
            let shut := !(← isOpen 1)
            let found ← fastFilesOk s cargs
            match ← (do if found.isSome && (← fastFilesOk.own cmdEnv cmd) then (← Proven.apart cargs (resolveSandboxPath s) (found == some true || shut)).val.bindM (evalCatFast s) else pure none) with
            | some res => pure (s, res)
            | none => evalExternalState s cmdEnv cmd cargs stdinOpt
          else
            evalExternalState s cmdEnv cmd cargs stdinOpt
        | "tail", targs =>
          if !s.interactiveTty then
            match ← (do if (← fastFilesOk s targs).isSome && (← fastFilesOk.own cmdEnv cmd) then (← Proven.apart targs (resolveSandboxPath s)).val.bindM (evalTailFast s) else pure none) with
            | some res => pure (s, res)
            | none => evalExternalState s cmdEnv cmd targs stdinOpt
          else
            evalExternalState s cmdEnv cmd targs stdinOpt
        | "wc", wargs =>
          if !s.interactiveTty then
            match ← (do if (← fastFilesOk s wargs).isSome && (← fastFilesOk.own cmdEnv cmd) then (← Proven.apart wargs (resolveSandboxPath s)).val.bindM (evalWcFast s) else pure none) with
            | some res => pure (s, res)
            | none => evalExternalState s cmdEnv cmd wargs stdinOpt
          else
            evalExternalState s cmdEnv cmd wargs stdinOpt
        | "ls", largs =>
          if s.sandboxRoot.isSome then
            match largs with
            | [] => evalLs s none
            | [dir] => evalLs s (some dir)
            | _ => pure (s, errRes "ls: sandbox mode accepts at most one directory argument")
          else if !s.interactiveTty then
            match ← (do if (← fastFilesOk.own cmdEnv cmd) then evalLsFast s largs else pure none) with
            | some res => pure (s, res)
            | none =>
              let (s', res) ← evalExternalState s cmdEnv cmd largs stdinOpt
              if res.exitCode != 127 then pure (s', res)
              else match largs with
                | [] => evalLs s none
                | [dir] => evalLs s (some dir)
                | _ => pure (s, res)
          else
            let (s', res) ← evalExternalState s cmdEnv cmd largs stdinOpt
            if res.exitCode != 127 then pure (s', res)
            else match largs with
              | [] => evalLs s none
              | [dir] => evalLs s (some dir)
              | _ => pure (s, res)
        | "find", fargs =>
          if s.sandboxRoot.isSome then
            match fargs with
            | [] => evalFind s none none
            | [dir] => evalFind s (some dir) none
            | [dir, pat] => evalFind s (some dir) (some pat)
            | _ => pure (s, errRes "find: sandbox mode usage: find [dir] [pattern]")
          else
            let (s', res) ← evalExternalState s cmdEnv cmd fargs stdinOpt
            if res.exitCode != 127 then pure (s', res)
            else match fargs with
              | [] => evalFind s none none
              | [dir] => evalFind s (some dir) none
              | [dir, pat] => evalFind s (some dir) (some pat)
              | _ => pure (s, res)
        | "grep", gargs =>
          if s.sandboxRoot.isSome then
            let (ci, ln, co, rest) := parseGrepFlags gargs
            match rest with
            | [pat] => evalGrep s ci ln co pat none (some (← readStdinText))
            | [pat, path] => evalGrep s ci ln co pat (some path) none
            | _ => pure (s, errRes "grep: sandbox mode usage: grep [-i|-n|-c] <pat> [path]")
          else if !s.interactiveTty then
            match ← (do if (← fastFilesOk s gargs).isSome && (← fastFilesOk.own cmdEnv cmd) then (← Proven.apart gargs (resolveSandboxPath s)).val.bindM (evalGrepFast s) else pure none) with
            | some res => pure (s, res)
            | none =>
              let (s', res) ← evalExternalState s cmdEnv cmd gargs stdinOpt
              if res.exitCode != 127 then pure (s', res)
              else
                let (ci, ln, co, rest) := parseGrepFlags gargs
                match rest with
                | [pat] => evalGrep s ci ln co pat none (some (← readStdinText))
                | [pat, path] => evalGrep s ci ln co pat (some path) none
                | _ => pure (s, res)
          else
            let (s', res) ← evalExternalState s cmdEnv cmd gargs stdinOpt
            if res.exitCode != 127 then pure (s', res)
            else
              let (ci, ln, co, rest) := parseGrepFlags gargs
              match rest with
              | [pat] => evalGrep s ci ln co pat none (some (← readStdinText))
              | [pat, path] => evalGrep s ci ln co pat (some path) none
              | _ => pure (s, res)
        | "stat", sargs =>
          if s.sandboxRoot.isSome then
            match sargs with
            | [path] => evalStat s path
            | _ => pure (s, errRes "stat: sandbox mode usage: stat <path>")
          else
            let (s', res) ← evalExternalState s cmdEnv cmd sargs stdinOpt
            if res.exitCode != 127 then pure (s', res)
            else match sargs with
              | [path] => evalStat s path
              | _ => pure (s, res)
        | "gen", [] => evalGen s
        | "sys", [] => evalGen s
        | "theme", targs => pure (evalTheme s targs)
        | "expr", [] => pure (s, errRes "expr: usage: expr <arith>")
        | "expr", eargs =>
          let simple := eargs.length > 2 && eargs.all (fun a => ["+", "-", "*", "/", "%", "(", ")"].contains a || (a.toInt?.isSome && !a.startsWith "+"))
          let inside := simple && (← fastFilesOk.own cmdEnv cmd)
          if !inside && (← findInPathExt cmdEnv cmd s.sandboxRoot s.cwd).isSome then
            return ← evalExternalState s cmdEnv cmd eargs stdinOpt
          match evalExprStr (String.intercalate " " eargs) with
          | .ok v => pure (s, { okRes (toString v ++ "\n") with ok := v != 0, exitCode := if v == 0 then 1 else 0 })
          | .error e => pure (s, errRes s!"expr: {e}" 2)
        | "alias", aargs =>
          let listing := unlines ((s.aliases.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => s!"alias {k}={evalCompleteArgs.inSingle v}")
          let flags := aargs.takeWhile (fun a => a.startsWith "-" && a.length > 1 && a != "--")
          let names := if aargs[flags.length]? == some "--" then aargs.drop (flags.length + 1) else aargs.drop flags.length
          let listing := if flags.isEmpty && !names.isEmpty then "" else listing
          if let some bad := flags.find? (· != "-p") then
            pure (s, errRes s!"alias: {bad}: invalid option\nalias: usage: alias [-p] [name[=value] ... ]" 2)
          else
            let mut curAl := s.aliases
            let mut says : List (FileRules.Stream × String) := if listing.isEmpty then [] else [(.out, listing)]
            let mut code : Int := 0
            for arg in names do
              match splitEq arg with
              | some (k, v) =>
                if !k.isEmpty then curAl := setAssoc k v curAl
              | none =>
                match lookupAssoc arg curAl with
                | some v => if flags.isEmpty then says := (.out, s!"alias {arg}={evalCompleteArgs.inSingle v}\n") :: says
                | none =>
                  says := (.err, s!"alias: {arg}: not found\n") :: says
                  code := 1
            pure ({ s with aliases := curAl }, { okRes with ok := code == 0, exitCode := code, mixed := says.reverse })
        | "unalias", uargs =>
          match uargs with
          | [] => pure (s, errRes "unalias: usage: unalias [-a] name [name ...]" 2)
          | "-a" :: _ => pure ({ s with aliases := [] }, okRes "")
          | _ =>
            let names := if uargs.head? == some "--" then uargs.drop 1 else uargs
            let (kept, missing) := names.foldl (fun (kept, missing) k =>
              if (lookupAssoc k kept).isSome then (unsetAssoc k kept, missing) else (kept, k :: missing)) (s.aliases, [])
            let code : Int := if missing.isEmpty then 0 else 1
            let says := missing.reverse.map fun k => (FileRules.Stream.err, s!"unalias: {k}: not found\n")
            pure ({ s with aliases := kept }, { okRes with ok := code == 0, exitCode := code, mixed := says })
        | "clear", [] =>
          if ← fastFilesOk.own cmdEnv cmd then pure (s, okRes "") else evalExternalState s cmdEnv cmd args stdinOpt
        | "printf", pargs =>
          match parsePrintfArgs none pargs with
          | .error e => pure (s, errRes e 2)
          | .ok call =>
            let zone := match getShellVar s "TZ" with
              | some v => setAssoc "TZ" v cmdEnv
              | none => cmdEnv
            let (fmt, pargs, bad) ← localPrintf (if (lookupAssoc "TZ" cmdEnv).isSome then cmdEnv else zone) call.format call.args
            let noted := fun (r : EvalResult) =>
              if bad.isEmpty then r else { r with ok := false, exitCode := 1, mixed := (.err, bad) :: r.mixed }
            let outside := (if fmt.startsWith "-" then ["--", fmt] else [fmt]) ++ pargs
            match call.target with
            | none =>
              match evalPrintfFast fmt pargs with
              | some r => pure (s, noted r)
              | none =>
                let (s1, r) ← evalExternalState s cmdEnv cmd outside stdinOpt
                pure (s1, noted r)
            | some name =>
              let some (base, key) := splitTarget name | return (s, errRes s!"printf: `{name}': not a valid identifier" 2)
              let (text, r) ← match evalPrintfFast fmt pargs with
                | some r =>
                  let (out, err) := r.mixed.partition (·.1 == .out)
                  pure (String.join (out.map (·.2)) ++ r.stdout, { r with stdout := "", mixed := err })
                | none => do
                  let quiet := { s with interactiveTty := false, x.session := s.x.session.inner, x.execTail := false }
                  let ((_, r), raw) ← captureOut 0 (evalExternalState quiet cmdEnv cmd outside none)
                  pure (decode (raw.extract 0 ((raw.findIdx? (· == 0)).getD raw.size)), r)
              let (s, key) ← match key with
                | some k =>
                  if k.contains '$' || k.contains '`' then
                    let (s1, k1) ← expandHeredocBodyFuel f s k
                    pure (s1, some k1)
                  else pure (s, key)
                | none => pure (s, key)
              if s.x.abort.isSome then return (s, errRes "")
              match assignTarget s base key text with
              | .ok s1 => pure (s1, noted r)
              | .error (s1, e) => pure (if tagged e then fault s1 e else (s1, errRes e))
        | _, _ =>
          evalExternalState s cmdEnv cmd args stdinOpt

def evalSourceFuel (fuel : Nat) (s : ReplState) (path : String) (args : List String)
    (stdinOpt : Option String) : IO (ReplState × EvalResult) :=
  match fuel with
  | 0 => do pure (abortEval 1 (← limitHit s))
  | f + 1 => do
    match ← resolveSandboxPath s path with
    | .error e => pure (setLastExit s 1, errRes s!"{path}: {e}" 1)
    | .ok full =>
      try
        let content := decode (← IO.FS.readBinFile full)
        match parseLines content with
        | .error e => pure (s, errRes s!"{path}: {e.msg}" 2)
        | .ok cmds =>
          let run := fun st c => evalSCmdFuel f st c stdinOpt
          let outer := s.x.callNames
          let here := s.x.place
          let s := { s with x.callNames := "source" :: outer
                            x.place := { s.x.place with file := path, calls := (s.x.place.line, path) :: s.x.place.calls } }
          let back := fun (st : ReplState) =>
            { st with x.callNames := outer, x.place := { st.x.place with line := here.line, file := here.file, calls := here.calls } }
          let (s1, res0) ←
            if args.isEmpty then
              evalLines run s cmds
            else
              let saved := s.posArgs
              let (s', res) ← evalLines run { s with posArgs := args } cmds
              pure ({ s' with posArgs := saved }, res)
          let res1 := match res0.flow with
            | .ret c => { res0 with flow := .none, exitCode := c, ok := c == 0 }
            | _ => res0
          let (s2, res) ← runTrapCmd (fun st c => evalSCmdFuel f st c none true) "RETURN" s1 res1
          pure (setLastExit (back s2) res.exitCode, res)
      catch e =>
        if (leftCode e).isSome then throw e
        pure (s, errRes s!"{path}: {e}" 1)

def evalJobFuel (fuel : Nat) (s : ReplState) (cmd : SCmd) (suppressErrexit : Bool) :
    IO (ReplState × EvalResult) :=
  match fuel with
  | 0 => emitRes (setLastExit s 1, errRes "evaluation limit exceeded")
  | f + 1 => do
    match cmd with
    | .group body => evalJobFuel f s body suppressErrexit
    | .at line text inner =>
      let (placed, _) ← evalSCmdFuel f s (.at line text (.seq [])) none suppressErrexit
      evalJobFuel f { s with x.place := placed.x.place } inner suppressErrexit
    | .redir inner rs =>
      let psRef ← IO.mkRef ([] : List UInt32)
      let saved ← IO.mkRef ([] : List (UInt32 × Option UInt32))
      let opening := do
        let opened ← applyRedirsFuel f s rs saved (some psRef)
        redirKeep saved
        closeRedirSubs psRef rs []
        pure opened
      let r ← FileRules.run (·.2.exitCode) (fun _ _ => false) opening
        (fun sR e => do
          let (s1, r1) ← emitRes (setLastExit sR 1, errRes e)
          pure ⟨(s1, { r1 with exitCode := 1 }), fun _ => rfl⟩)
        fun sR => do
          let st := { sR with x.jobStdin := if readsStdin rs then 2 else 0 }
          if (← psRef.get).isEmpty then evalJobFuel f st inner suppressErrexit
          else evalSCmdFuel f { st with x.direct := if opensSubshell inner then 2 else 1 } (.subshell inner) none suppressErrexit
      closeProcSubs psRef
      pure r
    | _ => evalSCmdFuel f { s with x.execTail := true, x.direct := if opensSubshell cmd then 2 else 1 } (.subshell cmd) none suppressErrexit

def evalSCmdFuel (fuel : Nat) (s : ReplState) (cmd : SCmd) (stdinOpt : Option String)
    (suppressErrexit : Bool := false) : IO (ReplState × EvalResult) :=
  match fuel with
  | 0 => do pure (abortEval 1 (← limitHit s))
  | f + 1 => do
    if let .at line text inner := cmd then
      let s ← if s.x.place.on then pure s else do
        let mono ← IO.monoNanosNow
        let clock ← withPage fun page => do
          let _ ← Posix.syscall6 228 0 page 0 0 0 0
          let bytes := (← peek page 16).toList
          let read := fun (bs : List UInt8) => bs.foldr (fun b n => n * 256 + b.toNat) 0
          pure (read (bytes.take 8) * 1000000000 + read (bytes.drop 8))
        pure { s with x.place.wall := Int.ofNat clock - Int.ofNat mono }
      let s := (arrive s line text (← IO.monoNanosNow)).1
      let traced := !s.x.place.trapping && (lookupAssoc "DEBUG" s.traps).any (!·.isEmpty)
      if !traced then return ← evalSCmdFuel f s inner stdinOpt suppressErrexit
      let trace := fun (st : ReplState) => runTrapCmd (fun st c => evalSCmdFuel f st c none true) "DEBUG" st okRes
      match (match inner with | .redir c _ => c | c => c) with
      | .simple _ _ _ | .arithC _ | .condC _ | .caseC _ _ | .arrAssign _ _ _ | .arrElemAssign _ _ _ _ | .declArr _ _ _ | .forArith _ _ _ _ =>
        let (s1, r) ← trace s
        if r.shouldExit then return (s1, r)
        return ← evalSCmdFuel f s1 inner stdinOpt suppressErrexit
      | .pipe _ stages =>
        let mut st := s
        if !s.x.functrace then
          for stage in stages do
            if let .at line text (.simple _ _ _) := stage then
              let (s1, r) ← trace (arrive st line text (← IO.monoNanosNow)).1
              if r.shouldExit then return (s1, r)
              st := s1
        return ← evalSCmdFuel f st inner stdinOpt suppressErrexit
      | _ => return ← evalSCmdFuel f s inner stdinOpt suppressErrexit
    let calm := s.x.calm
    let suppressErrexit := suppressErrexit || calm
    let quiets := suppressErrexit && !calm && (match cmd with
      | .simple assigns words _ => assigns.any (wordHasCmdSub ·.2) || words.any wordHasCmdSub
      | _ => false)
    let s := if quiets then setExt s ({ · with calm := true }) else s
    let tail := s.x.execTail && execTailPos cmd
    let s := if s.x.execTail then setExt s ({ · with execTail := false }) else s
    let s := if s.x.jobStdin == 2 && !(cmd matches .subshell _) then setExt s ({ · with jobStdin := 1 }) else s
    let looping := s.x.looping
    let within := s.x.loops
    let loops := cmd matches .forC _ _ _ | .forArith _ _ _ _ | .whileC _ _ _
    let s := if loops then setExt s fun x => { x with looping := looping || x.session != .none, loops := within + 1 } else s
    let done ← (do
        match cmd with
        | .at _ _ inner => evalSCmdFuel f s inner stdinOpt suppressErrexit
        | .seq cmds =>
          evalSeqPosixM (fun st c supp => evalSCmdFuel f st c stdinOpt supp) suppressErrexit s okRes cmds
        | .andOr first rest =>
          let firstSupp := suppressErrexit || !rest.isEmpty
          let (s1, r1) ← evalSCmdFuel f s first stdinOpt firstSupp
          evalAndOrTailPosixM (fun st c supp => evalSCmdFuel f st c stdinOpt supp) suppressErrexit s1 r1 rest
        | .pipe neg cmds =>
          let (s', rawRes) ←
            match cmds with
            | [] => pure (s, okRes)
            | [single] => evalSCmdFuel f s single stdinOpt (suppressErrexit || neg)
            | stages =>
              let s ← settleJobs s
              let (s', res) ← runPipeline (fun st c => evalSCmdFuel f { st with x.stageFuel := if c matches .at _ _ _ then f - 2 else f - 1 } c stdinOpt (suppressErrexit || neg)) s stages
              pure (setLastExit (← settleJobs s') res.exitCode, res)
          let (s'', r2) ←
            if cmds.length ≥ 2 then leafPost (fun st c => evalSCmdFuel f st c none true) (suppressErrexit || neg) rawRes.codes (s', rawRes)
            else pure (s', rawRes)
          pure (applyNeg neg s'' r2)
        | .simple assigns args redirs =>
          let s ← settleSubs s
          let whole := s.x.direct != 0
          let s := if whole then setExt s ({ · with direct := 0 }) else s
          let r ← do
            let psRef ← IO.mkRef ([] : List UInt32)
            let saved ← IO.mkRef ([] : List (UInt32 × Option UInt32))
            try
                if args.isEmpty then
                  let finish := fun (st : ReplState) (base : EvalResult) => do
                    let before ← psRef.get
                    let named := readsStdin redirs || redirs.any (·.into.isSome)
                    let opening := do
                      let (after, opened) ← applyRedirsFuel f st redirs saved (some psRef) (!named)
                      closeRedirSubs psRef redirs before
                      pure (if named then sameVars st after else after, opened)
                    FileRules.run (·.2.exitCode) (fun sR e => tagged e || sR.x.abort.isSome) opening
                      (fun sR e => pure ⟨arithFault sR e, arithFault_fails sR e⟩) fun sR => emitRes (sR, base)
                  let hasSub := assigns.any (fun (_, vw) => wordHasCmdSub vw)
                  let mut cur := s
                  let mut traceStr := ""
                  let mut assignErr : Option String := none
                  for (k, vw) in assigns do
                    let (cur1, vr) ← expandWordToStrFuel f cur vw (some psRef) true
                    cur := cur1
                    match vr with
                    | .error e =>
                      assignErr := some e
                      break
                    | .ok v =>
                      if cur.xtrace then
                        traceStr := traceStr ++ s!"+ {k}={quoteWord.plainly v true}\n"
                      match assignWordChecked cur k v with
                      | .ok cur2 => cur := cur2
                      | .error (cur2, e) =>
                        cur := cur2
                        assignErr := some e
                        break
                  writeErr (encode traceStr)
                  match assignErr with
                  | some e => pure (fault cur e)
                  | none =>
                    let code := assignOnlyExit hasSub cur.lastExit
                    let baseRes : EvalResult := { okRes with ok := code == 0, exitCode := code }
                    let (after, res) ← finish cur baseRes
                    pure (setLastExit after res.exitCode, res)
                else
                  let (sArg, argRes) ← expandGlobPattern (expandWordsFuel f s args (some psRef))
                  match argRes with
                  | .error e =>
                    pure (fault sArg e)
                  | .ok argv =>
                    let sArg ← if sArg.x.shared && splitsShell sArg (whole || tail) argv then ownProcess sArg else pure sArg
                    let locked := if sArg.readonlyVars.isEmpty then [] else assigns.filter (prefixReadonly sArg ·.1)
                    for (k, _) in locked do
                      writeErr (encode s!"{(Leash.ShellParse.appendName k).getD k}: readonly variable\n")
                    let usable := if locked.isEmpty then assigns else assigns.filter (!prefixReadonly sArg ·.1)
                    let (cur, er) ← evalCmdEnvM (fun st w => expandWordToStrFuel f st w (some psRef) true) sArg sArg.env usable
                    match er with
                    | .error e => pure (fault cur e)
                    | .ok cmdEnv =>
                      let traceStr :=
                        if cur.xtrace && !argv.isEmpty then "+ " ++ String.intercalate " " (argv.map quoteWord.plainly) ++ "\n"
                        else ""
                      let before ← psRef.get
                      if !traceStr.isEmpty then writeErr (encode traceStr)
                      let leaves := fun (_ : Unit) => match argv with
                        | "command" :: name :: _ => !name.startsWith "-" && runsOutside cur name
                        | _ => runsOutside cur (argv.headD "")
                      let outside := redirs.any (!steady cur ·) && leaves ()
                      let opening := do
                        let (sR, opened) ← applyRedirsFuel f cur redirs saved (some psRef) (!outside)
                        let sR := if outside && opened matches .ok () then sameVars cur sR else sR
                        let tail := tail && ((s.x.jobPid != 0 && !(cur.x.replies && sR.jobs.any (·.drains))) || (← psRef.get).isEmpty)
                        closeRedirSubs psRef redirs before
                        pure ((sR, tail), opened)
                      let refuse := fun (at_ : ReplState × Bool) (e : String) => do
                        let sR := at_.1
                        redirRestore saved
                        if leaves () then
                          let code := if tagged e && e.startsWith "\x01" && sR.x.oneShot && !sR.x.inner && !sR.errexit then 127 else 1
                          pure ⟨(setLastExit { sR with vars := cur.vars, env := cur.env, arrays := cur.arrays, x.assocs := cur.x.assocs } code, errRes e code),
                            fun h => by simp only [Bool.or_eq_false_iff] at h; simp [code, h.1, errRes]⟩
                        else pure ⟨arithFault sR e, arithFault_fails sR e⟩
                      FileRules.run (·.2.exitCode) (fun at_ e => tagged e || at_.1.x.abort.isSome) opening refuse fun (sR, tail) => do
                        match argv with
                        | ["exec"] | ["command", "exec"] | ["builtin", "exec"] =>
                          redirKeep saved
                          closeProcSubs psRef
                          let (_, res) ← emitRes (sR, okRes)
                          pure (setLastExit sR res.exitCode, res)
                        | "exec" :: execCmd :: execArgs | "command" :: "exec" :: execCmd :: execArgs | "builtin" :: "exec" :: execCmd :: execArgs =>
                          let replaces := (findBuiltinKind execCmd).isSome || (← findInPathExt cmdEnv execCmd sR.sandboxRoot sR.cwd).isSome
                          let sR ← if replaces then syncSignals sR (clearTrap sR "EXIT") else pure sR
                          let (sAfter, rawRes) ← evalArgvFuel f { sR with x.execTail := tail } cmdEnv (execCmd :: execArgs) none
                          let (_, finalRes) ← emitRes (sAfter, rawRes) (execCmd :: execArgs)
                          pure (setLastExit sAfter finalRes.exitCode, { finalRes with shouldExit := true, flow := .exit finalRes.exitCode })
                        | [] =>
                          let code := assignOnlyExit (args.any wordHasCmdSub) sR.lastExit
                          let (_, res) ← emitRes (sR, { okRes with ok := code == 0, exitCode := code })
                          pure (setLastExit sR res.exitCode, res)
                        | _ =>
                          let runSt := if redirs.isEmpty then sR else { sR with interactiveTty := false }
                          let runSt := if suppressErrexit && !runSt.x.calm && seesPrefix runSt ((argv.dropWhile (fun a => a == "command" || a == "builtin")).headD "") then
                            { runSt with x.calm := true } else runSt
                          let runSt := if tail then { runSt with x.execTail := true } else runSt
                          let shadowed := if usable.isEmpty || !seesPrefix runSt ((argv.dropWhile (fun a => a == "command" || a == "builtin")).headD "") then [] else prefixNames runSt usable
                          let (sAfter1, rawRes) ← evalArgvFuel f (if shadowed.isEmpty then runSt else enterPrefix runSt cmdEnv shadowed) cmdEnv argv none
                          let sAfter0 := if shadowed.isEmpty then sAfter1 else leavePrefix runSt sAfter1 shadowed
                          let sAfter := { sAfter0 with interactiveTty := sR.interactiveTty }
                          let last := argv.getLastD ""
                          let sAfter := if sAfter.x.place.on && lookupAssoc "_" sAfter.vars != some last then assignShellVar sAfter "_" last else sAfter
                          let (_, finalRes) ← emitRes (sAfter, rawRes) argv
                          pure (setLastExit sAfter finalRes.exitCode, finalRes)
            finally
              redirRestore saved
              closeProcSubs psRef
          leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] r f
        | .subshell body =>
          if jobControl s then
            let (s', res) ← runPipeline (fun st c => evalSCmdFuel f st c stdinOpt suppressErrexit) (← settleJobs s) [cmd]
            return ← emitRes (← leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] (setLastExit (← settleJobs s') res.exitCode, res) f)
          let sub : ReplState := {
            detachJobs (freshLocals (subTraps s)) true with
            x.place.depth := s.x.place.depth + (if s.x.place.on && s.x.direct != 2 then 1 else 0)
            x.execTail := tail
            x.shared := s.x.direct == 0
            x.direct := s.x.direct - 1
            x.jobStdin := s.x.jobStdin / 2
            x.holdTraps := s.x.holdTraps || s.x.sigMask != 0 }
          let (subFinal, resFinal) ← keepDir <| withSavedFds userFds <| withinShell sub do
            let done ← landed <$> evalSCmdFuel f sub body stdinOpt suppressErrexit
            if skipsExitTrap s done then pure done
            else runExitTrap (fun st c => evalSCmdFuel f st c none true) done
          let _ ← syncSignals subFinal s
          leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] (finishSubshell (adoptStatuses s subFinal) subFinal resFinal) f
        | .group body =>
          pure (errexitEnds suppressErrexit body (← evalSCmdFuel f s body stdinOpt suppressErrexit))
        | .redir inner rs =>
          let psRef ← IO.mkRef ([] : List UInt32)
          let saved ← IO.mkRef ([] : List (UInt32 × Option UInt32))
          let apart := inner matches .subshell _
          let assigns := apart && rs.any (fun r => r.into.isSome || r.op matches .heredoc _ _ true || r.target.any (!· matches .lit _))
          let reached ← IO.mkRef false
          let named := (inner matches .arrAssign _ _ _ | .arrElemAssign _ _ _ _) && (readsStdin rs || rs.any (·.into.isSome))
          try
            let opening := do
              let (after, opened) ← applyRedirsFuel f s rs saved (some psRef) (!(apart || named))
              closeRedirSubs psRef rs []
              pure (if named then sameVars s after else after, opened)
            let refuse := fun (sR : ReplState) (e : String) =>
              let back := if apart then sameVars s sR else sR
              pure ⟨arithFault back e, fun h => arithFault_fails back e (by simp only [back]; split <;> exact h)⟩
            let r ← FileRules.run (·.2.exitCode) (fun sR e => tagged e || sR.x.abort.isSome) opening refuse fun sR => do
              reached.set true
              let runSt := if rs.isEmpty then sR else { sR with interactiveTty := false, x.jobStdin := if readsStdin rs then 2 else 0 }
              let (sAfter0, res) ← evalSCmdFuel f runSt inner stdinOpt suppressErrexit
              let sAfter := { (if assigns then sameVars s sAfter0 else sAfter0) with interactiveTty := sR.interactiveTty, x.jobStdin := sR.x.jobStdin }
              pure (setLastExit sAfter res.exitCode, res)
            pure (if ← reached.get then r else errexitEnds suppressErrexit (.simple [] [] []) r)
          finally
            redirRestore saved
            closeProcSubs psRef
        | .bg inner src =>
          if src.isEmpty then
            evalSCmdFuel f s inner stdinOpt suppressErrexit
          else
            let s ← ownProcess s
            try
              let s' ← launchJob (fun st c => evalJobFuel f st c suppressErrexit) s inner src
              pure (setLastExit s' 0, okRes)
            catch e =>
              pure (setLastExit s 254, errRes s!"leash: {e}" 254)
        | .ifC branches els =>
          evalIfPosixM (fun st c supp => do pure (errexitEnds supp c (← evalSCmdFuel f st c stdinOpt supp))) suppressErrexit els s "" "" branches
        | .forC var wordsOpt body => withProcSubs fun psRef => do
          let (sW, itemsRes) ←
            match wordsOpt with
            | none => pure (s, .ok s.posArgs)
            | some ws => expandGlobPattern (expandWordsFuel f s ws (some psRef))
          match itemsRes with
          | .error e =>
            pure (fault sW e)
          | .ok items =>
            if !items.isEmpty && isReadonly sW var then
              return ← emitRes (← leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] (arithFault sW s!"{var}: readonly variable"))
            let run := fun st c => do pure (errexitEnds suppressErrexit c (← evalSCmdFuel f st c stdinOpt suppressErrexit))
            if !s.x.place.on then evalForLoopM run var body sW "" "" 0 items
            else evalForLoopM (fun st c => do
              let (s1, r) ← runTrapCmd (fun st c => evalSCmdFuel f st c none true) "DEBUG" (arrive st s.x.place.line s.x.place.text st.x.place.now).1 okRes
              if r.shouldExit then pure (s1, r) else run s1 c) var body sW "" "" 0 items
        | .forArith initPs condPs stepPs body =>
          let (s1, initRes) ←
            if initPs.isEmpty then
              pure (s, Except.ok ())
            else
              let (s0, ir) ← expandPartsFlatFuel f s initPs none true
              match ir with
              | .error e => pure (s0, Except.error (tagExpansion e))
              | .ok raw =>
                match evalArithInt s0 raw with
                | .error (s', e) => pure (s', Except.error e)
                | .ok (s', _) => pure (s', Except.ok ())
          match initRes with
          | .error e => pure (arithFault s1 e)
          | .ok () => runLoop (forArithRound (fun st ps => do
              let st ← if s.x.place.on then
                  pure (← runTrapCmd (fun st c => evalSCmdFuel f st c none true) "DEBUG" (arrive st s.x.place.line s.x.place.text st.x.place.now).1 okRes).1
                else pure st
              let (st, r) ← expandPartsFlatFuel f st ps none true
              match r with
              | .ok raw =>
                let (st, raw) := getSpecialParam.rolled st raw
                pure (st, .ok raw)
              | .error e => pure (st, .error e)) (fun st c => do pure (errexitEnds suppressErrexit c (← evalSCmdFuel f st c stdinOpt suppressErrexit))) condPs stepPs body) { cur := s1 }
        | .whileC isUntil cond body =>
          runLoop (whileRound (fun st c supp => do pure (errexitEnds supp c (← evalSCmdFuel f st c stdinOpt supp))) isUntil suppressErrexit cond body) { cur := s }
        | .caseC word arms => withProcSubs fun psRef => do
          let (sW, wr) ← expandWordToStrFuel f s word (some psRef)
          match wr with
          | .error e => pure (fault sW e)
          | .ok target =>
            evalCaseArmsM (fun st w => do
              let (st, r) ← expandCondPatFuel f st w Leash.ShellGlob.escapeLit (some psRef) true
              pure (st, r.map fun t => if t.contains '\x00' then (t.takeWhile (· != '\x00')).toString else t)) (fun st c => do pure (errexitEnds suppressErrexit c (← evalSCmdFuel f st c stdinOpt suppressErrexit))) target sW arms
        | .funDef name src =>
          let s := if s.x.place.on then { s with x.place.bodies := (name, s.x.place.line, s.x.place.file) :: s.x.place.bodies.filter (·.1 != name) } else s
          pure (setLastExit (setFunc s name src) 0, okRes)
        | .arithC ps =>
          let r ← do
            let (cur, r) ← expandPartsFlatFuel f s ps none true
            match r with
            | .error e => pure (fault cur e)
            | .ok raw =>
              let cur ← if cur.x.shared && namesProcess raw then ownProcess cur else pure cur
              let (cur, raw) := getSpecialParam.rolled cur raw
              match evalArithInt cur raw with
              | .error (cur', e) => pure (arithFault cur' e)
              | .ok (cur', v) =>
                let code := Leash.ShellArith.arithExitCode v
                pure (setLastExit cur' code,
                      { ok := code == 0, exitCode := code, stdout := "", stderr := "" })
          leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] r
        | .timed posix body =>
          let t0 ← IO.monoNanosNow
          let (u0, k0) ← cpuMicros
          let (s1, res) ← evalSCmdFuel f s body stdinOpt suppressErrexit
          let t1 ← IO.monoNanosNow
          let (u1, k1) ← cpuMicros
          writeErr (encode (timeReport s1 posix ((t1 - t0) / 1000) (u1 - u0) (k1 - k0)))
          pure (s1, res)
        | .condC e =>
          let r ← do
            let (cur, r) ← withProcSubs fun psRef => evalCondExprFuel f s e (some psRef)
            match r with
            | .error err =>
              if err.startsWith "\x04" then pure (setLastExit cur 1, errRes err)
              else if tagged err || cur.x.abort.isSome then pure (fault cur err)
              else pure (setLastExit cur 2, errRes err 2)
            | .ok b =>
              let code : Int := if b then 0 else 1
              pure (setLastExit cur code,
                    { ok := b, exitCode := code, stdout := "", stderr := "" })
          leafPost (fun st c => evalSCmdFuel f st c none true) suppressErrexit [] r
        | .arrAssign name append elems =>
          if isReadonly s name then
            pure (fault s s!"{name}: readonly variable")
          else
            let (s1, er) ← withProcSubs fun psRef => assignArrayElems (fun st ps => expandPartsFlatFuel f st ps (some psRef)) (fun st ws => expandWordsFuel f st ws (some psRef)) s name append (isAssocName s name) elems
            match er with
            | .error e => pure (fault s1 e)
            | .ok () => pure (setLastExit s1 0, okRes)
        | .arrElemAssign name idxPs valW append =>
          if isReadonly s name then
            pure (fault s s!"{name}: readonly variable")
          else
            let (s0, vr) ← withProcSubs fun psRef => expandWordToStrFuel f s valW (some psRef) true
            let .ok val := vr | return fault s0 (match vr with | .error e => e | _ => "")
            if !isAssocName s0 name && idxPs matches [.lit "@"] | [.lit "*"] then return fault s0 s!"{name}: bad array subscript"
            let (s1, ir) ← expandPartsFlatFuel f s0 (assignTarget.subscript s0 name idxPs) none true
            match ir with
            | .error e => pure (fault s1 e)
            | .ok idxStr =>
              if let some m := getAssocArr s1 name then
                let fin := if append then (assocGet idxStr m).getD "" ++ val else val
                return (setLastExit (assignAssocElem s1 name idxStr (shaped s1 name fin)) 0, okRes)
              match evalArithInt s1 idxStr with
              | .error (s2, e) => pure (fault s2 (tagSubscript e))
              | .ok (s3, idx) =>
                  if (sparseResolveIdx (arrayBase s3 name) idx).isNone then return fault s3 s!"{name}[{idx}]: bad array subscript"
                  match (if append then appendedVal s3 (refName s3 name) ((getArrayElem s3 name idx).getD "") val else intVal s3 (refName s3 name) val) with
                  | .error (s4, e) => pure (fault s4 e)
                  | .ok (s4, finalVal) =>
                    match setArrayElem s4 name idx finalVal with
                    | none => pure (fault s4 s!"{name}[{idx}]: bad array subscript")
                    | some s5 => pure (setLastExit s5 0, okRes)
        | .declArr kw flags items =>
          let (fl, _) := splitDeclArgs flags
          let isR := fl.contains 'r' || kw == "readonly"
          let isX := fl.contains 'x' || kw == "export"
          let isA := fl.contains 'A'
          let isLocal := kw == "local"
          if isLocal && s.locals.isEmpty then
            pure (setLastExit s 1, errRes "local: can only be used in a function")
          else
            let mkLocal := !s.locals.isEmpty && (isLocal || !(fl.contains 'g' || kw == "readonly" || kw == "export"))
            let mut cur := s
            for (name, isApp, elemsOpt) in items do
              if mkLocal then
                cur := saveLocalAssocBinding (saveLocalArrayBinding (saveLocalBinding cur name) name) name
              cur := setAttrs cur name fl []
              match elemsOpt with
              | some elems =>
                if isReadonly cur name then
                  return (setLastExit cur 1, errRes s!"{kw}: {name}: readonly variable")
                let (cur1, er) ← withProcSubs fun psRef => assignArrayElems (fun st ps => expandPartsFlatFuel f st ps (some psRef)) (fun st ws => expandWordsFuel f st ws (some psRef)) cur name isApp (isA || isAssocName cur name) elems
                cur := cur1
                match er with
                | .error e => return (fault cur e)
                | .ok () => pure ()
              | none =>
                if isA then
                  if mkLocal || !isAssocName cur name then cur := setAssocArr cur name []
                else if (getArray cur name).isNone then
                  cur := setArraySparse cur name []
              if isR then cur := markReadonly cur name
              if isX then
                cur := exportShellVar cur name
            pure (setLastExit cur 0, okRes)
      : IO (ReplState × EvalResult))
    let done := if loops then (setExt done.1 ({ · with looping, loops := within }), done.2) else done
    let done := if done.1.x.calm != calm then (setExt done.1 ({ · with calm }), done.2) else done
    let polls := done.1.x.sigMask != 0 && (cmd matches .simple _ _ _ | .at _ _ _ | .subshell _ | .pipe _ _ | .arithC _ | .condC _)
    emitRes (enforceAbort (← if polls then settleSignals (fun st c => evalSCmdFuel f st c none true) s.lastExit done else pure done))

end

def captureSession (s : ReplState) (act : ReplState → IO (ReplState × EvalResult)) : IO (ReplState × EvalResult) := do
  let known := s.jobs.map (·.pid)
  let ((s', res), out, err, tails) ← capture s.x.tails do
    let (after, res) ← emitRes (← act { s with x.replies := !s.interactiveTty && !s.x.hooks })
    pure (← finishDrains known after, res)
  pure ({ s' with x.tails := tails, x.replies := s.x.replies }, { res with stdout := decode out ++ res.stdout, stderr := decode err ++ res.stderr })

def evalArgv (s : ReplState) (cmdEnv : List (String × String))
    (argv : List String) (stdinOpt : Option String) : IO (ReplState × EvalResult) :=
  captureSession s fun s => settleFault <$> evalArgvFuel defaultEvalFuel s cmdEnv argv stdinOpt

def evalSource (s : ReplState) (path : String) (args : List String)
    (stdinOpt : Option String) : IO (ReplState × EvalResult) :=
  captureSession s fun s => evalSourceFuel defaultEvalFuel s path args stdinOpt

def evalSCmd (s : ReplState) (cmd : SCmd) (stdinOpt : Option String) :
    IO (ReplState × EvalResult) :=
  evalSCmdFuel defaultEvalFuel s cmd stdinOpt

def evalInputBody (s : ReplState) (input : String) (forceReset : Bool := false)
    (recordHist : Bool := true) (keepAlive : Bool := false) : IO (ReplState × EvalResult) := do
  let base ← if forceReset then resetShell s else pure s
  let s0 := { base with x.abort := none, x.discard := false }
  let trimmed := input.trimAscii.toString
  if trimmed.isEmpty then
    return (s0, { ok := true, exitCode := 0, stdout := "", stderr := "", didReset := forceReset })
  match parseWriteHeredoc input with
  | some (path, content) =>
    let (s1, res) ← evalWrite s0 path content
    let s2 := setLastExit s1 res.exitCode
    return (if recordHist then pushHistory s2 trimmed else s2, { res with didReset := forceReset })
  | none =>
    match parseLines input with
    | .error e =>
      let res := errRes s!"parse error: {e.msg}" 2
      let s1 := setLastExit s0 res.exitCode
      return (if recordHist then pushHistory s1 trimmed else s1, { res with didReset := forceReset })
    | .ok cmds =>
      let (cur, res0) ← evalLines (fun st c => evalSCmd st c none) s0 cmds
      let res := if keepAlive && cur.x.abort.isSome && cur.x.killedBy == 0 then { res0 with shouldExit := false } else res0
      let didReset := forceReset || res.didReset
      let recorded :=
        if !recordHist || (didReset && trimmed == "reset") then cur
        else pushHistory cur trimmed
      pure (recorded, { res with didReset := didReset, flow := .none })

def evalInputStream (s : ReplState) (input : String) (forceReset : Bool := false)
    (recordHist : Bool := true) (keepAlive : Bool := false) : IO (ReplState × EvalResult) := do
  if s.x.session == .none then return ← emitRes (← evalInputBody s input forceReset recordHist keepAlive)
  let start := if (← takeSignal (signalBit 2)).isSome then setLastExit s 130 else s
  let (s', res) ← evalInputBody { start with x.session := if keepAlive then .prompt else s.x.session, x.line := input.trimAscii.toString, x.prompting := keepAlive } input forceReset recordHist keepAlive
  let _ ← takeSignal (signalBit 2)
  emitRes ({ s' with x.session := s.x.session }, res)

def leaveShell (r : ReplState × EvalResult) : IO (ReplState × EvalResult) :=
  runExitTrap (fun st c => evalSCmd st c none) r

def evalInputDirect (s : ReplState) (input : String) (forceReset : Bool := false)
    (recordHist : Bool := true) (keepAlive : Bool := false) : IO (ReplState × EvalResult) := do
  let nul ← openHigh "/dev/null" .read
  try
    withSavedFds [0] do
      if !s.interactiveTty then
        let _ ← Posix.dup2 nul 0
      evalInputStream s input forceReset recordHist keepAlive
  finally
    closeFd nul

def evalInput (s : ReplState) (input : String) (forceReset : Bool := false)
    (recordHist : Bool := true) (keepAlive : Bool := false) : IO (ReplState × EvalResult) :=
  captureSession s fun s => evalInputDirect s input forceReset recordHist keepAlive

def dropMask (s : ReplState) : Nat := if ((trapSignals s).lookup 15).isSome then 0 else signalBit 15

def settlePrompt (s : ReplState) : IO (ReplState × EvalResult) := do
  let some sig ← takeSignal (wakeMask s) | pure (s, okRes)
  match (trapSignals s).lookup sig with
  | some act =>
    let (s', res) ← evalInput s act false false true
    pure (setLastExit s' s.lastExit, res)
  | none =>
    if s.x.fatalMask.testBit (sig - 1) then
      let code := Int.ofNat (128 + sig)
      pure ({ s with x.killedBy := sig, x.prior := some s.lastExit },
        { ok := false, exitCode := code, stdout := "", stderr := "", shouldExit := true, flow := .exit code })
    else pure (s, okRes)

theorem runLoop_unfold (round : LoopSt → IO LoopStep) (st : LoopSt) :
    runLoop round st = (do
      match ← round st with
      | .inl next => runLoop round next
      | .inr done => pure done) := by
  rw [runLoop]

abbrev World := Void IO.RealWorld

theorem io_bind_ok {α β : Type} (x : IO α) (f : α → IO β) (a : α) (w w1 : World)
    (h : x w = .ok a w1) : (x >>= f) w = f a w1 := by
  change EST.bind x f w = _
  unfold EST.bind
  rw [h]

inductive LoopRuns (round : LoopSt → IO LoopStep) :
    LoopSt → World → Nat → LoopSt → World → Prop where
  | refl (st : LoopSt) (w : World) : LoopRuns round st w 0 st w
  | step {st mid last : LoopSt} {w w1 w2 : World} {n : Nat}
      (h : round st w = .ok (.inl mid) w1) (rest : LoopRuns round mid w1 n last w2) :
      LoopRuns round st w (n + 1) last w2

theorem runLoop_after_rounds (round : LoopSt → IO LoopStep) (st last : LoopSt)
    (w w2 : World) (n : Nat) (h : LoopRuns round st w n last w2) :
    runLoop round st w = runLoop round last w2 := by
  induction h with
  | refl => rfl
  | step hr _ ih =>
    rw [runLoop_unfold, io_bind_ok _ _ _ _ _ hr]
    exact ih

theorem runLoop_finishes (round : LoopSt → IO LoopStep) (st last : LoopSt)
    (w w2 w3 : World) (n : Nat) (res : ReplState × EvalResult)
    (h : LoopRuns round st w n last w2) (hd : round last w2 = .ok (.inr res) w3) :
    runLoop round st w = .ok res w3 := by
  rw [runLoop_after_rounds round st last w w2 n h, runLoop_unfold,
    io_bind_ok _ _ _ _ _ hd]
  rfl

theorem enforceAbort_nonzero (r : ReplState × EvalResult) (c : Int) (h : r.1.x.abort = some c) :
    (enforceAbort r).2.exitCode = c ∧ (enforceAbort r).2.shouldExit = true := by
  simp [enforceAbort, h]

theorem fuel_zero_terminates (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (s : ReplState) (c : SCmd) (stdinOpt : Option String) :
    evalControlCore step 0 s c stdinOpt = (setLastExit s 1, errRes "evaluation limit exceeded") := by
  rfl

theorem evalControl_deterministic (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (fuel : Nat) (s : ReplState) (c : SCmd) (stdinOpt : Option String) :
    evalControlCore step fuel s c stdinOpt = evalControlCore step fuel s c stdinOpt := by
  rfl

theorem evalControl_group_eq (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s : ReplState) (body : SCmd) (stdinOpt : Option String) :
    evalControlCore step (f + 1) s (.group body) stdinOpt = evalControlCore step f s body stdinOpt := by
  rfl

theorem evalControl_bg_eq (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s : ReplState) (body : SCmd) (stdinOpt : Option String) :
    evalControlCore step (f + 1) s (.bg body) stdinOpt = evalControlCore step f s body stdinOpt := by
  rfl

theorem evalSeq_nil (evalOne : ReplState → SCmd → Id (ReplState × EvalResult)) (s : ReplState) :
    evalSeqM (m := Id) evalOne s [] = (s, okRes) := by
  rfl

theorem evalSeq_singleton (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s : ReplState) (c : SCmd) :
    evalSeqM (m := Id) evalOne s [c] = evalOne s c := by
  rfl

theorem flow_bne_none_false : (Flow.none != Flow.none) = false := rfl

theorem evalSeq_two (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hf : r1.flow = .none) (h2 : evalOne s1 b = (s2, r2)) :
    evalSeqM (m := Id) evalOne s [a, b] = (s2, mergeResult r1 r2) ∧
    (evalSeqM (m := Id) evalOne s [a, b]).2.exitCode = r2.exitCode := by
  simp [evalSeqM, h1, hf, h2, mergeResult, bind, pure, flow_bne_none_false]

theorem evalSeq_flow_short_circuits (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 : ReplState) (r1 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hf : r1.flow ≠ .none) :
    evalSeqM (m := Id) evalOne s [a, b] = (s1, r1) := by
  have hne : (r1.flow != .none) = true := by
    cases h : r1.flow <;> simp_all [bne, BEq.beq]
    all_goals rfl
  simp [evalSeqM, h1, hne, bind, pure]

theorem evalAnd_nonzero_short_circuits (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 : ReplState) (r1 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hne : r1.exitCode ≠ 0) :
    evalAndOrM (m := Id) evalOne s a [(true, b)] = (s1, r1) := by
  unfold evalAndOrM evalAndOrTailM
  simp only [h1, bind, pure]
  by_cases hstop : (r1.flow != .none || r1.shouldExit) = true
  · simp [hstop]
  · simp [hstop, hne, evalAndOrTailM, pure]

theorem evalAnd_zero_runs_rhs (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hz : r1.exitCode = 0)
    (hf : r1.flow = .none) (he : r1.shouldExit = false)
    (h2 : evalOne s1 b = (s2, r2)) :
    evalAndOrM (m := Id) evalOne s a [(true, b)] = (s2, mergeResult r1 r2) ∧
    (evalAndOrM (m := Id) evalOne s a [(true, b)]).2.exitCode = r2.exitCode := by
  simp [evalAndOrM, evalAndOrTailM, h1, hz, hf, he, h2, mergeResult, bind, pure, flow_bne_none_false]

theorem evalOr_zero_short_circuits (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 : ReplState) (r1 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hz : r1.exitCode = 0) :
    evalAndOrM (m := Id) evalOne s a [(false, b)] = (s1, r1) := by
  unfold evalAndOrM evalAndOrTailM
  simp only [h1, bind, pure]
  by_cases hstop : (r1.flow != .none || r1.shouldExit) = true
  · simp [hstop]
  · simp [hstop, hz, evalAndOrTailM, pure]

theorem evalOr_nonzero_runs_rhs (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd)
    (h1 : evalOne s a = (s1, r1)) (hne : r1.exitCode ≠ 0)
    (hf : r1.flow = .none) (he : r1.shouldExit = false)
    (h2 : evalOne s1 b = (s2, r2)) :
    evalAndOrM (m := Id) evalOne s a [(false, b)] = (s2, mergeResult r1 r2) ∧
    (evalAndOrM (m := Id) evalOne s a [(false, b)]).2.exitCode = r2.exitCode := by
  simp [evalAndOrM, evalAndOrTailM, h1, hne, hf, he, h2, mergeResult, bind, pure, flow_bne_none_false]

theorem evalControl_seq_two (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd) (inp : Option String)
    (h1 : evalControlCore step f s a inp = (s1, r1)) (hf : r1.flow = .none)
    (h2 : evalControlCore step f s1 b inp = (s2, r2)) :
    evalControlCore step (f + 1) s (.seq [a, b]) inp = (s2, mergeResult r1 r2) :=
  (evalSeq_two (fun st c => evalControlCore step f st c inp) s s1 s2 r1 r2 a b h1 hf h2).1

theorem evalControl_and_short_circuits (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s s1 : ReplState) (r1 : EvalResult) (a b : SCmd) (inp : Option String)
    (h1 : evalControlCore step f s a inp = (s1, r1)) (hne : r1.exitCode ≠ 0) :
    evalControlCore step (f + 1) s (.andOr a [(true, b)]) inp = (s1, r1) :=
  evalAnd_nonzero_short_circuits (fun st c => evalControlCore step f st c inp) s s1 r1 a b h1 hne

theorem evalControl_and_zero_runs (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd) (inp : Option String)
    (h1 : evalControlCore step f s a inp = (s1, r1)) (hz : r1.exitCode = 0)
    (hf : r1.flow = .none) (he : r1.shouldExit = false)
    (h2 : evalControlCore step f s1 b inp = (s2, r2)) :
    evalControlCore step (f + 1) s (.andOr a [(true, b)]) inp = (s2, mergeResult r1 r2) :=
  (evalAnd_zero_runs_rhs (fun st c => evalControlCore step f st c inp) s s1 s2 r1 r2 a b h1 hz hf he h2).1

theorem evalControl_or_short_circuits (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s s1 : ReplState) (r1 : EvalResult) (a b : SCmd) (inp : Option String)
    (h1 : evalControlCore step f s a inp = (s1, r1)) (hz : r1.exitCode = 0) :
    evalControlCore step (f + 1) s (.andOr a [(false, b)]) inp = (s1, r1) :=
  evalOr_zero_short_circuits (fun st c => evalControlCore step f st c inp) s s1 r1 a b h1 hz

theorem evalControl_or_nonzero_runs (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (s s1 s2 : ReplState) (r1 r2 : EvalResult) (a b : SCmd) (inp : Option String)
    (h1 : evalControlCore step f s a inp = (s1, r1)) (hne : r1.exitCode ≠ 0)
    (hf : r1.flow = .none) (he : r1.shouldExit = false)
    (h2 : evalControlCore step f s1 b inp = (s2, r2)) :
    evalControlCore step (f + 1) s (.andOr a [(false, b)]) inp = (s2, mergeResult r1 r2) :=
  (evalOr_nonzero_runs_rhs (fun st c => evalControlCore step f st c inp) s s1 s2 r1 r2 a b h1 hne hf he h2).1

theorem applyNeg_false (s : ReplState) (res : EvalResult) :
    applyNeg false s res = (s, res) := by
  rfl

theorem applyNeg_true_zero (s : ReplState) (res : EvalResult) (h : res.exitCode = 0) :
    applyNeg true s res = (setLastExit s 1, { res with ok := false, exitCode := 1 }) := by
  simp [applyNeg, h]

theorem applyNeg_true_nonzero (s : ReplState) (res : EvalResult) (h : res.exitCode ≠ 0) :
    applyNeg true s res = (setLastExit s 0, { res with ok := true, exitCode := 0 }) := by
  simp [applyNeg, h]

theorem applyNeg_exit_double (s : ReplState) (res : EvalResult) :
    (applyNeg true (applyNeg true s res).1 (applyNeg true s res).2).2.exitCode =
      if res.exitCode == 0 then 0 else 1 := by
  by_cases h : res.exitCode = 0 <;> simp [applyNeg, h]

theorem evalPipeline_empty (evalStage : SCmd → Option String → Id (ReplState × EvalResult))
    (neg : Bool) (s : ReplState) (inp : Option String) :
    evalPipelineM (m := Id) evalStage neg s inp [] = applyNeg neg s okRes := by
  rfl

theorem evalPipeline_single (evalStage : SCmd → Option String → Id (ReplState × EvalResult))
    (neg : Bool) (s : ReplState) (inp : Option String) (c : SCmd) :
    evalPipelineM (m := Id) evalStage neg s inp [c] =
      applyNeg neg (evalStage c inp).1 (evalStage c inp).2 := by
  rfl

theorem evalPipeline_two (evalStage : SCmd → Option String → Id (ReplState × EvalResult))
    (s s1 s2 : ReplState) (r1 r2 : EvalResult) (inp : Option String) (c1 c2 : SCmd)
    (h1 : evalStage c1 inp = (s1, r1)) (h2 : evalStage c2 (some r1.stdout) = (s2, r2)) :
    evalPipelineM (m := Id) evalStage false s inp [c1, c2] =
      (setLastExit s r2.exitCode, { r2 with stderr := r1.stderr ++ r2.stderr, flow := .none }) := by
  simp [evalPipelineM, evalPipeStagesM, applyNeg, h1, h2, bind, pure]

theorem evalPipeStages_preserves_outer_state
    (evalStage : SCmd → Option String → Id (ReplState × EvalResult))
    (s : ReplState) (curIn : Option String) (errAcc : String) (lastRes : EvalResult)
    (stages : List SCmd) :
    let st := (evalPipeStagesM (m := Id) evalStage s curIn errAcc lastRes stages).1
    st.cwd = s.cwd ∧ st.vars = s.vars ∧ st.env = s.env ∧
    st.funcs = s.funcs ∧ st.sandboxRoot = s.sandboxRoot := by
  induction stages generalizing curIn errAcc lastRes with
  | nil => simp [evalPipeStagesM, setLastExit, pure]
  | cons hd tl ih =>
    simp only [evalPipeStagesM, bind]
    exact ih (some (evalStage hd curIn).2.stdout) (errAcc ++ (evalStage hd curIn).2.stderr) (evalStage hd curIn).2

theorem evalPipeStages_last_exit
    (evalStage : SCmd → Option String → Id (ReplState × EvalResult))
    (s : ReplState) (curIn : Option String) (errAcc : String) (lastRes : EvalResult)
    (stages : List SCmd) :
    let res := evalPipeStagesM (m := Id) evalStage s curIn errAcc lastRes stages
    res.1.lastExit = res.2.exitCode := by
  induction stages generalizing curIn errAcc lastRes with
  | nil => simp [evalPipeStagesM, setLastExit, pure]
  | cons hd tl ih =>
    simp only [evalPipeStagesM, bind]
    exact ih (some (evalStage hd curIn).2.stdout) (errAcc ++ (evalStage hd curIn).2.stderr) (evalStage hd curIn).2

theorem finishCmdSub_exit (outer : ReplState) (res : EvalResult) :
    (finishCmdSub outer res).2 = setLastExit outer res.exitCode := by
  rfl

theorem finishCmdSub_stdout (outer : ReplState) (res : EvalResult) :
    (finishCmdSub outer res).1 = trimTrailingNewlines res.stdout := by
  rfl

theorem dropWhile_nl_idempotent (cs : List Char) :
    (cs.dropWhile (· == '\n')).dropWhile (· == '\n') = cs.dropWhile (· == '\n') := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases h : (c == '\n') = true
    · simp [List.dropWhile, h, ih]
    · simp [List.dropWhile, h]

theorem trimTrailingNewlines_idempotent (s : String) :
    trimTrailingNewlines (trimTrailingNewlines s) = trimTrailingNewlines s := by
  unfold trimTrailingNewlines
  simp [String.toList_ofList, dropWhile_nl_idempotent]

theorem assignOnlyExit_no_cmdSub (lastExit : Int) :
    assignOnlyExit false lastExit = 0 := by
  rfl

theorem assignOnlyExit_with_cmdSub (lastExit : Int) :
    assignOnlyExit true lastExit = lastExit := by
  rfl

theorem assignShellVar_updates_var (s : ReplState) (k v : String) :
    getShellVar (assignShellVar s k v) k = some v := by
  have hr : refName (assignShellVar s k v) k = refName s k := by
    have hn : (assignShellVar s k v).x.namerefs = s.x.namerefs := by
      unfold assignShellVar assignShellVarRaw
      split
      · rfl
      · split <;> rfl
    simp only [refName, hn]
  unfold getShellVar
  rw [hr]
  unfold assignShellVar assignShellVarRaw getShellVarRaw
  cases lookupAssoc (refName s k) s.env with
  | some _ =>
    simp [lookupAssoc_unsetAssoc_self, lookupAssoc_setAssoc_self]
  | none =>
    cases (s.x.allexport || s.x.toExport.contains (refName s k)) <;>
      simp [lookupAssoc_unsetAssoc_self, lookupAssoc_setAssoc_self]

theorem evalSubshell_preserves_outer (evalOne : ReplState → SCmd → Id (ReplState × EvalResult))
    (outer : ReplState) (body : SCmd) :
    let (s', r') := evalSubshellM (m := Id) evalOne outer body
    s'.cwd = outer.cwd ∧ s'.vars = outer.vars ∧ s'.env = outer.env ∧
    s'.funcs = outer.funcs ∧ s'.posArgs = outer.posArgs ∧ s'.sandboxRoot = outer.sandboxRoot ∧
    s'.locals = outer.locals ∧ r'.flow = .none ∧ r'.shouldExit = false ∧
    s'.lastExit = (evalOne { outer with locals := [] } body).1.lastExit ∧
    r'.exitCode = (evalOne { outer with locals := [] } body).2.exitCode := by
  unfold evalSubshellM
  cases h : evalOne { outer with locals := [] } body with
  | mk subAfter res =>
    simp [h, finishSubshell, keepAbort, setLastExit, bind, pure]

theorem evalControl_subshell_preserves_outer
    (step : ReplState → SCmd → Option String → ReplState × EvalResult)
    (f : Nat) (outer : ReplState) (body : SCmd) (inp : Option String) :
    let (s', r') := evalControlCore step (f + 1) outer (.subshell body) inp
    s'.cwd = outer.cwd ∧ s'.vars = outer.vars ∧ s'.env = outer.env ∧
    s'.sandboxRoot = outer.sandboxRoot ∧ r'.flow = .none ∧ r'.shouldExit = false := by
  have h := evalSubshell_preserves_outer (fun st c => evalControlCore step f st c inp) outer body
  simp only [evalControlCore]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem partHasCmdSub_cmdSub (src : String) :
    partHasCmdSub (.cmdSub src) = true := by
  rfl

theorem partHasCmdSub_lit (t : String) :
    partHasCmdSub (.lit t) = false := by
  rfl

theorem partHasCmdSub_sq (t : String) :
    partHasCmdSub (.sq t) = false := by
  rfl

theorem partHasCmdSub_tilde (u : String) :
    partHasCmdSub (.tilde u) = false := by
  rfl

theorem partsHaveCmdSub_iff (ps : List SPart) :
    partsHaveCmdSub ps = true ↔ ∃ p ∈ ps, partHasCmdSub p = true := by
  induction ps with
  | nil => simp [partsHaveCmdSub]
  | cons p rest ih =>
    simp [partsHaveCmdSub, Bool.or_eq_true, ih]

theorem wordHasCmdSub_iff (w : SWord) :
    wordHasCmdSub w = true ↔ ∃ p ∈ w, partHasCmdSub p = true :=
  partsHaveCmdSub_iff w

theorem splitIfs_empty_ifs_empty (edge : WordEdge) :
    splitIfs "" edge "" = ([], "", edge) := by
  simp [splitIfs]

theorem splitIfs_empty_ifs_nonempty (edge : WordEdge) (s : String) (h : s.isEmpty = false) :
    splitIfs "" edge s = ([], s, .inside) := by
  simp [splitIfs, h]

theorem splitIfsChars_nil (isSep isWsSep : Char → Bool) (edge : WordEdge) :
    splitIfsChars isSep isWsSep [] [] edge [] = ([], "", edge) := by
  rfl

theorem splitIfsChars_ws_collapse :
    splitIfsChars (fun c => c == ' ') (fun c => c == ' ')
      [' ', ' ', 'a', ' ', ' ', 'b', ' '] [] .fresh [] = (["a", "b"], "", .blank) := by
  rfl

theorem splitIfsChars_nonws_empty_fields :
    splitIfsChars (fun c => c == ':') (fun _ => false)
      ['a', ':', ':', 'b'] [] .fresh [] = (["a", ""], "b", .inside) := by
  rfl

theorem pipeExitCode_false (codes : List Int) (lastCode : Int) :
    pipeExitCode false codes lastCode = lastCode := by
  simp [pipeExitCode]

theorem pipeExitCode_all_zero (lastCode : Int) :
    pipeExitCode true [0, 0, 0] lastCode = 0 := by
  simp [pipeExitCode]

theorem pipeExitCode_rightmost_nonzero :
    pipeExitCode true [1, 7, 0] 0 = 7 := by
  decide

theorem pipeExitCode_nil_zero (lastCode : Int) :
    pipeExitCode true [] lastCode = 0 := by
  simp [pipeExitCode]

theorem isNounsetExempt_special :
    isNounsetExempt "?" = true ∧ isNounsetExempt "#" = true ∧
    isNounsetExempt "@" = true ∧ isNounsetExempt "FOO" = false := by
  decide

theorem opAllowsUnset_defaults :
    opAllowsUnset ":-" = true ∧ opAllowsUnset "-" = true ∧
    opAllowsUnset ":=" = true ∧ opAllowsUnset "" = false := by
  decide

theorem parseSetArgs_dashdash (s : ReplState) (xs : List String) :
    parseSetArgs s ("--" :: xs) = .ok ({ s with posArgs := xs }, some xs) := rfl

theorem parseSetArgs_pipefail_on (s : ReplState) :
    parseSetArgs s ["-o", "pipefail"] = .ok ({ s with pipefail := true }, none) := rfl

theorem parseSetArgs_pipefail_off (s : ReplState) :
    parseSetArgs s ["+o", "pipefail"] = .ok ({ s with pipefail := false }, none) := rfl

theorem parseSetArgs_bundled_eu (s : ReplState) :
    parseSetArgs s ["-eu"] = .ok ({ s with errexit := true, nounset := true }, none) := by
  simp [parseSetArgs, applyOptChars, setOptChar]

theorem parseKillSig_TERM : parseKillSig "-TERM" = some ("TERM", 15) := by decide

theorem parseKillSig_KILL : parseKillSig "-KILL" = some ("KILL", 9) := by decide

theorem parseKillSig_9 : parseKillSig "-9" = some ("KILL", 9) := by decide

theorem formatPosixTime_zero : formatPosixTime 0 100 = "0m0.000s" := by decide

theorem formatPosixTime_125 : formatPosixTime 125 100 = "0m1.250s" := by decide

theorem getoptsStep_end_of_args :
    getoptsStep "ab:" ["-a"] 2 0 = .done 2 := by decide

theorem getoptsStep_double_dash :
    getoptsStep "ab:" ["--", "-a"] 1 0 = .done 2 := by decide

theorem getoptsStep_opt_no_arg :
    getoptsStep "ab:" ["-a", "-b", "val"] 1 0 = .ok "a" none 2 0 := by decide

theorem getoptsStep_opt_with_next_arg :
    getoptsStep "ab:" ["-a", "-b", "val"] 2 0 = .ok "b" (some "val") 4 0 := by decide

theorem getoptsStep_silent_unknown :
    getoptsStep ":ab:" ["-z"] 1 0 = .err "?" (some "z") "" 2 0 := by decide

theorem lookupExtraFd_prefers_extra (fd : Nat) (p1 p2 : String) (app : Bool) :
    lookupExtraFd [(fd, p1, app)] [(fd, p2)] fd = some (p1, app) := by
  simp [lookupExtraFd]

theorem lookupNatAssoc_unsetNatAssoc_self (fd : Nat) (xs : List (Nat × String)) :
    lookupNatAssoc fd (unsetNatAssoc fd xs) = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    unfold unsetNatAssoc
    by_cases h : (fd == k) = true
    · simp [h, ih]
    · simp [h, lookupNatAssoc, ih]

theorem persistRedirsFds_close_removes (s : ReplState) (fd : Nat) :
    lookupFdPath (persistRedirsFds s { closedFds := [fd] }) fd = none := by
  simp [persistRedirsFds, lookupFdPath, closeFdPath, lookupNatAssoc_unsetNatAssoc_self]

theorem formatJobLine_running (j : JobEntry) (h : j.status = .running) :
    formatJobLine j = "[" ++ toString j.id ++ "]+  Running                 " ++ j.cmd ++ " &" := by
  have pad : "Running".pushn ' ' (24 - "Running".length) = "Running                 " := by decide
  simp only [formatJobLine, jobStatusText, h, pad]
  simp [String.append_assoc]

theorem parseCommandFlags_v :
    parseCommandFlags ["-v", "echo"] = (true, false, false, ["echo"]) := rfl

theorem parseCommandFlags_pv :
    parseCommandFlags ["-p", "-v", "ls"] = (true, false, true, ["ls"]) := rfl


theorem shouldInheritTty_false_when_not_interactive (stdinOpt : Option String) (cmd : String) :
    shouldInheritTty false stdinOpt cmd = false := by
  simp [shouldInheritTty]

theorem shouldInheritTty_false_when_stdin (data : String) (cmd : String) :
    shouldInheritTty true (some data) cmd = false := by
  simp [shouldInheritTty]

theorem shouldInheritTty_false_for_ls :
    shouldInheritTty true none "ls" = false := by
  decide

theorem shouldInheritTty_true_for_nvim :
    shouldInheritTty true none "nvim" = true := by
  decide


theorem isPlainLiteralRegex_plain : isPlainLiteralRegex "hello_world" = true := by decide

theorem isPlainLiteralRegex_meta_dot : isPlainLiteralRegex "a.b" = false := by decide

theorem isPlainLiteralRegex_meta_star : isPlainLiteralRegex "a*" = false := by decide

theorem escapeRegexLit_plain : escapeRegexLit "abc" = "abc" := by decide

theorem escapeRegexLit_meta : escapeRegexLit "a.b*c" = "a\\.b\\*c" := by decide

theorem sliceList_mid : sliceList 1 (some 2) ["a", "b", "c", "d"] = ["b", "c"] := by decide

theorem sliceList_neg_off : sliceList (-2) none ["a", "b", "c", "d"] = ["c", "d"] := by decide

theorem evalDeclareFlags_airx :
    evalDeclareFlags ['a', 'i', 'r', 'x'] = (true, true, true, true, false, []) := by decide

theorem evalDeclareFlags_p :
    evalDeclareFlags ['p'] = (false, false, false, false, true, []) := by decide

theorem evalDeclareFlags_nil :
    evalDeclareFlags [] = (false, false, false, false, false, []) := by decide

theorem parseDeclArgs_nil :
    parseDeclArgs [] = (false, false, false, false, false, []) := rfl

theorem parseLineCountFlags_nil :
    parseLineCountFlags [] = some (10, none) := rfl

theorem sliceList_empty (off : Int) (lenOpt : Option Int) :
    sliceList off lenOpt [] = [] := by
  unfold sliceList
  cases lenOpt <;> simp

theorem countWords_basic : countWords "one  two\tthree\nfour\n" = 4 := by decide

theorem evalShoptArgs_nullglob_on (s : ReplState) :
    (evalShoptArgs s ["-s", "nullglob"]).1.nullglob = true := by
  simp [evalShoptArgs, setShopt, evalShoptArgs.goSet]

theorem evalShoptArgs_nullglob_off (s : ReplState) :
    (evalShoptArgs s ["-u", "nullglob"]).1.nullglob = false := by
  simp [evalShoptArgs, setShopt, evalShoptArgs.goUnset]

theorem evalShoptArgs_dotglob_on (s : ReplState) :
    (evalShoptArgs s ["-s", "dotglob"]).1.dotglob = true := by
  simp [evalShoptArgs, setShopt, evalShoptArgs.goSet]


end Leash.Eval
