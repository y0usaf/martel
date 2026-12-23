import Cleanker.Repo
import Cleanker.Tests
import Cleanker.Clean
import Cleanker.Arr
import Cleanker.Kernel
import Cleanker.Sweep

namespace Cleanker.Main

open Cleanker.Policy Cleanker.Sys Cleanker.Repo Cleanker.Scan

abbrev Change := String × String × Nat

def langFiles (repo : String) (files : List String) (exclude : List String) : Array (String × List String) :=
  let out := files.foldl (fun (out : Array (String × List String)) rel =>
    if inSkip rel || (!exclude.isEmpty && ignored exclude rel) then out
    else match langOf rel with
      | none => out
      | some l =>
        let full := joinPath repo rel
        match out.findIdx? (·.1 == l) with
        | some i => Arr.amodify out i (fun (k, v) => (k, full :: v))
        | none => out.push (l, [full])) #[]
  Arr.amap (fun (k, v) => (k, v.reverse)) out

inductive Look where
  | found (path : String)
  | nowhere
  | noTest

def lookIn (name : String) : List String → IO Look
  | [] => return .nowhere
  | d :: rest => do
    if d.isEmpty then lookIn name rest else
      let c := joinPath d name
      if ← isFile c then
        let rc := (← runB "test" #["-x", c]).1
        if rc = 0 then return .found c else if rc = 127 ∨ rc = 255 then return .noTest else lookIn name rest
      else lookIn name rest

theorem lookIn_believes_test (name d : String) (rest : List String) (s a b : Save.Moment) (rc : UInt32) (out : ByteArray) (some_ : d.isEmpty = false)
    (file : isFile (joinPath d name) s = .ok true a) (said : runB "test" #["-x", joinPath d name] none none a = .ok (rc, out) b) :
    (rc = 0 → lookIn name (d :: rest) s = .ok (.found (joinPath d name)) b) ∧ (rc = 127 ∨ rc = 255 → lookIn name (d :: rest) s = .ok .noTest b) ∧
      (rc ≠ 0 → ¬ (rc = 127 ∨ rc = 255) → lookIn name (d :: rest) s = lookIn name rest b) := by
  have start : lookIn name (d :: rest) s = (if rc = 0 then pure (.found (joinPath d name)) else if rc = 127 ∨ rc = 255 then pure .noTest else lookIn name rest : IO Look) b := by
    rw [lookIn, ite_eq_right (by simp [some_])]
    exact (Kernel.bind_ok file).trans (by rw [ite_eq_left rfl]; exact Kernel.bind_ok said)
  rw [start]
  refine ⟨fun yes => by rw [ite_eq_left yes]; rfl, fun gone => ?_, fun no here => by rw [ite_eq_right no, ite_eq_right here]⟩
  rw [ite_eq_right (by rcases gone with rfl | rfl <;> decide), ite_eq_left gone]
  rfl

def fetch (name attr : String) : IO (Option String) := do
  let bins := "/tmp/cleanker/bins"
  try IO.FS.createDirAll bins catch _ => pure ()
  let cache := joinPath bins name
  let findBin (root : String) : IO (Option String) := do
    let c1 := joinPath (joinPath root "bin") name
    if ← exists' c1 then return some c1
    let c2 := joinPath root name
    if ← exists' c2 then return some c2
    return none
  if let some d ← readBytes cache then
    if let some c ← findBin (strip (utf8 d)) then return some c
  let (rc, out) ← run "nix" #["build", "--no-link", "--print-out-paths", attr]
  if rc != 0 then return none
  let root := strip out
  let _ ← writeBytes cache root.toUTF8
  findBin root

def noTestLine (name : String) : String := "cleanker: the test command is not on PATH, so " ++ name ++ " cannot be looked for"

def tool (name attr : String) : IO (Option String) := do
  match ← lookIn name (splitOn ':' ((← IO.getEnv "PATH").getD "")) with
  | .found c => return some c
  | .nowhere => fetch name attr
  | .noTest => do
    eprint (noTestLine name)
    return some "test"

theorem tool_names_a_missing_test (name attr : String) (s a b : Save.Moment) (path : Option String) (l : Look)
    (env : (IO.getEnv "PATH" : BaseIO (Option String)) s = .mk path a) (looked : lookIn name (splitOn ':' (path.getD "")) a = .ok l b) :
    match l with
    | .found c => tool name attr s = .ok (some c) b
    | .nowhere => tool name attr s = fetch name attr b
    | .noTest => ∀ e, eprint (noTestLine name) b = .ok () e → tool name attr s = .ok (some "test") e := by
  have start := (Kernel.bind_ok (f := fun path => lookIn name (splitOn ':' (path.getD "")) >>= fun l => match l with
    | .found c => pure (some c)
    | .nowhere => fetch name attr
    | .noTest => do
      eprint (noTestLine name)
      pure (some "test")) (Kernel.lift_ok env)).trans (Kernel.bind_ok looked)
  cases l with
  | found c => exact start
  | nowhere => exact start
  | noTest => exact fun _ told => start.trans (Kernel.bind_ok told)

def fmtCmd (lang path : String) : IO (Option (String × Array String)) := do
  let spec : Option (String × Array String) := match lang with
    | "Rust" => some ("rustfmt", #["--edition", "2021", path])
    | "TypeScript" | "Tsx" | "JavaScript" => some ("biome", #["format", "--write", path])
    | "Nix" => some ("nixfmt", #[path])
    | "Python" => some ("ruff", #["format", "--quiet", path])
    | _ => none
  match spec with
  | none => return none
  | some (bin, args) => return (← tool bin ("nixpkgs#" ++ bin)).map (·, args)

structure Opts where
  dry : Bool := false
  fmt : Bool := false
  force : Bool := false
  only : List String := []
  stripTests : Bool := false

def dropFile (desk : Option Kernel.Desk) (path : String) : IO Bool := do
  if desk.isNone then return true
  if ← removeFile path then return true
  eprint (Save.shown ("could not delete " ++ path))
  return false

theorem dropFile_without_a_desk_deletes_nothing (desk : Option Kernel.Desk) (path : String) (s : Cleanker.Save.Moment) :
    ∀ b e, dropFile desk path s = .ok b e ↔ dropFile desk path s = .ok b e ∧ (desk.isNone = true → b = true) := by
  have main : ∀ b e, dropFile desk path s = .ok b e → (desk.isNone = true → b = true) := by
    intro b e h none_
    unfold dropFile at h
    rw [ite_eq_left none_] at h
    rw [Kernel.pure_ok] at h
    cases h
    rfl
  intro b e
  exact ⟨fun h => ⟨h, main b e h⟩, fun h => h.1⟩

theorem dropFile_says_deleted_only_if_removed (desk : Option Kernel.Desk) (path : String) (s : Cleanker.Save.Moment) :
    ∀ b e, dropFile desk path s = .ok b e ↔ dropFile desk path s = .ok b e ∧
      (b = true → desk.isNone = true ∨ ∃ m n, removeFile path m = .ok true n) := by
  have main : ∀ b e, dropFile desk path s = .ok b e → (b = true → desk.isNone = true ∨ ∃ m n, removeFile path m = .ok true n) := by
    intro b e h yes
    unfold dropFile at h
    by_cases none_ : desk.isNone = true
    · exact Or.inl none_
    · rw [ite_eq_right none_] at h
      obtain ⟨r, m, g, did⟩ := Kernel.ok_bind h
      cases r with
      | true => exact Or.inr ⟨s, m, g⟩
      | false =>
        obtain ⟨u, n, _, did⟩ := Kernel.ok_bind did
        cases u
        rw [Kernel.pure_ok] at did
        cases did
        cases yes
  intro b e
  exact ⟨fun h => ⟨h, main b e h⟩, fun h => h.1⟩

def apply (repo : String) (o : Opts) (desk : Option Kernel.Desk) (code0 : UInt32) : IO (Array Change × UInt32) := do
  let mut changes : Array Change := #[]
  let mut code := code0
  let cfg ← gitConfig repo
  if !o.force then
    let reason ← policyReason repo cfg
    if startsWith reason "explicit off" then return (#[("", "skip-explicit-off", 0)], code)
    if reason.isEmpty then return (#[("", "skip-not-enrolled", 0)], code)
  let files ← tracked repo
  let exclude ← ignorePatterns repo none (some files)
  let tests := o.stripTests || truthy (setting cfg "cleanker.strip-tests")
  let mut onlyAbs : List String := []
  for x in o.only do onlyAbs := (← absPath x) :: onlyAbs
  let plan ← if tests then Tests.planTests repo files exclude onlyAbs else pure {}
  let doomed := plan.deletes.map (joinPath repo)
  let hold := plan.keeps.filterMap (fun (p, k) =>
    if startsWith k "keep-e2e" || startsWith k "keep-unknown" || startsWith k "keep-ref:" then some p else none)
  let mut lf := langFiles repo files exclude
  if !o.only.isEmpty then
    lf := (Arr.amap (fun (k, v) => (k, v.filter (onlyAbs.contains ·))) lf).filter (!·.2.isEmpty)
  let mut edited : Array (Clean.Edit o.dry) := #[]
  let mut todo : Array Save.Edit := #[]
  let mut wiredOnly : List String := []
  let mut rejects : Array Change := #[]
  let trim := fun c => (Tests.cargoTrim (utf8 c) plan.deletes).1.toUTF8
  for (lang, fs) in lf do
    let hot := Read.hotTable (specOf lang)
    for f in fs do
      if doomed.contains f || !(← isFile f) then continue
      if desk.isSome then
        if edited.back?.any (·.path == f) then continue
        if ← isLink f then changes := changes.push (f, "skip-symlink", 0); continue
      let some d ← readBytes f | continue
      let wired := plan.edits.any (·.1 == f)
      let alter : Option (ByteArray → ByteArray) :=
        if wired then some trim
        else if tests && !hold.contains f then some fun c => (Tests.stripTestBlocks (relPath f repo) (utf8 c) plan.fmap).toUTF8
        else if tests then some id else none
      match Clean.judge lang hot o.dry alter d with
      | ⟨.same, _⟩ => continue
      | ⟨.badText, _⟩ => changes := changes.push (f, "skip-encoding", 0)
      | ⟨.risky n, _⟩ => rejects := rejects.push (f, "REJECT_SYNTAX", n)
      | ⟨.write new n, ok⟩ =>
        if !o.dry then
          let some s := (Kernel.editOf f d new).1 | throw (.userError ("not a file name: " ++ f))
          todo := todo.push s
        edited := edited.push { lang, path := f, old := d, new, found := n, alter, fair := ok }
        if wired then
          if !(Clean.judge lang hot o.dry none d).1 matches .write .. then wiredOnly := f :: wiredOnly
  if o.dry then
    for e in edited do if !wiredOnly.contains e.path then changes := changes.push (e.path, "strip", e.found)
  else
    for (f, _) in plan.edits do
      if edited.any (·.path == f) || (← isLink f) then continue
      let some d ← readBytes f | continue
      if (String.fromUTF8? d).isNone || (Arr.bytesEq (trim d) d).1 then continue
      let some s := (Kernel.editOf f d (trim d)).1 | throw (.userError ("not a file name: " ++ f))
      todo := todo.push s
    let edits := todo.toList
    let mut saved : Array Bool := #[]
    if let some k := desk then
      if let some kit := k.kit then
        if !edits.isEmpty then
          try Sweep.noteFolders kit edits
          catch _ => eprint "cleanker: no list of this run could be kept, so if it is stopped its temporary files stay"
      let saves ← Save.saveAll k.hands k.limit edits
      if let some kit := k.kit then
        if saves.1.any (·.2.tempLeft) then kit.left.set true
      let told := (Save.reporter saves.1 code).1
      for line in told.1 do eprint line
      code := told.2
      for (e, _, r) in edits.zip saves.1 do
        saved := saved.push (r = .saved)
        if r ≠ .saved then changes := changes.push (joinPath e.folder e.name.1, "REJECT_IO", 0)
    changes := changes ++ rejects
    for (e, i) in edited.toList.zipIdx do
      if saved[i]? == some false || wiredOnly.contains e.path then continue
      changes := changes.push (e.path, "strip", e.found)
      if o.fmt && desk.isSome then
        if let some (c, args) ← fmtCmd e.lang e.path then
          if (← run c args).1 != 0 then
            eprint ("cleanker: " ++ c ++ " failed on " ++ e.path)
            code := 1
  let mut mdTexts : Option (Array ByteArray) := none
  for m in files do
    if (!o.only.isEmpty && !onlyAbs.contains (joinPath repo m)) || !isMd m || inSkip m then continue
    let pol := mdPolicy m
    if pol == "legal" then changes := changes.push (joinPath repo m, "keep-legal", 0); continue
    if pol != "drop" || ignored exclude m then continue
    if !o.force then
      let texts ← match mdTexts with | some t => pure t | none => readCorpus repo files false
      mdTexts := some texts
      let refs := refsTo m texts
      if refs > 0 then changes := changes.push (joinPath repo m, "keep-referenced", refs); continue
    let full := joinPath repo m
    if !(← exists' full) then changes := changes.push (full, "md-gone", 0); continue
    changes := changes.push (full, if ← dropFile desk full then "rm-md" else "REJECT_IO", 0)
  if tests then
    for (p, why) in plan.keeps do changes := changes.push (p, why, 0)
    for rel in plan.deletes do
      let full := joinPath repo rel
      if !(← exists' full) then changes := changes.push (full, "rm-test-gone", 0); continue
      changes := changes.push (full, if ← dropFile desk full then "rm-test" else "REJECT_IO", 0)
    for (full, _) in plan.edits do changes := changes.push (full, "test-wiring", 0)
  return (changes, if changes.any (·.2.1 == "REJECT_IO") then 1 else code)

def addCount (m : Array (String × Nat)) (k : String) (v : Nat) : Array (String × Nat) :=
  match m.findIdx? (·.1 == k) with
  | some i => Arr.amodify m i (fun (a, n) => (a, n + v))
  | none => m.push (k, v)

def countKinds (ch : Array Change) : Array (String × Nat) :=
  ch.foldl (fun acc (_, k, _) => addCount acc k 1) #[]

def cnt (m : Array (String × Nat)) (k : String) : Nat := ((m.find? (·.1 == k)).map (·.2)).getD 0

def pyRepr (s : String) : String :=
  if s.toList.contains '\'' && !s.toList.contains '"' then "\"" ++ s ++ "\"" else
    "'" ++ String.ofList (s.toList.flatMap (fun c => if c == '\'' then ['\\', '\''] else if c == '\\' then ['\\', '\\'] else [c])) ++ "'"

def dictRepr (m : Array (String × Nat)) : String :=
  "{" ++ String.intercalate ", " (m.toList.map (fun (k, v) => pyRepr k ++ ": " ++ toString v)) ++ "}"

def lineAt (starts : Array Nat) (pos : Nat) : Nat := Rewrite.bisect starts pos + 1

def firstLine (t : String) (w : Nat) : String :=
  String.ofList (((strip t).toList.takeWhile (fun c => c != '\n' && c != '\r')).take w)

def scanAddedBlobs (blobs : List (String × String × ByteArray)) (added : List (String × List Nat)) (w : Nat) :
    Array (String × Nat × String) :=
  (Tests.scanOrder blobs).foldl (fun acc (f, lang, d) =>
    let adds := ((added.find? (·.1 == f)).map (·.2)).getD []
    if adds.isEmpty then acc
    else
      let ns := (scanData lang d).1
      if ns.isEmpty then acc
      else
        let starts := Rewrite.lineStarts d
        ns.foldl (fun acc n =>
          if !isKeep n.text then
            let line := lineAt starts n.s
            if adds.contains line then acc.push (f, line, firstLine n.text w) else acc
          else acc) acc) #[]

def runInherit (cmd cwd : String) (env : Array (String × Option String)) : IO UInt32 := do
  try (← IO.Process.spawn { cmd := cmd, args := #[], cwd := some cwd, env := env }).wait catch _ => return 1

def hook : IO UInt32 := do
  let rp := lines (← gitOut (← cwd) #["rev-parse", "--show-toplevel", "--absolute-git-dir"])
  if rp.length < 2 then return 0
  let top := strip (Arr.At.ix rp 0)
  let gd := strip (Arr.At.ix rp 1)
  if top.isEmpty then return 0
  let cfg ← gitConfig top
  if !isEnrolled (← policyReason top cfg (some top)) then return 0
  for marker in splitOn ' ' "rebase-merge rebase-apply MERGE_HEAD CHERRY_PICK_HEAD" do
    if ← exists' (joinPath gd marker) then return 0
  if (← IO.getEnv "CLEANKER_SKIP") == some "1" then return 0
  if (← IO.getEnv "CLEANKER_IN_HOOK").getD "" == "" then
    let c1 := joinPath (joinPath top ".husky") "pre-commit"
    if ← isExec c1 then
      if (← runInherit c1 top #[("CLEANKER_IN_HOOK", some "1")]) != 0 then return 1
    let c2 := joinPath (joinPath gd "hooks") "pre-commit"
    if ← isExec c2 then
      if (← runInherit c2 top #[("CLEANKER_IN_HOOK", some "1")]) != 0 then return 1
  let patterns ← ignorePatterns top
  let mut bad : Array (String × Nat × String) := #[]
  let mut hay : Option (Array ByteArray) := none
  let staged := splitNul (← gitOut top #["diff", "--cached", "--name-only", "--diff-filter=ACMR", "-z"])
  let mut relevant : Array String := #[]
  let mut srcFiles : Array String := #[]
  for f in staged do
    if ignored patterns f || inSkip f then continue
    relevant := relevant.push f
    if isMd f then
      if mdPolicy f == "drop" then
        let h ← match hay with | some h => pure h | none => readCorpus top (← tracked top) true
        hay := some h
        if !refsIn f h then bad := bad.push (f, 0, "markdown: unreferenced prose; only README, AGENTS and machine-read docs survive")
      continue
    if (langOf f).isSome then srcFiles := srcFiles.push f
  let srcList := srcFiles.toList
  let raw ← batchObjects top (srcList.map (":" ++ ·))
  let blobs : List (String × String × ByteArray) := srcList.map fun f =>
    (f, (langOf f).getD "", (lookupB raw (":" ++ f)).getD ByteArray.empty)
  let added ← if srcList.isEmpty then pure [] else batchDiffAdded top #["--cached"] srcList
  bad := bad ++ scanAddedBlobs blobs added 70
  if truthy (setting cfg "cleanker.strip-tests") then
    bad := bad ++ (← Tests.hookTests top relevant blobs added)
  if bad.isEmpty then return 0
  for (f, line, why) in bad do
    say ("cleanker: " ++ f ++ (if line > 0 then ":" ++ toString line else "") ++ ": " ++ why)
  say ("cleanker: " ++ toString bad.size ++ " violation(s); `cleanker dry-run` previews the fix, `cleanker clean` writes it; CLEANKER_SKIP=1 or --no-verify bypasses")
  return 1

def allZero (s : String) : Bool := !s.isEmpty && s.toList.all (· == '0')

def prePush : IO UInt32 := do
  let top := strip (← gitOut (← cwd) #["rev-parse", "--show-toplevel"])
  if top.isEmpty then return 0
  let cfg ← gitConfig top
  if !isEnrolled (← policyReason top cfg (some top)) then return 0
  if (← IO.getEnv "CLEANKER_SKIP") == some "1" then return 0
  let empty := strip (← gitOut top #["hash-object", "-t", "tree", "/dev/null"])
  let mut bySha : Array (String × List String × List String) := #[]
  for line in lines (utf8 (← readStdin)) do
    let parts := (splitOn ' ' (String.ofList (line.toList.map (fun c => if isWsC c then ' ' else c)))).filter (!·.isEmpty)
    if parts.length < 4 then continue
    let localSha := Arr.At.ix parts 1
    let remoteSha := Arr.At.ix parts 3
    if allZero localSha then continue
    let (baseList, out) ← if !allZero remoteSha then
      pure ([remoteSha], ← gitOut top #["diff", "--name-only", "-z", remoteSha ++ ".." ++ localSha])
    else if !(strip (← gitOut top #["for-each-ref", "--count=1", "refs/remotes"])).isEmpty then
      let revs := words (← gitOut top #["rev-list", "--boundary", localSha, "--not", "--remotes"])
      let bs := revs.filterMap (fun x => if x.toList.head? == some '-' then some (String.ofList (x.toList.drop 1)) else none)
      pure (if bs.isEmpty then [empty] else bs, ← gitOut top #["log", "--format=", "--name-only", "-z", localSha, "--not", "--remotes"])
    else
      pure ([empty], ← gitOut top #["diff", "--name-only", "-z", empty ++ ".." ++ localSha])
    let fs := (splitNul out).map (fun f => String.ofList ((f.toList.dropWhile (· == '\n')).reverse.dropWhile (· == '\n')).reverse) |>.filter (!·.isEmpty)
    match bySha.findIdx? (·.1 == localSha) with
    | some i => bySha := Arr.amodify bySha i (fun (k, b, c) => (k, b, c ++ fs.filter (fun x => !c.contains x)))
    | none => bySha := bySha.push (localSha, baseList, dedupStrs fs)
  if bySha.isEmpty then return 0
  let mut bad : Array (String × String) := #[]
  let checkTests := truthy (setting cfg "cleanker.strip-tests")
  for (localSha, bases, changed) in bySha do
    let patterns ← ignorePatterns top (some localSha)
    let entries ← Tests.treeEntries top localSha
    let files := (changed.filter (fun f => (entries.find? (·.1 == f)).isSome && !ignored patterns f && !inSkip f)).mergeSort (· ≤ ·)
    if files.isEmpty then continue
    let mut addedBy : List (String × List Nat) := []
    for base in bases do
      for (p, ls) in ← batchDiffAdded top #[base ++ ".." ++ localSha] files do
        match addedBy.find? (·.1 == p) with
        | some _ => addedBy := addedBy.map (fun (k, v) => if k == p then (k, v ++ ls) else (k, v))
        | none => addedBy := addedBy ++ [(p, ls)]
    let addedFor (p : String) : List Nat := ((addedBy.find? (·.1 == p)).map (·.2)).getD []
    let oidOf (f : String) : String := ((entries.find? (·.1 == f)).map (·.2.1)).getD ""
    let md := files.filter (fun f => isMd f && mdPolicy f == "drop")
    let mut want : Array String := (files.filterMap (fun f =>
      if !isMd f && ((langOf f).isSome || (checkTests && (Tests.testCandidate f || Arr.inWords " rs py zig " (extOf f)))) then some (oidOf f) else none)).toArray
    let needTree := !md.isEmpty || checkTests
    if needTree then
      for (p, oid, size) in entries do
        if size ≤ 2000000 && !inSkip p then want := want.push oid
    let rawOids ← batchObjects top want.toList
    let mut treeBlobs : Array (String × ByteArray) := #[]
    if needTree then
      for (p, oid, size) in entries do
        if size ≤ 2000000 then
          if let some d := lookupB rawOids oid then treeBlobs := treeBlobs.push (p, d)
    let blobs : List (String × String × ByteArray) := files.filterMap fun f =>
      if isMd f then none else
        match langOf f, lookupB rawOids (oidOf f) with
        | some l, some d => some (f, l, d)
        | _, _ => none
    for (f, _, why) in scanAddedBlobs blobs addedBy 60 do bad := bad.push (f, why)
    if !md.isEmpty then
      let hay := (treeBlobs.toList.filter (fun (p, _) => !isMd p && !inSkip p)).map (·.2) |>.toArray
      for m in md do
        let added := addedFor m
        if added.isEmpty then continue
        let ls := (splitOn '\n' (utf8 ((lookupB rawOids (oidOf m)).getD ByteArray.empty))).toArray
        if !added.any (fun i => i ≥ 1 && i - 1 < ls.size && !(strip (Arr.At.ix ls (i - 1))).isEmpty) then continue
        if !refsIn m hay then bad := bad.push (m, "unreferenced prose")
    if checkTests then
      bad := bad ++ (← Tests.prePushTests top localSha bases files treeBlobs.toList rawOids entries addedBy)
  if bad.isEmpty then return 0
  for (p, why) in bad.toList.take 40 do say ("cleanker: " ++ p ++ ": " ++ why)
  say ("cleanker: " ++ toString bad.size ++ " violation(s) in the commits being pushed; `cleanker clean` fixes them, CLEANKER_SKIP=1 or --no-verify bypasses")
  return 1

def pathsToRepos (args : List String) (root : String) : IO (List String) := do
  let mut out : Array String := #[]
  for raw in (if args.isEmpty then [root] else args) do
    let p ← absPath (← expandUser raw)
    let probe := if ← isDir p then p else dirName p
    let top := strip (← gitOut probe #["rev-parse", "--show-toplevel"])
    if !top.isEmpty then out := out.push top
    else if ← isDir p then
      for r in ← defaultScope p do out := out.push r.path
    else eprint ("cleanker: " ++ raw ++ " is not a repository or a directory")
  return dedupStrs out.toList

def mainUsage : String := "usage: cleanker [-h] {clean,dry-run,status,enroll,disenroll,hook,pre-push} ..."

def mainHelp : String := mainUsage ++ "\n\nRemove comments and unreferenced prose.\n\npositional arguments:\n  {clean,dry-run,status,enroll,disenroll,hook,pre-push}\n    hook                git pre-commit entry point\n    pre-push            git pre-push entry point\n\noptions:\n  -h, --help            show this help message and exit"

def subUsage (cmd : String) : String :=
  if cmd == "clean" || cmd == "dry-run" then
    let pad := String.ofList (List.replicate (17 + cmd.length) ' ')
    "usage: cleanker " ++ cmd ++ " [-h] [--format] [--force] [--check] [--file FILE]\n" ++ pad ++ "[--strip-tests]\n" ++ pad ++ "[paths ...]"
  else if cmd == "hook" || cmd == "pre-push" then "usage: cleanker " ++ cmd ++ " [-h]"
  else "usage: cleanker " ++ cmd ++ " [-h] [paths ...]"

def subHelp (cmd : String) : String :=
  if cmd == "clean" || cmd == "dry-run" then
    subUsage cmd ++ "\n\npositional arguments:\n  paths\n\noptions:\n  -h, --help     show this help message and exit\n  --format       run the repository formatter afterwards\n  --force        touch explicitly disabled repos and referenced docs\n  --check        exit 1 when anything would change\n  --file FILE    restrict to these paths\n  --strip-tests  remove non-end-to-end tests (also cleanker.strip-tests)"
  else if cmd == "hook" || cmd == "pre-push" then
    subUsage cmd ++ "\n\noptions:\n  -h, --help  show this help message and exit"
  else
    subUsage cmd ++ "\n\npositional arguments:\n  paths\n\noptions:\n  -h, --help  show this help message and exit"

structure Args where
  cmd : String := ""
  paths : List String := []
  format : Bool := false
  force : Bool := false
  check : Bool := false
  files : List String := []
  stripTests : Bool := false

inductive Parsed where
  | ok (a : Args)
  | out (text : String) (code : UInt32) (toErr : Bool)

def isOptLike (s : String) : Bool := s.length > 1 && s.toList.head? == some '-'

def subErr (cmd msg : String) : Parsed := .out (subUsage cmd ++ "\ncleanker " ++ cmd ++ ": error: " ++ msg) 2 true

def applyFlag (a : Args) (o : String) : Args :=
  match o with
  | "--format" => { a with format := true }
  | "--force" => { a with force := true }
  | "--check" => { a with check := true }
  | "--strip-tests" => { a with stripTests := true }
  | _ => a

def parseSubLoop (cmd : String) (opts : List String) (hasPaths : Bool) :
    List String → Args → List String → Bool → Bool → Bool → Parsed
  | [], a, extras, _, _, _ =>
    if !extras.isEmpty then .out (mainUsage ++ "\ncleanker: error: unrecognized arguments: " ++ String.intercalate " " extras) 2 true
    else .ok a
  | x :: xs, a, extras, pathsDone, inRun, dashdash =>
    if !dashdash && x == "--" then parseSubLoop cmd opts hasPaths xs a extras pathsDone inRun true
    else if !dashdash && isOptLike x then
      let pd := inRun || pathsDone
      if x == "-h" || startsWith x "-h" then .out (subHelp cmd) 0 false
      else
        let cs := x.toList
        let name := String.ofList (cs.takeWhile (· != '='))
        let val : Option String := if cs.contains '=' then some (String.ofList (cs.drop (name.length + 1))) else none
        let cands := if opts.contains name then [name] else opts.filter (fun o => startsWith o name && name.length > 2)
        match cands with
        | [o] =>
          if o == "--help" then .out (subHelp cmd) 0 false
          else if o == "--file" then
            match val with
            | some v => parseSubLoop cmd opts hasPaths xs { a with files := a.files ++ [v] } extras pd false false
            | none => match xs with
              | v :: r =>
                if isOptLike v then subErr cmd "argument --file: expected one argument"
                else parseSubLoop cmd opts hasPaths r { a with files := a.files ++ [v] } extras pd false false
              | [] => subErr cmd "argument --file: expected one argument"
          else if let some v := val then subErr cmd ("argument " ++ o ++ ": ignored explicit argument '" ++ v ++ "'")
          else parseSubLoop cmd opts hasPaths xs (applyFlag a o) extras pd false false
        | [] => parseSubLoop cmd opts hasPaths xs a (extras ++ [x]) pd false false
        | many => subErr cmd ("ambiguous option: " ++ name ++ " could match " ++ String.intercalate ", " many)
    else if hasPaths && !pathsDone then parseSubLoop cmd opts hasPaths xs { a with paths := a.paths ++ [x] } extras pathsDone true dashdash
    else parseSubLoop cmd opts hasPaths xs a (extras ++ [x]) pathsDone inRun dashdash

def parseSub (cmd : String) (argv : List String) : Parsed :=
  let opts := splitOn ' ' (if cmd == "clean" || cmd == "dry-run" then "--help --format --force --check --file --strip-tests" else "--help")
  parseSubLoop cmd opts (cmd != "hook" && cmd != "pre-push") argv { cmd := cmd } [] false false false

def parseLoop : List String → List String → Parsed
  | [], _ => .out (mainUsage ++ "\ncleanker: error: the following arguments are required: cmd") 2 true
  | x :: xs, extras =>
    if x == "-h" || x == "--help" || (x.length > 2 && startsWith "--help" x) || (x.length > 2 && startsWith x "-h") then
      .out mainHelp 0 false
    else if isOptLike x then parseLoop xs (extras ++ [x])
    else if !Arr.inWords " clean dry-run status enroll disenroll hook pre-push " x then
      .out (mainUsage ++ "\ncleanker: error: argument cmd: invalid choice: '" ++ x ++ "' (choose from 'clean', 'dry-run', 'status', 'enroll', 'disenroll', 'hook', 'pre-push')") 2 true
    else match parseSub x xs with
      | .ok a =>
        if !extras.isEmpty then .out (mainUsage ++ "\ncleanker: error: unrecognized arguments: " ++ String.intercalate " " extras) 2 true
        else .ok a
      | .out t c e =>
        if !extras.isEmpty && c == 2 && startsWith t mainUsage then .out (t ++ " " ++ String.intercalate " " extras) c e
        else .out t c e

def parse (argv : List String) : Parsed := parseLoop argv []

def runMain (argv : List String) : IO UInt32 := do
  match parse argv with
  | .out t c toErr =>
    if toErr then eprint t else say t
    return c
  | .ok a =>
    let root ← expandUser "~/dev"
    if a.cmd == "hook" || a.cmd == "pre-push" then
      try return ← (if a.cmd == "hook" then hook else prePush)
      catch e => eprint ("cleanker: policy check skipped (OSError: " ++ toString e ++ "); commit allowed"); return 0
    let scopeDefault := if Arr.inWords " status enroll disenroll " a.cmd then root else "."
    let h ← home
    if a.cmd == "status" then
      let mut on : Array (String × String) := #[]
      let mut off : Array (String × String) := #[]
      for r in ← discover root do
        let cfg ← gitConfig r.path
        let mut why ← policyReason r.path cfg
        let lh := strip ((kvGet cfg.loc "core.hookspath").getD "")
        if !why.isEmpty && !lh.isEmpty then why := "shadowed by local hooksPath=" ++ lh
        let row := (relPath r.path h, why)
        if isEnrolled why && !startsWith why "shadowed" then on := on.push row else off := off.push row
      say ("enforced: " ++ toString on.size ++ "   unenforced: " ++ toString off.size)
      for (p, why) in on do say ("  on   " ++ padR p 48 ++ " " ++ why)
      for (p, why) in off do say ("  off  " ++ padR p 48 ++ " " ++ (if why.isEmpty then "-" else why))
      return 0
    let repos ← pathsToRepos (if a.paths.isEmpty then [scopeDefault] else a.paths) root
    if a.cmd == "enroll" || a.cmd == "disenroll" then
      for p in repos do
        let _ ← git p (if a.cmd == "enroll" then #["config", "--local", "cleanker.policy", "true"] else #["config", "--local", "--unset", "cleanker.policy"])
        let reason ← policyReason p (← gitConfig p)
        say (padR (relPath p h) 56 ++ " " ++ padR (if isEnrolled reason then "on" else "off") 8 ++ " " ++ (if reason.isEmpty then "-" else reason))
      return 0
    let dry := a.cmd == "dry-run"
    let desk ← if dry || a.check then pure none else some <$> Kernel.openDesk
    let kit := desk.bind (·.kit)
    if let some k := kit then
      let gone ← try Sweep.sweep k catch _ => pure 0
      if gone > 0 then eprint ("cleanker: removed " ++ toString gone ++ " temporary file(s) that a stopped run left behind")
    let mut code : UInt32 := 0
    let mut total : Array (String × Nat) := #[]
    for path in repos do
      let (ch, next) ← apply path { dry := dry, fmt := a.format, force := a.force, only := a.files, stripTests := a.stripTests } desk code
      code := next
      if ch.isEmpty then continue
      let n := countKinds ch
      let rmTests := n.foldl (fun acc (k, v) => if Arr.inWords " rm-test rm-test-gone test-wiring " k then acc + v else acc) 0
      let kept := n.foldl (fun acc (k, v) => if startsWith k "keep-e2e" || startsWith k "keep-ref:" then acc + v else acc) 0
      say (padR (relPath path h) 52 ++ " strip=" ++ padR (toString (cnt n "strip")) 4 ++ " md=" ++ padR (toString (cnt n "rm-md")) 3 ++
        " tests=" ++ padR (toString rmTests) 3 ++ " kept=" ++ padR (toString kept) 3 ++ " referenced=" ++ padR (toString (cnt n "keep-referenced")) 3 ++
        " legal=" ++ padR (toString (cnt n "keep-legal")) 2 ++ " reject=" ++ toString (cnt n "REJECT_SYNTAX"))
      for (f, k, _) in ch do
        if k == "REJECT_SYNTAX" then say ("   rejected " ++ f)
        if startsWith k "keep-e2e" || startsWith k "keep-ref:" then
          say ("   kept " ++ relPath f path ++ " (" ++ String.ofList ((k.toList.dropWhile (· != ':')).drop 1) ++ ")")
        if k == "skip-not-enrolled" || k == "skip-explicit-off" then
          say ("   skipped: " ++ String.ofList (k.toList.drop 5) ++ " (use --force to override)")
      total := n.foldl (fun acc (k, v) => addCount acc k v) total
    if let some k := kit then Sweep.dropList k
    if dry then say "(dry run; nothing written)"
    say ("total " ++ dictRepr total)
    if a.check && total.any (fun (k, _) => k == "strip" || k == "rm-md" || startsWith k "rm-test" || k == "test-wiring") then
      return 1
    return code

end Cleanker.Main

def main (args : List String) : IO UInt32 := do
  try Cleanker.Main.runMain args catch e =>
    Cleanker.Sys.eprint ("cleanker: " ++ toString e)
    return 1
