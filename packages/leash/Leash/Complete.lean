import Leash.Theme

namespace Leash.Complete

open Leash.Style

structure Cand where
  text : String
  desc : String
  kind : String

structure MenuState where
  active : Bool := false
  cands : List Cand := []
  idx : Nat := 0
  start : Nat := 0
  origBuf : List Char := []
  origCur : Nat := 0

def isAscPrint (c : Char) : Bool :=
  c.toNat ≥ 32 && c.toNat ≤ 126

def sanitizeAscii (s : String) : String :=
  String.ofList (s.toList.map (fun c => if isAscPrint c then c else '?'))

def filterByPrefix (pfx : String) (cands : List Cand) : List Cand :=
  cands.filter (fun c => c.text.startsWith pfx)

def commonPrefix : List (List Char) → List Char
  | [] => []
  | x :: xs => xs.foldl (fun acc y => (acc.zip y).takeWhile (fun (a, b) => a == b) |>.map Prod.fst) x

def splitCompWord (word : String) : String × String :=
  let rev := word.toList.reverse
  (String.ofList (rev.dropWhile (· != '/')).reverse, String.ofList (rev.takeWhile (· != '/')).reverse)

def fileCand (dirPart name : String) (isD : Bool) : Cand :=
  if isD then ⟨dirPart ++ name ++ "/", "directory", "dir"⟩
  else ⟨dirPart ++ name, "file", "file"⟩

def tildeHomeCands (home word : String) : List Cand :=
  if word == "~" && !home.isEmpty then [⟨"~/", "home directory", "dir"⟩] else []

def cycleIdx (idx len : Nat) (fwd : Bool) : Nat :=
  match len with
  | 0 => 0
  | n + 1 =>
    if fwd then (idx + 1) % (n + 1)
    else if idx == 0 then n else (idx - 1) % (n + 1)

def openMenu (cands : List Cand) (start : Nat) (buf : List Char) (cur : Nat) : MenuState :=
  { active := !cands.isEmpty, cands := cands, idx := 0, start := start, origBuf := buf, origCur := cur }

def moveMenu (ms : MenuState) (fwd : Bool) : MenuState :=
  { ms with idx := cycleIdx ms.idx ms.cands.length fwd }

def selectedCand (ms : MenuState) : Option Cand :=
  ms.cands[ms.idx]?

def applySelected (ms : MenuState) (tail : List Char) (addSpace : Bool) : List Char × Nat :=
  match selectedCand ms with
  | none => (ms.origBuf, ms.origCur)
  | some c =>
    let suffix := if addSpace && !c.text.endsWith "/" && c.kind != "dir" then [' '] else []
    let fill := c.text.toList ++ suffix
    let head := ms.origBuf.take ms.start
    (head ++ fill ++ tail, head.length + fill.length)

def acceptMenu (ms : MenuState) : List Char × Nat :=
  applySelected ms (ms.origBuf.drop ms.origCur) true

def previewMenu (ms : MenuState) : List Char × Nat :=
  applySelected ms (ms.origBuf.drop ms.origCur) false

def cancelMenu (ms : MenuState) : List Char × Nat :=
  (ms.origBuf, ms.origCur)

def packCands (kind s : String) : List Cand :=
  (s.splitOn "\n").map fun l =>
    let (t, d) := l.toList.span (· != ' ')
    ⟨String.ofList t, String.ofList (d.drop 1), kind⟩

def builtinCands : List Cand :=
  packCands "cmd" "cd change directory\n\
    pwd print working dir\n\
    env print environment\n\
    export export env variable\n\
    set shell options or vars\n\
    unset unset var or function\n\
    read read file lines\n\
    write write file contents\n\
    patch replace text in file\n\
    ls list directory entries\n\
    find find files by pattern\n\
    grep search text lines\n\
    stat inspect file metadata\n\
    echo print arguments\n\
    printf format output\n\
    test evaluate condition\n\
    [ evaluate condition\n\
    expr integer expression\n\
    history show command history\n\
    help show builtins help\n\
    reset reset shell state\n\
    clear clear terminal screen\n\
    theme switch visual theme\n\
    alias list or set aliases\n\
    unalias remove alias entries\n\
    complete register completions\n\
    gen system generation info\n\
    sys system generation info\n\
    type describe command\n\
    command lookup command path\n\
    eval evaluate shell string\n\
    source run script in shell\n\
    . run script in shell\n\
    shift shift positional args\n\
    return return from function\n\
    break exit enclosing loop\n\
    continue next loop iteration\n\
    local local variable\n\
    true exit status 0\n\
    false exit status 1\n\
    : no-op status 0\n\
    exit exit shell"

def gitSubcmdCands : List Cand :=
  [ ⟨"status", "working tree status", "git"⟩,
    ⟨"diff", "show changes", "git"⟩,
    ⟨"log", "commit history", "git"⟩,
    ⟨"add", "stage file changes", "git"⟩,
    ⟨"commit", "record staged changes", "git"⟩,
    ⟨"switch", "switch branch", "git"⟩,
    ⟨"checkout", "restore or switch", "git"⟩,
    ⟨"branch", "list or create branch", "git"⟩,
    ⟨"merge", "join branch history", "git"⟩,
    ⟨"rebase", "reapply commits", "git"⟩,
    ⟨"pull", "fetch and integrate", "git"⟩,
    ⟨"push", "update remote refs", "git"⟩,
    ⟨"fetch", "download remote refs", "git"⟩,
    ⟨"stash", "shelve local changes", "git"⟩,
    ⟨"reset", "reset HEAD state", "git"⟩,
    ⟨"show", "show object details", "git"⟩,
    ⟨"clone", "clone repository", "git"⟩,
    ⟨"init", "create repository", "git"⟩,
    ⟨"tag", "manage tags", "git"⟩,
    ⟨"remote", "manage remote repos", "git"⟩,
    ⟨"restore", "restore working files", "git"⟩,
    ⟨"cherry-pick", "apply commit by sha", "git"⟩,
    ⟨"worktree", "manage git worktrees", "git"⟩,
    ⟨"grep", "search tracked files", "git"⟩,
    ⟨"rev-parse", "resolve git revision", "git"⟩ ]

def luinSubcmdCands : List Cand :=
  [ ⟨"switch", "build and activate config", "luin"⟩,
    ⟨"lint", "lint luin configuration", "luin"⟩,
    ⟨"deploy", "deploy remote host", "luin"⟩,
    ⟨"check", "validate configuration", "luin"⟩,
    ⟨"status", "show current status", "luin"⟩,
    ⟨"diff", "show config closure diff", "luin"⟩,
    ⟨"rollback", "rollback generation", "luin"⟩,
    ⟨"gc", "garbage collect store", "luin"⟩,
    ⟨"help", "show luin help", "luin"⟩ ]

def nixSubcmdCands : List Cand :=
  [ ⟨"build", "build derivation or flake", "nix"⟩,
    ⟨"develop", "open dev shell", "nix"⟩,
    ⟨"flake", "manage nix flakes", "nix"⟩,
    ⟨"run", "run flake application", "nix"⟩,
    ⟨"shell", "spawn package shell", "nix"⟩,
    ⟨"store", "inspect nix store", "nix"⟩,
    ⟨"search", "search packages", "nix"⟩,
    ⟨"eval", "evaluate nix expression", "nix"⟩ ]

def adbSubcmdCands : List Cand :=
  [ ⟨"devices", "list attached devices", "adb"⟩,
    ⟨"shell", "run remote shell command", "adb"⟩,
    ⟨"install", "install apk package", "adb"⟩,
    ⟨"uninstall", "remove apk package", "adb"⟩,
    ⟨"push", "copy file to device", "adb"⟩,
    ⟨"pull", "copy file from device", "adb"⟩,
    ⟨"connect", "connect tcp device", "adb"⟩,
    ⟨"disconnect", "disconnect tcp device", "adb"⟩,
    ⟨"logcat", "stream device logs", "adb"⟩,
    ⟨"reboot", "reboot target device", "adb"⟩,
    ⟨"pm", "package manager tool", "adb"⟩,
    ⟨"am", "activity manager tool", "adb"⟩ ]

def subcmdsFor (cmd : String) : List Cand :=
  match cmd with
  | "git" => gitSubcmdCands
  | "luin" => luinSubcmdCands
  | "nix" => nixSubcmdCands
  | "adb" => adbSubcmdCands
  | _ => []

def aliasNameCands (aliases : List (String × String)) : List Cand :=
  let sorted := aliases.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  sorted.map (fun (k, v) => ⟨k, "alias: " ++ sanitizeAscii v, "al"⟩)

def customCompletionCands (defs : List (String × List String)) (cmd : String) : List Cand :=
  match defs.find? (fun p => p.1 == cmd) with
  | some (_, words) => words.map (fun w => ⟨sanitizeAscii w, "custom " ++ sanitizeAscii cmd, "usr"⟩)
  | Option.none => []

def completeSubcmdOrCustom (defs : List (String × List String))
    (aliases : List (String × String)) (cmd word : String) : List Cand :=
  if cmd == "alias" || cmd == "unalias" then
    filterByPrefix word (aliasNameCands aliases)
  else
    let custom := filterByPrefix word (customCompletionCands defs cmd)
    if !custom.isEmpty then custom
    else filterByPrefix word (subcmdsFor cmd)

def flagCandsFor (cmd : String) : List Cand :=
  packCands "flag" <| match cmd with
  | "ls" =>
    "-l long listing format\n\
      -a include dotfiles\n\
      -la long format + dotfiles\n\
      -h human-readable sizes\n\
      -R recurse directories\n\
      -t sort by mtime\n\
      -S sort by size\n\
      -r reverse sort order\n\
      -1 one entry per line"
  | "grep" =>
    "-n show line numbers\n\
      -i case-insensitive match\n\
      -c count matching lines\n\
      -l matching filenames only\n\
      -r recurse directories\n\
      -v invert match\n\
      -w whole word match\n\
      -E extended regex\n\
      -e explicit pattern arg"
  | "cat" =>
    "-n number all lines\n\
      -b number non-blank lines\n\
      -s squeeze blank lines\n\
      -A show all non-printing"
  | "wc" =>
    "-l count lines\n\
      -w count words\n\
      -c count bytes\n\
      -m count chars"
  | "head" | "tail" =>
    "-n number of lines\n\
      -c number of bytes\n\
      -f follow appended data"
  | "find" =>
    "-name match basename glob\n\
      -type f file, d dir, l link\n\
      -maxdepth limit search depth\n\
      -mindepth skip shallow depth"
  | "rm" | "cp" | "mv" =>
    "-r recursive operation\n\
      -f force without prompt\n\
      -i prompt before overwrite\n\
      -v verbose output\n\
      -p preserve attributes"
  | "mkdir" =>
    "-p create parent dirs\n\
      -v verbose output"
  | "git" =>
    "-C run in directory\n\
      --oneline compact log format\n\
      --stat show diffstat summary\n\
      --cached staged index changes\n\
      --staged staged index changes\n\
      --amend amend last commit\n\
      --short short status format\n\
      --all include all refs\n\
      --hard hard reset tree\n\
      --soft soft reset HEAD\n\
      --version show git version\n\
      --help show git help"
  | "luin" =>
    "--dry-run preview without applying\n\
      --no-activate build without switching\n\
      --verbose verbose output\n\
      -v verbose output\n\
      --json json formatted output\n\
      --help show luin help\n\
      -h show luin help"
  | "nix" =>
    "--no-link skip result symlink\n\
      --impure allow impure evaluation\n\
      --print-build-logs stream build logs\n\
      -L stream build logs\n\
      --show-trace print error stack trace\n\
      --offline disable network fetches\n\
      --help show nix help"
  | "adb" =>
    "-s target device serial\n\
      -d single usb device\n\
      -e single emulator\n\
      -r reinstall keeping data\n\
      -t transport id\n\
      --help show adb help"
  | "unalias" =>
    "-a remove all aliases"
  | _ =>
    "-l long format\n\
      -a all entries\n\
      -n numeric or line numbers\n\
      -i ignore case\n\
      -r recursive or reverse\n\
      -v verbose output\n\
      -h show help\n\
      --help show help"

def windowSlice (idx total maxRows : Nat) : Nat × Nat :=
  if total ≤ maxRows then (0, total)
  else
    let half := maxRows / 2
    let start := if idx ≤ half then 0 else if idx + maxRows - half > total then total - maxRows else idx - half
    (start, maxRows)

def ruleLine (t : Theme) (label : String) (width : Nat) : String :=
  let w := max 24 width
  let pfx := "--- " ++ label ++ " "
  let fill := w - min w pfx.length
  let raw := pfx ++ String.ofList (List.replicate fill '-')
  let clipped := String.ofList (raw.toList.take w)
  t.paint t.border clipped

def renderMenu (t : Theme) (ms : MenuState) (width : Nat) : List String :=
  if !ms.active || ms.cands.isEmpty then []
  else
    let w := max 40 width
    let total := ms.cands.length
    let maxRows := 8
    let (winStart, winLen) := windowSlice ms.idx total maxRows
    let shown := (ms.cands.drop winStart).take winLen
    let nameW := shown.foldl (fun acc c => max acc (min 28 (sanitizeAscii c.text).length)) 10
    let top := ruleLine t s!"[tab {ms.idx + 1}/{total}]" w
    let rows := shown.zipIdx.map fun (c, off) =>
      let absIdx := winStart + off
      let nm := padRight (truncateVis (sanitizeAscii c.text) 28) nameW
      let kd := padRight (sanitizeAscii c.kind) 4
      let descMax := w - min w (2 + nameW + 2 + 4 + 2)
      let ds := truncateVis (sanitizeAscii c.desc) descMax
      if absIdx == ms.idx then
        let plain := padRight ("> " ++ nm ++ "  " ++ kd ++ "  " ++ ds) w
        t.paintSelectRow plain
      else
        let nmStyled :=
          if c.kind == "dir" then t.paintBold t.accent nm
          else if c.kind == "exec" then t.paintBold t.ok nm
          else if c.kind == "cmd" || c.kind == "git" || c.kind == "luin" || c.kind == "nix" || c.kind == "adb" || c.kind == "al" || c.kind == "usr" then t.paintBold t.accent nm
          else t.paintText nm
        "  " ++ nmStyled ++ "  " ++ t.paint t.muted kd ++ "  " ++ t.paint t.muted ds
    let bot := ruleLine t "tab/arrows move  enter accept  esc cancel" w
    top :: rows ++ [bot]

theorem filterByPrefix_forall (pfx : String) (cands : List Cand) (c : Cand)
    (hc : c ∈ filterByPrefix pfx cands) :
    c.text.startsWith pfx = true := by
  unfold filterByPrefix at hc
  exact (List.mem_filter.mp hc).2

theorem filterByPrefix_length_le (pfx : String) (cands : List Cand) :
    (filterByPrefix pfx cands).length ≤ cands.length := by
  unfold filterByPrefix
  exact List.length_filter_le _ _

theorem filterByPrefix_empty (pfx : String) :
    filterByPrefix pfx [] = [] := rfl

theorem cycleIdx_zero (idx : Nat) (fwd : Bool) :
    cycleIdx idx 0 fwd = 0 := rfl

theorem cycleIdx_lt (idx len : Nat) (fwd : Bool) (h : len > 0) :
    cycleIdx idx len fwd < len := by
  cases len with
  | zero => omega
  | succ n =>
    cases fwd
    · simp only [cycleIdx, Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · exact Nat.mod_lt _ (Nat.succ_pos n)
    · simp only [cycleIdx, ↓reduceIte]
      exact Nat.mod_lt _ (Nat.succ_pos n)

theorem cancelMenu_restores (ms : MenuState) :
    cancelMenu ms = (ms.origBuf, ms.origCur) := rfl

theorem sanitizeAscii_forall_printable (s : String) (c : Char)
    (hc : c ∈ (sanitizeAscii s).toList) :
    32 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  unfold sanitizeAscii at hc
  rw [String.toList_ofList] at hc
  rcases List.mem_map.mp hc with ⟨x, _, hx⟩
  by_cases hp : isAscPrint x = true
  · simp [hp] at hx
    subst hx
    simp only [isAscPrint, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp
  · simp [hp] at hx
    subst hx
    decide

theorem renderMenu_inactive_empty (t : Theme) (ms : MenuState) (w : Nat) (h : ms.active = false) :
    renderMenu t ms w = [] := by
  simp [renderMenu, h]

theorem renderMenu_empty_cands (t : Theme) (ms : MenuState) (w : Nat) (h : ms.cands = []) :
    renderMenu t ms w = [] := by
  simp [renderMenu, h]

theorem luinSubcmdCands_complete_prefix (pfx : String) (c : Cand)
    (hc : c ∈ filterByPrefix pfx luinSubcmdCands) :
    c.text.startsWith pfx = true :=
  filterByPrefix_forall pfx luinSubcmdCands c hc

theorem nixSubcmdCands_complete_prefix (pfx : String) (c : Cand)
    (hc : c ∈ filterByPrefix pfx nixSubcmdCands) :
    c.text.startsWith pfx = true :=
  filterByPrefix_forall pfx nixSubcmdCands c hc

theorem adbSubcmdCands_complete_prefix (pfx : String) (c : Cand)
    (hc : c ∈ filterByPrefix pfx adbSubcmdCands) :
    c.text.startsWith pfx = true :=
  filterByPrefix_forall pfx adbSubcmdCands c hc

theorem subcmdsFor_luin_nonempty : (subcmdsFor "luin").isEmpty = false := by
  decide

theorem subcmdsFor_nix_nonempty : (subcmdsFor "nix").isEmpty = false := by
  decide

theorem subcmdsFor_adb_nonempty : (subcmdsFor "adb").isEmpty = false := by
  decide

theorem completeSubcmdOrCustom_matches_prefix (defs : List (String × List String))
    (aliases : List (String × String)) (cmd word : String) (c : Cand)
    (hc : c ∈ completeSubcmdOrCustom defs aliases cmd word) :
    c.text.startsWith word = true := by
  unfold completeSubcmdOrCustom at hc
  split at hc
  · exact filterByPrefix_forall word _ c hc
  · dsimp only at hc
    split at hc
    · exact filterByPrefix_forall word _ c hc
    · exact filterByPrefix_forall word _ c hc

theorem completeSubcmdOrCustom_alias_uses_aliases (aliases : List (String × String)) (word : String) :
    completeSubcmdOrCustom [] aliases "alias" word = filterByPrefix word (aliasNameCands aliases) := by
  simp [completeSubcmdOrCustom]

theorem builtin_subcmds_pure_ascii :
    (gitSubcmdCands ++ luinSubcmdCands ++ nixSubcmdCands ++ adbSubcmdCands).all
      (fun c => isPrintableAscii c.text && isPrintableAscii c.desc) = true := by
  decide

theorem splitCompWord_rejoin (word : String) :
    (splitCompWord word).1 ++ (splitCompWord word).2 = word := by
  unfold splitCompWord
  dsimp only
  rw [← String.ofList_append, ← List.reverse_append, List.takeWhile_append_dropWhile,
    List.reverse_reverse, String.ofList_toList]

theorem splitCompWord_tilde_dir :
    splitCompWord "~/de" = ("~/", "de") := by
  decide

theorem splitCompWord_tilde_nested :
    splitCompWord "~/dev/de" = ("~/dev/", "de") := by
  decide

theorem splitCompWord_tilde_root :
    splitCompWord "~/" = ("~/", "") := by
  decide

theorem splitCompWord_bare_tilde :
    splitCompWord "~" = ("", "~") := by
  decide

theorem fileCand_keeps_dirPart (dirPart name : String) (isD : Bool) :
    (dirPart.toList.isPrefixOf (fileCand dirPart name isD).text.toList) = true := by
  cases isD <;> simp [fileCand, String.toList_append, List.isPrefixOf_iff_prefix]

theorem fileCand_dir_slash (dirPart name : String) :
    (fileCand dirPart name true).text = dirPart ++ name ++ "/" ∧
      (fileCand dirPart name true).kind = "dir" := by
  simp [fileCand]

theorem fileCand_tilde_dev :
    (fileCand (splitCompWord "~/de").1 "dev" true).text = "~/dev/" := by
  decide

theorem fileCand_tilde_nested :
    (fileCand (splitCompWord "~/dev/de").1 "developing" true).text = "~/dev/developing/" := by
  decide

theorem tildeHomeCands_bare (home : String) (h : home ≠ "") :
    tildeHomeCands home "~" = [⟨"~/", "home directory", "dir"⟩] := by
  simp [tildeHomeCands, h]

theorem tildeHomeCands_no_home (word : String) :
    tildeHomeCands "" word = [] := by
  simp [tildeHomeCands]

theorem tildeHomeCands_other (home word : String) (h : word ≠ "~") :
    tildeHomeCands home word = [] := by
  simp [tildeHomeCands, h]

theorem commonPrefix_tilde_keeps :
    commonPrefix ["~/dev/".toList, "~/docs/".toList] = "~/d".toList := by
  decide

end Leash.Complete
