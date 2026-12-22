import Leash.Path
import Leash.Wire
import Leash.State
import Leash.Parser
import Leash.ShellParse
import Leash.Eval
import Leash.Theme
import Leash.Highlight
import Leash.Render
import Leash.Tty
import Leash.Config
import Leash.Sys

open Leash.Path
open Leash.Wire
open Leash.State
open Leash.Eval
open Leash.Config
open Leash.Bytes
open Leash.Sys

def versionStr : String := "leash 0.3.0"

def cliHelpStr : String :=
  "usage: leash [options]\n  \
  -c <cmd>           execute single command and exit\n  \
  --repl             persistent zero-ANSI multi-line POSIX REPL mode\n  \
  --validate         syntax-check stdin (exit 0 ok, 2 error)\n  \
  --json             NDJSON persistent wire mode\n  \
  --sandbox <dir>    restrict file writes/patches inside <dir>\n  \
  --theme <name>     visual preset (mono-surge|obsidian-tint|ink-ribbon|phosphor-glass|cryo-lattice|dark|light)\n  \
  --symbols ascii|unicode  glyph preset (LEASH_SYMBOLS / LEAN_REPL_SYMBOLS; auto ascii on TERM=linux/dumb)\n  \
  --demo <name>      render a real visual shell session through the evaluator\n  \
  --version          print version\n  \
  --help, -h         show this help\n"

def readProcEnviron : IO (List (String × String)) := do
  try
    let bytes ← IO.FS.readBinFile "/proc/self/environ"
    let n := bytes.size
    let mut entries : List (String × String) := []
    let mut start := 0
    let mut eq := n
    for i in [0:n + 1] do
      let b : UInt8 := if i < n then bytes.get! i else 0
      if b == 0 then
        if eq < i then
          entries := (decode (bytes.extract start eq), decode (bytes.extract (eq + 1) i)) :: entries
        start := i + 1
        eq := n
      else if b == 61 && eq == n then
        eq := i
    pure entries.reverse
  catch _ =>
    pure []

def readProcPidPpid : IO (Nat × Nat) := do
  try
    let content ← IO.FS.readFile "/proc/self/stat"
    match parseProcStatPidPpid content with
    | some pair => pure pair
    | none => pure (1, 0)
  catch _ =>
    pure (1, 0)

def makeInitState (sandboxOpt : Option String) : IO (Except String ReplState) := do
  let found ← Leash.Sys.getcwd
  if found.isNone then
    IO.eprint ("shell-init: " ++ lostDirText)
  let normCwd := normalizePath (found.getD ".")
  let initEnv ← readProcEnviron
  let (pid, ppid) ← readProcPidPpid
  let mask ← Posix.syscall6 95 18 0 0 0 0 0
  let _ ← Posix.syscall6 95 mask 0 0 0 0 0
  let normSandbox : Except String (Option String) ←
    match sandboxOpt with
    | none => pure (.ok none)
    | some sb =>
      if hasNul sb || sb.isEmpty then
        pure (.error "invalid --sandbox directory")
      else
        let resolved := resolvePath normCwd sb
        let fp := System.FilePath.mk resolved
        let ex ← fp.pathExists
        if !ex then
          pure (.error s!"sandbox directory does not exist: {sb}")
        else
          let isD ← fp.isDir
          if !isD then
            pure (.error s!"sandbox path is not a directory: {sb}")
          else
            let real ← IO.FS.realPath fp
            pure (.ok (some (normalizePath real.toString)))
  match normSandbox with
  | .error e => pure (.error e)
  | .ok root =>
    let named := (lookupAssoc "PWD" initEnv).getD ""
    let same ← if named == normCwd then pure true
      else if !named.startsWith "/" then pure false
      else try pure ((← IO.FS.realPath named).toString == normCwd) catch _ => pure false
    let env := if same || found.isNone then initEnv else setAssoc "PWD" normCwd initEnv
    pure (.ok {
      cwd := normCwd
      env := env
      funcs := env.filterMap (fun (k, v) =>
        if k.startsWith "BASH_FUNC_" && k.endsWith "%%" && v.startsWith "() {" then some (((k.drop 10).dropEnd 2).toString, (v.drop 3).toString) else none)
      vars := []
      history := {}
      sandboxRoot := root
      initCwd := normCwd
      initEnv := initEnv
      pid := pid
      ppid := ppid
      umask := mask.toNat
      x.startUmask := mask.toNat
    })

def stripTrailingNl (s : String) : String :=
  if s.endsWith "\n" then
    let s1 := (s.dropEnd 1).toString
    if s1.endsWith "\r" then (s1.dropEnd 1).toString else s1
  else
    s

def runJsonLoop (initState : ReplState) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut state := initState
  repeat
    state := (← reapZombies).foldl noteStatus state
    let line ← stdin.getLine
    if line.isEmpty then
      break
    let clean := stripTrailingNl line
    if clean.trimAscii.toString.isEmpty then
      continue
    let t0 ← IO.monoMsNow
    match decodeReq clean with
    | .error e =>
      let t1 ← IO.monoMsNow
      let resp : WireResp := {
        ok := false
        exitCode := 2
        stdout := ""
        stderr := s!"protocol error: {e}\n"
        cwd := state.cwd
        durationMs := t1 - t0
        reset := false
      }
      stdout.putStr (frameLine resp ++ "\n")
      stdout.flush
    | .ok req =>
      let (nextState, ran) ← evalInput state req.code req.reset true true
      let (nextState, res) ← if ran.shouldExit then captureSession nextState (fun st => leaveShell (st, ran)) else pure (nextState, ran)
      state := nextState
      let t1 ← IO.monoMsNow
      let resp : WireResp := {
        ok := res.ok
        exitCode := res.exitCode
        stdout := printable res.stdout
        stderr := printable res.stderr
        cwd := state.cwd
        durationMs := t1 - t0
        reset := res.didReset
      }
      stdout.putStr (frameLine resp ++ "\n")
      stdout.flush
      if res.shouldExit then
        let code := if res.exitCode < 0 then 1 else res.exitCode.toNat
        return code.toUInt32
  let (_, res) ← captureSession state (fun st => leaveShell (st, { okRes with exitCode := state.lastExit }))
  writeErr (encode (res.stdout ++ res.stderr))
  pure 0

def emitExit (r : ReplState × EvalResult) : IO UInt32 := do
  let (_, res) ← emitRes r
  pure (if res.exitCode < 0 then 1 else res.exitCode.toNat.toUInt32)

def runCommand (s : ReplState) (terminal : Bool) (act : ReplState → IO (ReplState × EvalResult)) : IO UInt32 := do
  let (st, res) ← act (← if terminal then startSession s .command else pure s)
  let _ ← emitExit (st, { res with exitCode := 0 })
  let (st, res) ← leaveShell (st, { res with stdout := "", stderr := "" })
  let code ← emitExit (st, res)
  if terminal && st.x.abort == some 130 then dieInterrupted
  if st.x.killedBy != 0 then dieOf st.x.killedBy
  pure code

def promptInterrupted (s : ReplState) : IO (ReplState × EvalResult) := do
  let (s', res) ← evalInput s ((getTrap s "INT").getD "") false false true
  pure (setLastExit s' 130, res)

def finishRepl (s : ReplState) (last : EvalResult) : IO UInt32 := do
  let (st, res) ← leaveShell (s, { last with stdout := "", stderr := "" })
  let code ← emitExit (st, res)
  if st.x.killedBy != 0 then dieOf st.x.killedBy
  pure code

def runReplLoop (initState : ReplState) : IO UInt32 := do
  let mut state ← if initState.interactiveTty then startSession initState .nested else pure initState
  let mut last : EvalResult := okRes
  let mut buf := ""
  repeat
    state := (← reapZombies).foldl noteStatus state
    let mask := if state.x.session == .none then 0 else wakeMask state
    let (bytes, newline) ← readDelim 0 10 mask
    let line := decode bytes ++ (if newline then "\n" else "")
    if state.x.session != .none && (← takeSignal (signalBit 2)).isSome then
      let (nextState, res) ← promptInterrupted state
      state := nextState
      let _ ← emitExit (state, res)
      buf := ""
    if mask != 0 && (← pendingSignal mask).isSome then
      let (nextState, res) ← settlePrompt state
      state := nextState
      if res.shouldExit then
        last := res
        break
      let _ ← emitExit (state, res)
      buf := buf ++ line
      continue
    if line.isEmpty then
      if !buf.trimAscii.toString.isEmpty then
        let (nextState, res) ← evalInputDirect state buf
        state := nextState
        last := res
        let _ ← emitExit (state, res)
      break
    buf := if buf.isEmpty then line else buf ++ line
    if buf.trimAscii.toString.isEmpty then
      buf := ""
      continue
    if Leash.ShellParse.isIncomplete buf then
      continue
    let chunk := buf
    buf := ""
    let (nextState, res) ← evalInputDirect state chunk false true state.interactiveTty
    state := nextState
    last := res
    let _ ← emitExit (state, res)
    if res.shouldExit then break
  finishRepl state last

def runValidate : IO UInt32 := do
  let stdin ← IO.getStdin
  let stderr ← IO.getStderr
  let src ← stdin.readToEnd
  match Leash.ShellParse.parseScript src with
  | .ok _ => pure 0
  | .error e =>
    stderr.putStr s!"parse error at {e.pos}: {e.msg}\n"
    stderr.flush
    pure 2

def displayCwd (env : List (String × String)) (cwd : String) : String :=
  match lookupAssoc "HOME" env with
  | some h =>
    if !h.isEmpty && h != "/" && (cwd == h || cwd.startsWith (h ++ "/")) then
      "~" ++ String.ofList (cwd.toList.drop h.length)
    else cwd
  | none => cwd

def gitBranch (dir : String) (fuel : Nat := 4096) : IO String := do
  match fuel with
  | 0 => return ""
  | fuel' + 1 =>
    let head := System.FilePath.mk dir / ".git" / "HEAD"
    if ← head.pathExists then
      let txt ← try IO.FS.readFile head catch _ => pure ""
      let l := txt.trimAscii.toString
      let pre := "ref: refs/heads/"
      if l.startsWith pre then return String.ofList (l.toList.drop pre.length)
      else return String.ofList (l.toList.take 7)
    let parent := normalizePath (dir ++ "/..")
    if parent == dir then return "" else gitBranch parent fuel'

def promptBadge (s : ReplState) (sy : Leash.Style.Symbols) : IO String := do
  let b ← gitBranch s.cwd
  let gen ← detectHostGen
  pure (if b.isEmpty then s!"gen {gen}" else s!"{sy.branch}{b} {sy.dot} gen {gen}")

def themeOf (thPreset : Leash.Style.ThemePreset) (dark : Bool)
    (mode : Leash.Style.ColorMode) (preset : Leash.Style.SymbolPreset) : Leash.Style.Theme :=
  (Leash.Style.themeForPreset thPreset dark).withMode mode preset

def okCfgRes (out : String := "") : EvalResult :=
  { ok := true, exitCode := 0, stdout := out, stderr := "" }

def errCfgRes (msg : String) (code : Int := 1) : EvalResult :=
  { ok := false, exitCode := code, stdout := "", stderr := msg ++ "\n" }

def evalAliasCmd (cfg : LeashConfig) (args : List String) : LeashConfig × EvalResult :=
  match args with
  | [] => (cfg, okCfgRes (formatAllAliases cfg.aliases))
  | _ =>
    let rec go (c : LeashConfig) (said : List (Leash.FileRules.Stream × String)) : List String → LeashConfig × EvalResult
      | [] =>
        let ok := said.all (·.1 == .out)
        (c, { okRes with ok := ok, exitCode := if ok then 0 else 1, mixed := said.reverse })
      | a :: rest =>
        match parseAliasDef a with
        | some (k, v) =>
          go { c with aliases := setAlias c.aliases k v } said rest
        | none =>
          match lookupAlias c.aliases a with
          | some v => go c ((.out, formatAliasEntry a v ++ "\n") :: said) rest
          | none =>
            if a.contains '=' then go c ((.err, "alias: invalid alias name: " ++ a ++ "\n") :: said) rest
            else go c ((.err, "alias: " ++ a ++ ": not found\n") :: said) rest
    go cfg [] args

def evalUnaliasCmd (cfg : LeashConfig) (args : List String) : LeashConfig × EvalResult :=
  match args with
  | [] => (cfg, errCfgRes "unalias: usage: unalias [-a] name [name ...]" 2)
  | "-a" :: _ => ({ cfg with aliases := [] }, okCfgRes "")
  | names =>
    let rec go (c : LeashConfig) (errAcc : String) (bad : Bool) : List String → LeashConfig × EvalResult
      | [] =>
        if bad then (c, { ok := false, exitCode := 1, stdout := "", stderr := errAcc })
        else (c, okCfgRes "")
      | nm :: rest =>
        match lookupAlias c.aliases nm with
        | some _ => go { c with aliases := removeAlias c.aliases nm } errAcc bad rest
        | none => go c (errAcc ++ "unalias: " ++ nm ++ ": not found\n") true rest
    go cfg "" false names

def evalCompleteCmd (cfg : LeashConfig) (args : List String) : LeashConfig × EvalResult :=
  match args with
  | [] => (cfg, okCfgRes (formatAllCompletions cfg.completions))
  | cmd :: [] =>
    let ws := lookupCompletion cfg.completions cmd
    if ws.isEmpty then (cfg, errCfgRes ("complete: " ++ cmd ++ ": not found") 1)
    else (cfg, okCfgRes ("complete " ++ cmd ++ " " ++ String.intercalate " " ws ++ "\n"))
  | cmd :: words =>
    let ws := words.map stripMatchingQuotes |>.filter (fun w => !w.isEmpty)
    if ws.isEmpty then (cfg, errCfgRes "complete: usage: complete cmd word [word ...]" 2)
    else ({ cfg with completions := setCompletion cfg.completions cmd ws }, okCfgRes "")

def evalConfigBuiltin (cfg : LeashConfig) (line : String) : Option (LeashConfig × EvalResult) :=
  let t := Leash.Style.trimWs line
  if t.isEmpty then none
  else
    let words := tokenizeConfigLine t
    if words.any (fun w => w.any (fun c => c == '<' || c == '>') && !w.any (fun c => c == '\'' || c == '"' || c == '\\')) then none
    else match words with
    | "alias" :: rest => some (evalAliasCmd cfg rest)
    | "unalias" :: rest => some (evalUnaliasCmd cfg rest)
    | "complete" :: a :: rest => if a.startsWith "-" then none else some (evalCompleteCmd cfg (a :: rest))
    | _ => none

def evalThemePresetCmd (cfg : LeashConfig) (line : String) : Option (LeashConfig × EvalResult) :=
  let t := Leash.Style.trimWs line
  match tokenizeConfigLine t with
  | ["theme"] =>
    let nm := (Leash.Style.themeForPreset cfg.themePreset cfg.themeDark).name
    some (cfg, okCfgRes (nm ++ "\n"))
  | ["theme", "toggle"] =>
    let nd := !cfg.themeDark
    let nm := (Leash.Style.themeForPreset cfg.themePreset nd).name
    some ({ cfg with themeDark := nd }, okCfgRes (nm ++ "\n"))
  | ["theme", arg] =>
    match Leash.Style.parseThemeChoice arg with
    | some (p, isDark) =>
      let nm := (Leash.Style.themeForPreset p isDark).name
      some ({ cfg with themePreset := p, themeDark := isDark }, okCfgRes (nm ++ "\n"))
    | none =>
      some (cfg, errCfgRes "theme: usage: theme [mono-surge|obsidian-tint|ink-ribbon|phosphor-glass|cryo-lattice|dark|light|toggle]" 2)
  | _ => none

def loadRcConfig (baseCfg : LeashConfig) (init : ReplState) : IO (LeashConfig × ReplState × String) := do
  match resolveRcPath init.env with
  | none => pure (baseCfg, init, "")
  | some path =>
    let lines ← loadRcLines path
    let mut cfg := baseCfg
    let mut st := init
    let mut outAcc := ""
    for line in lines do
      let act := parseRcLine line
      let (cfg', envOpt, cmdOpt) := applyRcAction cfg act
      cfg := cfg'
      match envOpt with
      | some (k, v) =>
        st := setEnvVar st k v
      | none => pure ()
      match cmdOpt with
      | some cmd =>
        let prevHist := st.history
        let (st', res) ← evalInput st cmd false false
        st := { st' with history := prevHist }
        if !res.stdout.isEmpty then
          outAcc := outAcc ++ res.stdout
      | none => pure ()
    pure (cfg, { st with themeDark := cfg.themeDark }, outAcc)

def runCmdWithConfig (initState : ReplState) (cmd : String) : IO (ReplState × EvalResult) := do
  if !hasConfigBuiltinStmt cmd then
    evalInputStream initState cmd false false
  else
    let stmts := splitConfigStmts cmd
    let mut cfg := configFromEnv initState.env
    let mut st := initState
    let mut lastExit : Int := 0
    let mut lastOk := true
    let mut shouldExit := false
    for stmt in stmts do
      if shouldExit then break
      match evalConfigBuiltin cfg stmt with
      | some (cfg', res) =>
        cfg := cfg'
        let (_, res) ← emitRes (st, res) [(stmt.trimAscii.toString.splitOn " ").headD ""]
        lastExit := res.exitCode
        lastOk := res.ok
        st := setLastExit st res.exitCode
      | none =>
        let expanded := expandAlias cfg.aliases stmt
        let (st', res) ← evalInputStream { st with aliases := cfg.aliases } expanded false
        st := st'
        cfg := { cfg with aliases := st'.aliases }
        lastExit := res.exitCode
        lastOk := res.ok
        shouldExit := res.shouldExit
    pure (st, { ok := lastOk, exitCode := lastExit, stdout := "", stderr := "", shouldExit := shouldExit })

def runHooks (st : ReplState) (name : String) (args : List String) : IO (ReplState × String) := do
  let mut cur := st
  let mut out := ""
  for fn in hookFns st name do
    let (c, r) ← evalArgv cur cur.env (fn :: args) none
    cur := c
    out := out ++ r.stdout ++ r.stderr
  pure (setLastExit cur st.lastExit, out)

def runPrecmd (st : ReplState) : IO (ReplState × String) := do
  let (s1, o1) ← runHooks st "precmd" []
  let mut cur := s1
  let mut out := o1
  for pc in arrayVals s1 "PROMPT_COMMAND" do
    if !pc.trimAscii.isEmpty then
      let (c, r) ← evalInput cur pc false false
      cur := c
      out := out ++ r.stdout ++ r.stderr
  pure (setLastExit cur st.lastExit, out)

def promptFnOut (st : ReplState) (var : String) : IO (ReplState × Option String) := do
  match getShellVar st var with
  | some fn =>
    if (getFunc st fn).isNone then return (st, none)
    let (c, r) ← evalArgv st st.env [fn] none
    pure (setLastExit c st.lastExit, some (trimTrailingNewlines r.stdout))
  | none => pure (st, none)

def pluginFiles (env : List (String × String)) : IO (List String) := do
  let base := match Leash.Tty.envVal env "XDG_CONFIG_HOME" with
    | some x => x
    | none => ((Leash.Tty.envVal env "HOME").getD "") ++ "/.config"
  let mut acc : List String := []
  for sub in ["rc.d", "plugins"] do
    let dir := base ++ "/leash/" ++ sub
    let entries ← try (System.FilePath.mk dir).readDir catch _ => pure #[]
    let names := (entries.toList.filter (fun e => e.fileName.endsWith ".sh")).map (·.fileName)
    for n in sortStrings names do
      let p := dir ++ "/" ++ n
      if !(← (System.FilePath.mk p).isDir) then acc := acc ++ [p]
  pure acc

def editHooksFor (stRef : IO.Ref ReplState) (st : ReplState) (top : Nat → String) (rp : String) : Leash.Tty.EditHooks :=
  { binds := st.x.keyBinds.map (·.1)
    runBind := fun key buf cur => do
      let s0 ← stRef.get
      match s0.x.keyBinds.find? (·.1 == key) with
      | none => pure (buf, cur, "")
      | some (_, _, cmd) =>
        let s1 := assignShellVar (assignShellVar s0 "READLINE_LINE" (String.ofList buf)) "READLINE_POINT" (toString cur)
        let (s2, r) ← evalInput s1 cmd false false
        stRef.set (setLastExit s2 s0.lastExit)
        let nb := ((getShellVar s2 "READLINE_LINE").getD (String.ofList buf)).toList
        let nc := ((getShellVar s2 "READLINE_POINT").bind String.toNat?).getD nb.length
        pure (nb, nc, r.stdout ++ r.stderr)
    compFor := fun c => (assocGet c st.x.compSpecs).isSome
    runComp := fun cmd words cword line point => do
      let s0 ← stRef.get
      match assocGet cmd s0.x.compSpecs with
      | none => pure []
      | some fn =>
        let s1 := unsetArray (setArrayList s0 "COMP_WORDS" words) "COMPREPLY"
        let s2 := assignShellVar (assignShellVar (assignShellVar s1 "COMP_CWORD" (toString cword)) "COMP_LINE" line) "COMP_POINT" (toString point)
        let curW := (words[cword]?).getD ""
        let prevW := if cword == 0 then "" else (words[cword - 1]?).getD ""
        let (s3, _) ← evalArgv s2 s2.env [fn, cmd, curW, prevW] none
        stRef.set (setLastExit s3 s0.lastExit)
        pure (arrayVals s3 "COMPREPLY")
    top := top
    rprompt := rp }

def bannerFor (mode : Leash.Config.BannerMode) (t : Leash.Style.Theme) (width : Nat) : IO String := do
  match mode with
  | .none => pure ""
  | .left =>
    let gen ← detectHostGen
    let host ← readFirstLineOrDefault "/etc/hostname" "unknown"
    let kernel ← readFirstLineOrDefault "/proc/version" "unknown"
    pure (Leash.Render.renderBanner t versionStr (Leash.Render.shortKernel kernel) gen host width)
  | .center =>
    let gen ← detectHostGen
    let host ← readFirstLineOrDefault "/etc/hostname" "unknown"
    let kernel ← readFirstLineOrDefault "/proc/version" "unknown"
    pure (Leash.Render.renderBannerCentered t versionStr (Leash.Render.shortKernel kernel) gen host width)

def startupHead (mode : Leash.Config.BannerMode) (t : Leash.Style.Theme) (stRef : IO.Ref ReplState)
    (tail : String) (width : Nat) : IO String := do
  let b ← bannerFor mode t width
  let s0 ← stRef.get
  let (s1, fo) ← promptFnOut { setEnvVar s0 "LEASH_COLS" (toString width) with interactiveTty := false } "LEASH_BANNER_FN"
  stRef.set { s1 with interactiveTty := s0.interactiveTty }
  let f := match fo with
    | some o => if o.isEmpty then "" else Leash.Render.clipBlock t o width ++ "\n"
    | none => ""
  pure (b ++ f ++ tail)

def demoCommands : List String := [
  "FOO=\"LeanOS 4.35\" && echo \"ready: $FOO\" | tr a-z A-Z",
  "ls -la LeanOS/X86",
  "stat lakefile.lean",
  "grep -n simd16 LeanOS/X86/Verify.lean",
  "gen",
  "echo 'unterminated",
  "grep zz_no_such_symbol lakefile.lean"
]

def runDemo (thPreset : Leash.Style.ThemePreset) (dark : Bool) (mode : Leash.Style.ColorMode)
    (preset : Leash.Style.SymbolPreset) (init : ReplState) : IO UInt32 := do
  let t := themeOf thPreset dark mode preset
  let width ← Leash.Tty.termWidth
  let out := fun (s : String) => Leash.Tty.putOut s
  out (← bannerFor .left t width)
  out "\n"
  let mut st := { init with themeDark := dark }
  let mut lastExit : Int := 0
  let mut dur : Nat := 0
  for cmd in demoCommands do
    let badge ← promptBadge st t.sy
    out (Leash.Render.renderPrompt t (displayCwd st.env st.cwd) badge lastExit dur width ++
      Leash.Highlight.highlightCmd t cmd ++ "\n")
    let t0 ← IO.monoNanosNow
    let (st', res) ← evalInput st cmd
    let t1 ← IO.monoNanosNow
    st := st'
    lastExit := res.exitCode
    dur := (t1 - t0) / 1000
    out (← Leash.Render.renderResultIO t st.cwd cmd res width)
    out "\n"
  let badge ← promptBadge st t.sy
  out (Leash.Render.renderPrompt t (displayCwd st.env st.cwd) badge lastExit dur width ++ "\n")
  pure 0

def runInteractive (init : ReplState) (cliTheme : Option String) (cliSymbols : Option Leash.Style.SymbolPreset)
    (mode : Leash.Style.ColorMode) (term : Option String) (osc : Bool) : IO UInt32 := do
  let out := fun (s : String) => Leash.Tty.putOut s
  let w0 ← Leash.Tty.termWidth
  let initW := { setEnvVar (← startSession init .nested) "LEASH_COLS" (toString w0) with x.hooks := true }
  let baseCfg0 := configFromEnv initW.env
  let baseCfg := { baseCfg0 with aliases := initW.aliases }
  let (rcCfg, rcSt0, rcOut0) ← loadRcConfig baseCfg initW
  let mut rcSt := rcSt0
  let mut rcOut := rcOut0
  for pth in ← pluginFiles rcSt0.env do
    let (s', r) ← evalSource rcSt pth [] none
    rcSt := s'
    rcOut := rcOut ++ r.stdout ++ r.stderr
  let mut cfg :=
    match cliTheme.bind Leash.Style.parseThemeChoice with
    | some (p, isDark) => { rcCfg with themePreset := p, themeDark := isDark }
    | none => rcCfg
  let presetOf (c : LeashConfig) : Leash.Style.SymbolPreset :=
    let envSym := c.symbols.map (fun s => match s with | .ascii => "ascii" | .unicode => "unicode")
      |>.orElse (fun _ => Leash.Style.resolveEnvSymbols (getEnvVar rcSt "LEASH_SYMBOLS") (getEnvVar rcSt "LEAN_REPL_SYMBOLS"))
    Leash.Style.resolveSymbolPreset cliSymbols envSym term
  let histPathOpt := Leash.Tty.historyPath rcSt.env
  let loadedHist ← match histPathOpt with
    | some hp => Leash.Tty.loadHistory hp cfg.histSize cfg.histControl
    | none => pure []
  let isTtyNow ← Leash.Tty.isInteractiveTty
  let mut interactiveHist := loadedHist
  let mut st := setHistoryEntries { rcSt with themeDark := cfg.themeDark, interactiveTty := isTtyNow } loadedHist
  let mut lastExit : Int := 0
  let mut dur : Nat := 0
  let mut first := true
  repeat
    let preset := presetOf cfg
    let t := themeOf cfg.themePreset cfg.themeDark mode preset
    let _ ← Leash.Tty.nativePollWinch
    let wTop ← Leash.Tty.termWidth
    st := setEnvVar st "LEASH_COLS" (toString wTop)
    let hRef ← IO.mkRef st
    let shown ← if first then startupHead cfg.bannerMode t hRef rcOut wTop else pure ""
    st ← hRef.get
    if !shown.isEmpty then out shown
    let (stP, preOut) ← runPrecmd st
    if !preOut.isEmpty then out preOut
    let (stF, custom) ← promptFnOut stP "LEASH_PROMPT_FN"
    let (stR, rpOpt) ← promptFnOut stF "LEASH_RPROMPT_FN"
    st := stR
    let width ← Leash.Tty.termWidth
    let badge ← promptBadge st t.sy
    let markA := Leash.Style.osc133Mark osc "A"
    let cwdD := displayCwd st.env st.cwd
    let (topFn, p2) : (Nat → String) × String :=
      match custom with
      | some c =>
        let ls := c.splitOn "\n"
        let topS := String.intercalate "\n" ls.dropLast
        (fun _ => topS, ls.getLast?.getD "")
      | none => (fun w => Leash.Render.promptTop t cwdD badge lastExit dur w, Leash.Render.promptLine2 t lastExit)
    let topNow := topFn width
    out ("\n" ++ markA ++ (if topNow.isEmpty then "" else topNow ++ "\n"))
    let stRef ← IO.mkRef st
    let tail := rcOut ++ preOut
    let hk := { editHooksFor stRef st topFn (rpOpt.getD "") with
      head := if first then shown ++ preOut else ""
      reHead := startupHead cfg.bannerMode t stRef tail
      wake := wakeMask st
      children := pendingSubs <$> stRef.get
      settle := do stRef.set (← settleJobs (← stRef.get))
      drop := dropMask st }
    let lineOpt ← Leash.Tty.readLineInteractive t p2 st.env interactiveHist st.cwd width osc cfg.aliases cfg.completions hk
    first := false
    st := (← reapZombies).foldl noteStatus (← stRef.get)
    match lineOpt with
    | none => break
    | some line =>
      if line == Leash.Tty.signalMark then
        let (st', res) ← settlePrompt st
        st := st'
        out (printable (res.stdout ++ res.stderr))
        if res.shouldExit then return ← finishRepl st res
        continue
      if line == Leash.Tty.interruptMark then
        let (st', res) ← promptInterrupted st
        st := st'
        lastExit := 130
        out (printable (res.stdout ++ res.stderr))
        continue
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then continue
      let (stX, preX) ← runHooks st "preexec" [line]
      st := stX
      if !preX.isEmpty then out preX
      let prevHist := interactiveHist
      let nextHist := recordHistory cfg.histSize cfg.histControl prevHist line
      if nextHist != prevHist then
        match histPathOpt with
        | some hp =>
          if cfg.histControl == .eraseDups || prevHist.length >= cfg.histSize then
            Leash.Tty.saveHistory hp nextHist cfg.histSize
          else
            Leash.Tty.appendHistory hp line
        | none => pure ()
      if trimmed == "clear" && t.mode != .none then
        out (Leash.Style.esc ++ "H" ++ Leash.Style.esc ++ "2J")
      out (Leash.Style.osc633Command osc line ++ Leash.Style.osc133Mark osc "C")
      let t0 ← IO.monoNanosNow
      let cfgRes := (evalConfigBuiltin cfg line).orElse (fun _ => evalThemePresetCmd cfg line)
      match cfgRes with
      | some (cfg', res) =>
        let t1 ← IO.monoNanosNow
        cfg := cfg'
        interactiveHist := nextHist
        st := setHistoryEntries { setLastExit st res.exitCode with themeDark := cfg.themeDark } nextHist
        lastExit := res.exitCode
        dur := (t1 - t0) / 1000
        let t' := themeOf cfg.themePreset cfg.themeDark mode (presetOf cfg)
        out (← Leash.Render.renderResultIO t' st.cwd line res width)
        out (Leash.Style.osc133Mark osc s!"D;{res.exitCode}")
      | none =>
        let expanded := expandAlias cfg.aliases line
        let (st', raw) ← evalInput { st with aliases := cfg.aliases } expanded false false true
        cfg := { cfg with aliases := st'.aliases }
        let res := { raw with stdout := printable raw.stdout, stderr := printable raw.stderr }
        let t1 ← IO.monoNanosNow
        let finalHist := if res.didReset && trimmed == "reset" then [] else nextHist
        interactiveHist := finalHist
        st := setHistoryEntries st' finalHist
        lastExit := res.exitCode
        dur := (t1 - t0) / 1000
        if res.shouldExit then
          out (Leash.Style.osc133Mark osc s!"D;{res.exitCode}")
          return ← finishRepl st res
        out (← Leash.Render.renderResultIO (themeOf cfg.themePreset cfg.themeDark mode (presetOf cfg)) st.cwd expanded res width)
        out (Leash.Style.osc133Mark osc s!"D;{res.exitCode}")
  finishRepl st { okRes with exitCode := lastExit }

structure CliOpts where
  jsonMode : Bool := false
  replMode : Bool := false
  validateMode : Bool := false
  loginMode : Bool := false
  forceInteractive : Bool := false
  errexitFlag : Bool := false
  nounsetFlag : Bool := false
  sandbox : Option String := none
  cmd : Option String := none
  scriptFile : Option String := none
  allexportFlag : Bool := false
  noclobberFlag : Bool := false
  arg0 : Option String := none
  stdinArgs : Bool := false
  posArgs : List String := []
  showHelp : Bool := false
  showVersion : Bool := false
  theme : Option String := none
  symbols : Option Leash.Style.SymbolPreset := none
  demo : Option String := none

def parseShortFlags (cs : List Char) (opts : CliOpts) : Option (CliOpts × Bool) :=
  cs.foldl (fun acc ch =>
    match acc with
    | none => none
    | some (o, needCmd) =>
      match ch with
      | 'l' => some ({ o with loginMode := true }, needCmd)
      | 'i' => some ({ o with forceInteractive := true }, needCmd)
      | 's' => some ({ o with stdinArgs := true }, needCmd)
      | 'a' => some ({ o with allexportFlag := true }, needCmd)
      | 'C' => some ({ o with noclobberFlag := true }, needCmd)
      | 'e' => some ({ o with errexitFlag := true }, needCmd)
      | 'u' => some ({ o with nounsetFlag := true }, needCmd)
      | 'c' => some (o, true)
      | 'h' => some ({ o with showHelp := true }, needCmd)
      | _ => none) (some (opts, false))

def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--help" :: rest, opts => parseArgs rest { opts with showHelp := true }
  | "--version" :: rest, opts => parseArgs rest { opts with showVersion := true }
  | "--login" :: rest, opts => parseArgs rest { opts with loginMode := true }
  | "--posix" :: rest, opts => parseArgs rest opts
  | "--repl" :: rest, opts => parseArgs rest { opts with replMode := true }
  | "--validate" :: rest, opts => parseArgs rest { opts with validateMode := true }
  | "--json" :: rest, opts => parseArgs rest { opts with jsonMode := true }
  | "--sandbox" :: dir :: rest, opts => parseArgs rest { opts with sandbox := some dir }
  | "--sandbox" :: [], _ => .error "missing directory after --sandbox"
  | "--theme" :: th :: rest, opts =>
    match Leash.Style.parseThemeChoice th with
    | some _ => parseArgs rest { opts with theme := some th }
    | none => .error s!"invalid theme: {th} (expected mono-surge|obsidian-tint|ink-ribbon|phosphor-glass|cryo-lattice|dark|light)"
  | "--theme" :: [], _ => .error "missing value after --theme"
  | "--symbols" :: sy :: rest, opts =>
    match Leash.Style.parseSymbolPreset sy with
    | some p => parseArgs rest { opts with symbols := some p }
    | none => .error s!"invalid symbols preset: {sy} (expected ascii|unicode)"
  | "--symbols" :: [], _ => .error "missing value after --symbols"
  | "--demo" :: th :: rest, opts =>
    match Leash.Style.parseThemeChoice th with
    | some _ => parseArgs rest { opts with demo := some th }
    | none => .error s!"invalid demo theme: {th} (expected mono-surge|obsidian-tint|ink-ribbon|phosphor-glass|cryo-lattice|dark|light)"
  | "--demo" :: [], opts => .ok { opts with demo := some "mono-surge" }
  | "--" :: [], opts => .ok opts
  | "--" :: file :: rest, opts => .ok (if opts.stdinArgs then { opts with posArgs := file :: rest } else { opts with scriptFile := some file, posArgs := rest })
  | flag :: rest, opts =>
    match flag.toList with
    | '-' :: ch1 :: chRest =>
      if ch1 == '-' then .error s!"unknown argument: {flag}"
      else
        match parseShortFlags (ch1 :: chRest) opts with
        | none => .error s!"unknown argument: {flag}"
        | some (opts', true) =>
          match rest with
          | [] => .error "missing command after -c"
          | c :: [] => .ok { opts' with cmd := some c }
          | c :: arg0 :: pArgs => .ok { opts' with cmd := some c, arg0 := some arg0, posArgs := pArgs }
        | some (opts', false) => parseArgs rest opts'
    | _ => .ok (if opts.stdinArgs then { opts with posArgs := flag :: rest } else { opts with scriptFile := some flag, posArgs := rest })

def sourceEtcProfile (st : ReplState) : IO ReplState := do
  try
    let fp := System.FilePath.mk "/etc/profile"
    if !(← fp.pathExists) then return st
    let savedTty := st.interactiveTty
    let (st', _) ← evalInput { st with interactiveTty := false } ". /etc/profile" false false
    pure { st' with interactiveTty := savedTty, lastExit := 0 }
  catch _ =>
    pure st

theorem parseArgs_login_short :
    (parseArgs ["-l"] {}).map (·.loginMode) = .ok true := rfl

theorem parseArgs_login_long :
    (parseArgs ["--login"] {}).map (·.loginMode) = .ok true := rfl

theorem parseArgs_lc_bundle :
    (parseArgs ["-lc", "echo ok"] {}).map (fun o => (o.loginMode, o.cmd)) = .ok (true, some "echo ok") := rfl

theorem parseArgs_c_with_posargs :
    (parseArgs ["-c", "echo $1", "sh", "hi"] {}).map (fun o => (o.cmd, o.posArgs)) = .ok (some "echo $1", ["hi"]) := rfl

def rawArgs (args : List String) : IO (String × List String) := do
  try
    let bytes ← IO.FS.readBinFile "/proc/self/cmdline"
    let name := decode (bytes.extract 0 ((bytes.findIdx? (· == 0)).getD bytes.size))
    if (String.fromUTF8? bytes).isSome then return (name, args)
    let mut parts : List String := []
    let mut start := 0
    for i in [0:bytes.size] do
      if bytes.get! i == 0 then
        parts := decode (bytes.extract start i) :: parts
        start := i + 1
    pure (name, (parts.take args.length).reverse)
  catch _ =>
    pure ("leash", args)

def main (argv : List String) : IO UInt32 := do
  let (invoked, args) ← rawArgs argv
  defaultSigpipe
  let stderr ← IO.getStderr
  let stdout ← IO.getStdout
  match parseArgs args {} with
  | .error e =>
    stderr.putStr s!"leash: {e}\n"
    pure 2
  | .ok opts =>
    if opts.showVersion then
      stdout.putStr (versionStr ++ "\n")
      return 0
    if opts.showHelp then
      stdout.putStr cliHelpStr
      return 0
    if opts.validateMode then
      return ← runValidate
    let quitOff := !(← ignoredAtStart 3)
    if quitOff then
      let _ ← Posix.signal 3 1
    match ← makeInitState opts.sandbox with
    | .error e =>
      stderr.putStr s!"leash: {e}\n"
      pure 2
    | .ok initState0 =>
      let isLogin := opts.loginMode || invoked.startsWith "-"
      let initState1 := { initState0 with
        errexit := opts.errexitFlag
        nounset := opts.nounsetFlag
        posArgs := opts.posArgs
        x.arg0 := (opts.arg0 <|> opts.scriptFile).getD invoked
        x.allexport := opts.allexportFlag
        x.noclobber := opts.noclobberFlag
        x.inputFlag := if opts.cmd.isSome then "c" else if opts.scriptFile.isSome then "" else "s"
        x.quitOff := quitOff }
      let initState ← if isLogin && !opts.jsonMode && !opts.replMode then
          sourceEtcProfile initState1
        else
          pure initState1
      match opts.cmd with
      | some c =>
        let isTty ← Leash.Tty.isInteractiveTty
        runCommand { initState with interactiveTty := isTty, x.oneShot := true } isTty fun s => runCmdWithConfig s c
      | none =>
        match opts.scriptFile with
        | some path =>
          try
            let src := decode (← IO.FS.readBinFile (System.FilePath.mk path))
            runCommand initState (← Leash.Tty.isInteractiveTty) fun s => evalInputStream s src false false
          catch e =>
            stderr.putStr s!"leash: {path}: {e}\n"
            pure 127
        | none =>
          if opts.jsonMode then
            runJsonLoop initState
          else if opts.replMode then
            runReplLoop initState
          else
            let isTty ← Leash.Tty.isInteractiveTty
            let noColor := getEnvVar initState "NO_COLOR"
            let term := getEnvVar initState "TERM"
            let colorterm := getEnvVar initState "COLORTERM"
            let envSymbols := Leash.Style.resolveEnvSymbols (getEnvVar initState "LEASH_SYMBOLS") (getEnvVar initState "LEAN_REPL_SYMBOLS")
            let mode := Leash.Style.resolveColorMode isTty opts.replMode opts.jsonMode noColor term colorterm
            let preset := Leash.Style.resolveSymbolPreset opts.symbols envSymbols term
            let osc := Leash.Style.shouldEmitOsc133 isTty opts.replMode opts.jsonMode term
            match opts.demo with
            | some th =>
              let (dp, ddark) := Leash.Style.resolveThemePreset (some th) (getEnvVar initState "LEASH_THEME")
              runDemo dp ddark mode preset initState
            | none =>
              if (mode != .none && isTty) || (opts.forceInteractive && isTty) then
                runInteractive initState opts.theme opts.symbols mode term osc
              else
                runReplLoop { initState with interactiveTty := isTty }
