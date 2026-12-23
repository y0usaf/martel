import Leash.Theme
import Leash.Highlight
import Leash.Path
import Leash.Complete
import Leash.Config
import Leash.ShellParse
import Leash.Sys

namespace Leash.Tty

open Leash.Style
open Leash.Highlight
open Leash.Complete

def runInherit (cmd : String) (args : Array String) : IO UInt32 := do
  try
    let child ← IO.Process.spawn { cmd := cmd, args := args, stdin := .inherit, stdout := .inherit, stderr := .inherit }
    child.wait
  catch _ => pure 127

def runCapture (cmd : String) (args : Array String) : IO (UInt32 × String) := do
  try
    let child ← IO.Process.spawn { cmd := cmd, args := args, stdin := .inherit, stdout := .piped, stderr := .null }
    let out ← child.stdout.readToEnd
    let code ← child.wait
    pure (code, out)
  catch _ => pure (127, "")

def isInteractiveTty : IO Bool := do
  if !(← (← IO.getStdin).isTty) then return false
  (← IO.getStdout).isTty

@[noinline] def nativeTermCols : IO Nat := do
  let x ← IO.monoMsNow
  pure (x - x)

@[noinline] def nativePollWinch : IO Bool := do
  let x ← IO.monoMsNow
  pure (x == 0 && x != 0)

@[noinline] def nativeReadByte : IO Nat := do
  let bs ← (← IO.getStdin).read 1
  if bs.size == 0 then pure 256 else pure (bs.get! 0).toNat

def termWidth : IO Nat := do
  let n ← nativeTermCols
  if n > 0 then return n
  match (← IO.getEnv "COLUMNS").bind String.toNat? with
  | some c => pure (if c < 40 then 40 else c)
  | none => pure 80

def putOut (s : String) : IO Unit := do
  let o ← IO.getStdout
  o.putStr s
  o.flush

def envVal (env : List (String × String)) (k : String) : Option String :=
  match env.find? (fun p => p.1 == k) with
  | some (_, v) => if v.isEmpty then none else some v
  | none => none

def historyPath (env : List (String × String)) : Option String :=
  match envVal env "XDG_STATE_HOME" with
  | some xdg => some (xdg ++ "/leash/history")
  | none =>
    match envVal env "HOME" with
    | some h => some (h ++ "/.local/state/leash/history")
    | none => none

def recordHistoryRev (ctrl : Leash.Config.HistControl) (histRev : List String) (line : String) : List String :=
  if Leash.Config.isBlankStr line then histRev
  else
    let skipSpace := (ctrl == .ignoreSpace || ctrl == .ignoreBoth) && Leash.Config.isLeadingSpace line
    let skipDup := (ctrl == .ignoreDups || ctrl == .ignoreBoth) && histRev.head? == some line
    if skipSpace || skipDup then histRev
    else
      let base := if ctrl == .eraseDups then histRev.filter (· != line) else histRev
      line :: base

def loadHistory (path : String) (maxSize : Nat := Leash.Config.defaultHistSize)
    (ctrl : Leash.Config.HistControl := .ignoreBoth) : IO (List String) := do
  try
    let txt ← IO.FS.readFile (System.FilePath.mk path)
    let lines := (txt.splitOn "\n").map (fun l =>
      if l.endsWith "\r" then (l.dropEnd 1).toString else l)
    let recordedRev := lines.foldl (fun acc l => recordHistoryRev ctrl acc l) []
    pure ((recordedRev.take maxSize).reverse)
  catch _ => pure []

def saveHistory (path : String) (hist : List String) (maxSize : Nat := Leash.Config.defaultHistSize) : IO Unit := do
  try
    let fp := System.FilePath.mk path
    match fp.parent with
    | some dir => IO.FS.createDirAll dir
    | none => pure ()
    let trimmed := Leash.Config.trimHistory maxSize hist
    let content := if trimmed.isEmpty then "" else String.intercalate "\n" trimmed ++ "\n"
    IO.FS.writeFile fp content
  catch _ => pure ()

def appendHistory (path : String) (line : String) : IO Unit := do
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty then return ()
  try
    let fp := System.FilePath.mk path
    match fp.parent with
    | some dir => IO.FS.createDirAll dir
    | none => pure ()
    let h ← IO.FS.Handle.mk fp IO.FS.Mode.append
    h.putStr (line ++ "\n")
    h.flush
  catch _ => pure ()

structure LineSt where
  buf : List Char := []
  cur : Nat := 0
  hidx : Nat := 0
  draft : List Char := []
  menu : MenuState := {}
  searching : Bool := false
  searchQuery : List Char := []
  searchSkip : Nat := 0
  searchSavedBuf : List Char := []
  searchSavedCur : Nat := 0

structure EditHooks where
  binds : List String := []
  runBind : String → List Char → Nat → IO (List Char × Nat × String) := fun _ b c => pure (b, c, "")
  compFor : String → Bool := fun _ => false
  runComp : String → List String → Nat → String → Nat → IO (List String) := fun _ _ _ _ _ => pure []
  top : Nat → String := fun _ => ""
  rprompt : String := ""
  head : String := ""
  reHead : Nat → IO String := fun _ => pure ""
  wake : Nat := 0
  children : IO (List Nat) := pure []
  settle : IO Unit := pure ()
  drop : Nat := 0

def suggestion (history : List String) (buf : List Char) : List Char :=
  if buf.isEmpty then []
  else
    match history.reverse.find? (fun h => buf.isPrefixOf h.toList && h.length > buf.length) with
    | some h => h.toList.drop buf.length
    | none => []

def findHistMatch (query : String) (skip : Nat) : List String → Option String
  | [] => none
  | h :: rest =>
    if containsSub h query then
      match skip with
      | 0 => some h
      | k + 1 => findHistMatch query k rest
    else findHistMatch query skip rest

def reverseSearch (history : List String) (query : String) (skip : Nat) : Option String :=
  if query.isEmpty then
    match history.reverse.drop skip with
    | h :: _ => some h
    | [] => none
  else
    findHistMatch query skip history.reverse

def searchPrompt (t : Theme) (query : String) (matched : Option String) : String :=
  let lbl := match matched with
    | some _ => "(reverse-i-search)'" ++ query ++ "': "
    | none => "(failed reverse-i-search)'" ++ query ++ "': "
  let body := match matched with
    | some m => highlightCmd t m
    | none => ""
  t.paint t.muted lbl ++ body

def goUp (rows : Nat) : { s : String // rows = 0 → s = "" } :=
  if h : rows = 0 then ⟨"", fun _ => rfl⟩ else ⟨esc ++ toString rows ++ "A", fun e => absurd e h⟩

def zeroRanges : List (Nat × Nat) :=
  [(0x483, 0x489), (0x591, 0x5BD), (0x610, 0x61A), (0x64B, 0x65F), (0xE31, 0xE31), (0xE34, 0xE3A), (0xE47, 0xE4E),
   (0x1AB0, 0x1AFF), (0x1DC0, 0x1DFF), (0x200B, 0x200F), (0x20D0, 0x20F0), (0xFE00, 0xFE0F), (0xFE20, 0xFE2F), (0xE0000, 0xE01EF)]

def wideSymbols : List (Nat × Nat) :=
  [(0x231A, 0x231B), (0x2329, 0x232A), (0x23E9, 0x23EC), (0x23F0, 0x23F0), (0x23F3, 0x23F3), (0x25FD, 0x25FE), (0x2614, 0x2615),
   (0x2630, 0x2637), (0x2648, 0x2653), (0x267F, 0x267F), (0x268A, 0x268F), (0x2693, 0x2693), (0x26A1, 0x26A1), (0x26AA, 0x26AB),
   (0x26BD, 0x26BE), (0x26C4, 0x26C5), (0x26CE, 0x26CE), (0x26D4, 0x26D4), (0x26EA, 0x26EA), (0x26F2, 0x26F3), (0x26F5, 0x26F5),
   (0x26FA, 0x26FA), (0x26FD, 0x26FD), (0x2705, 0x2705), (0x270A, 0x270B), (0x2728, 0x2728), (0x274C, 0x274C), (0x274E, 0x274E),
   (0x2753, 0x2755), (0x2757, 0x2757), (0x2795, 0x2797), (0x27B0, 0x27B0), (0x27BF, 0x27BF), (0x2B1B, 0x2B1C), (0x2B50, 0x2B50),
   (0x2B55, 0x2B55), (0x1F004, 0x1F004), (0x1F0CF, 0x1F0CF), (0x1F18E, 0x1F18E), (0x1F191, 0x1F19A), (0x1F200, 0x1F320),
   (0x1F32D, 0x1F335), (0x1F337, 0x1F37C), (0x1F37E, 0x1F393), (0x1F3A0, 0x1F3CA), (0x1F3CF, 0x1F3D3), (0x1F3E0, 0x1F3F0),
   (0x1F3F4, 0x1F3F4), (0x1F3F8, 0x1F43E), (0x1F440, 0x1F440), (0x1F442, 0x1F4FC), (0x1F4FF, 0x1F53D), (0x1F54B, 0x1F54E),
   (0x1F550, 0x1F567), (0x1F57A, 0x1F57A), (0x1F595, 0x1F596), (0x1F5A4, 0x1F5A4), (0x1F5FB, 0x1F64F), (0x1F680, 0x1F6C5),
   (0x1F6CC, 0x1F6CC), (0x1F6D0, 0x1F6D2), (0x1F6D5, 0x1F6DF), (0x1F6EB, 0x1F6EC), (0x1F6F4, 0x1F6FC), (0x1F7E0, 0x1F7F0),
   (0x1F90C, 0x1F93A), (0x1F93C, 0x1F945), (0x1F947, 0x1F9FF), (0x1FA70, 0x1FAF8)]

def cols (c : Char) : Nat :=
  let n := c.toNat
  let within := fun (r : Nat × Nat) => r.1 ≤ n && n ≤ r.2
  if zeroRanges.any within then 0
  else if (0x2300 ≤ n && n < 0x2C00) || (0x1F000 ≤ n && n < 0x1FB00) then if wideSymbols.any within then 2 else 1
  else charWidth c

theorem cols_le_two (c : Char) : cols c ≤ 2 := by
  have : charWidth c ≤ 2 := by
    unfold charWidth
    repeat' split
    all_goals omega
  unfold cols
  extract_lets
  repeat' split
  all_goals omega

def step (w : Nat) (p : Nat × Nat) (c : Char) : Nat × Nat :=
  if cols c == 0 then p else if p.2 + cols c > w then (p.1 + 1, cols c) else (p.1, p.2 + cols c)

theorem step_fits (w : Nat) (p : Nat × Nat) (c : Char) (hw : 2 ≤ w) (hp : p.2 ≤ w) : (step w p c).2 ≤ w := by
  have := cols_le_two c
  unfold step
  repeat' split
  all_goals omega

theorem steps_fit (w : Nat) (cs : List Char) (p : Nat × Nat) (hw : 2 ≤ w) (hp : p.2 ≤ w) : (cs.foldl (step w) p).2 ≤ w := by
  induction cs generalizing p with
  | nil => exact hp
  | cons c _ ih => exact ih (step w p c) (step_fits w p c hw hp)

def place (w : Nat) (s : String) (next : List Char) : { p : Nat × Nat // 2 ≤ w → p.2 < w } :=
  let d := (next.find? (cols · != 0)).getD ' '
  let q := step w ((stripAnsiList s.toList).foldl (step w) (0, 0)) d
  ⟨(q.1, q.2 - cols d), fun hw => by
    have hd : cols d ≠ 0 := by
      cases h : next.find? (cols · != 0) with
      | none => simp only [d, h, Option.getD_none]; decide
      | some x => simpa [d, h] using List.find?_some h
    have : q.2 ≤ w := step_fits w _ d hw (steps_fit w _ (0, 0) hw (Nat.zero_le w))
    show q.2 - cols d < w
    omega⟩

def clip (w lo hi : Nat) : Nat × Nat → Bool → (cs : List Char) → { r : List Char // r.Sublist cs }
  | _, _, [] => ⟨[], .slnil⟩
  | p, inEsc, c :: cs =>
    if inEsc || c == '\x1b' then
      let r := clip w lo hi p (!c.isAlpha) cs
      ⟨c :: r.val, r.property.cons_cons c⟩
    else
      let q := step w p c
      let r := clip w lo hi q false cs
      if lo ≤ q.1 && q.1 < hi then ⟨c :: r.val, r.property.cons_cons c⟩ else ⟨r.val, r.property.cons c⟩

structure Drawn where
  back : Nat := 0
  tall : Nat := 0
  pre : String := ""
  rest : List Char := []

def redraw (t : Theme) (p2 : String) (history : List String) (width : Nat) (st : LineSt) (rp : String) (old : Drawn) : IO Drawn := do
  let mut head := p2
  let mut body := ""
  let mut pre := ""
  let mut rest : List Char := []
  let mut menuLines : List String := []
  if st.searching then
    let q := String.ofList st.searchQuery
    let matched := reverseSearch history q st.searchSkip
    head := ""
    body := (searchPrompt t q matched).replace "\t" " "
    pre := body
  else
    let s := (String.ofList st.buf).replace "\t" " "
    let ghost := if !st.menu.active && st.cur == st.buf.length then suggestion history st.buf else []
    let ghostS := if ghost.isEmpty then "" else t.paint t.muted ((String.ofList ghost).replace "\t" " ")
    body := highlightCmd t s ++ ghostS
    pre := p2 ++ String.ofList (s.toList.take st.cur)
    rest := s.toList.drop st.cur ++ ghost
    if st.menu.active then menuLines := renderMenu t st.menu width
  let w := max width 2
  let at_ := (place w pre rest).val
  let last := (place w (head ++ body) []).val
  let menuRows := menuLines.foldl (fun n l => n + (place w l []).val.1 + min 1 (place w l []).val.2) 0
  let mut tall := old.tall
  if tall == 0 && last.1 + menuRows > 0 then
    let (_, size) ← runCapture "stty" #["size"]
    tall := ((size.splitOn " ").head?.bind String.toNat?).getD 1000000
  let room := if tall == 0 then 1 else max 1 (tall - menuRows)
  let lo := at_.1 + 1 - room
  let bottom := min last.1 (lo + room - 1)
  let text := (if lo == 0 then head else "") ++ String.ofList (clip w lo (lo + room) (place w head []).val false body.toList).val
  let pad := if last.2 == 0 && last.1 == bottom && !(head ++ body).isEmpty then " \r" ++ esc ++ "K" else ""
  let rl := visibleLen rp
  let rpS := if st.searching || !menuLines.isEmpty || rp.isEmpty || last.1 != 0 || last.2 + rl + 2 > width then ""
    else esc ++ toString (width - rl + 1) ++ "G" ++ rp
  let block := String.join (menuLines.map ("\r\n" ++ ·))
  let rise := bottom - at_.1 + menuRows
  let up := if rise == 0 then "" else esc ++ toString rise ++ "A"
  let move := if at_.2 == 0 then "" else esc ++ toString at_.2 ++ "C"
  putOut ((goUp old.back).val ++ "\r" ++ esc ++ "J" ++ text ++ rpS ++ pad ++ block ++ up ++ "\r" ++ move)
  pure { back := at_.1 - lo, tall := tall, pre := pre, rest := rest }

def clearBelowRedrawFinal (t : Theme) (p2 : String) (line : String) (back : Nat) : IO Unit :=
  putOut ((goUp back).val ++ "\r" ++ esc ++ "2K" ++ esc ++ "J" ++ p2 ++ highlightCmd t line ++ "\r\n")

def readByte : IO (Option UInt8) := do
  let mut b ← nativeReadByte
  for _ in [0:64] do
    if b != 257 then break
    b ← nativeReadByte
  if b < 256 then pure (some b.toUInt8) else pure none

def utf8Extra (b : UInt8) : Nat :=
  if b < 0xC0 then 0 else if b < 0xE0 then 1 else if b < 0xF0 then 2 else 3

def readUtf8 (lead : UInt8) : IO (Option Char) := do
  let mut bytes : Array UInt8 := #[lead]
  for _ in [0:utf8Extra lead] do
    match ← readByte with
    | some b => bytes := bytes.push b
    | none => pure ()
  match String.fromUTF8? (ByteArray.mk bytes) with
  | some s => pure s.toList.head?
  | none => pure none

inductive Key where
  | ch (c : Char)
  | enter
  | backspace
  | delete
  | left
  | right
  | up
  | down
  | home
  | endK
  | tab
  | backTab
  | escKey
  | ctrl (c : Char)
  | alt (c : Char)
  | winch
  | signal
  | eof
  | ignore

def keyBytes : Key → String
  | .ch c => String.singleton c
  | .ctrl c => String.singleton (Char.ofNat (c.toNat - 64))
  | .alt c => "\x1b" ++ String.singleton c
  | .enter => "\r"
  | .tab => "\t"
  | .backspace => "\x7f"
  | .escKey => "\x1b"
  | .up => "\x1b[A"
  | .down => "\x1b[B"
  | .right => "\x1b[C"
  | .left => "\x1b[D"
  | .home => "\x1b[H"
  | .endK => "\x1b[F"
  | .delete => "\x1b[3~"
  | .backTab => "\x1b[Z"
  | _ => ""

def readEscapeTimed : IO Key := do
  let _ ← runInherit "stty" #["min", "0", "time", "1"]
  let first ← readByte
  let k ←
    match first with
    | none => pure .escKey
    | some 0x5B =>
      match ← readByte with
      | some 0x41 => pure .up
      | some 0x42 => pure .down
      | some 0x43 => pure .right
      | some 0x44 => pure .left
      | some 0x48 => pure .home
      | some 0x46 => pure .endK
      | some 0x5A => pure .backTab
      | some d =>
        if d ≥ 0x30 && d ≤ 0x39 then
          let mut last := d
          let mut n : Nat := 0
          while last != 0x7E && n < 6 do
            match ← readByte with
            | some x => last := x
            | none => last := 0x7E
            n := n + 1
          if d == 0x33 then pure .delete
          else if d == 0x31 || d == 0x37 then pure .home
          else if d == 0x34 || d == 0x38 then pure .endK
          else pure .ignore
        else pure .ignore
      | none => pure .ignore
    | some 0x4F =>
      match ← readByte with
      | some 0x48 => pure .home
      | some 0x46 => pure .endK
      | _ => pure .ignore
    | some b => pure (if b ≥ 32 && b < 127 then .alt (Char.ofNat b.toNat) else .escKey)
  let _ ← runInherit "stty" #["min", "1", "time", "0"]
  pure k

def readKey : IO Key := do
  let n ← nativeReadByte
  if n == 257 then return .winch
  match (if n < 256 then some n.toUInt8 else none) with
  | none => pure .eof
  | some b =>
    if b == 13 || b == 10 then pure .enter
    else if b == 127 || b == 8 then pure .backspace
    else if b == 9 then pure .tab
    else if b == 27 then readEscapeTimed
    else if b < 32 then pure (.ctrl (Char.ofNat (b.toNat + 64)))
    else if b < 128 then pure (.ch (Char.ofNat b.toNat))
    else
      match ← readUtf8 b with
      | some c => pure (.ch c)
      | none => pure .ignore

def isWordBreak (c : Char) : Bool :=
  c == ' ' || c == '|' || c == ';' || c == '&' || c == '<' || c == '>' || c == '('

def splitPrevTokens (before : List Char) : List String :=
  let s := String.ofList before
  (s.splitOn " ").filter (fun x => !x.isEmpty)

def listGitBranches (cwd : String) : IO (List Cand) := do
  let (code, out) ← runCapture "git" #["-C", cwd, "branch", "--format=%(refname:short)"]
  if code != 0 then pure []
  else
    let bs := (out.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
    pure (bs.eraseDups.map (fun b => ⟨b, "git branch", "br"⟩))

def listGitTags (cwd : String) : IO (List Cand) := do
  let (code, out) ← runCapture "git" #["-C", cwd, "tag", "--list"]
  if code != 0 then pure []
  else
    let ts := (out.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
    pure (ts.eraseDups.take 24 |>.map (fun tg => ⟨tg, "git tag", "tag"⟩))

def listGitRemotes (cwd : String) : IO (List Cand) := do
  let (code, out) ← runCapture "git" #["-C", cwd, "remote"]
  if code != 0 then pure []
  else
    let rs := (out.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (fun l => !l.isEmpty)
    pure (rs.eraseDups.map (fun r => ⟨r, "git remote", "rem"⟩))

def listPathExecs (env : List (String × String)) (word : String) : IO (List Cand) := do
  if word.isEmpty || word.contains '/' then return []
  let pathStr := (envVal env "PATH").getD "/usr/local/bin:/usr/bin:/bin"
  let dirs := (pathStr.splitOn ":").filter (fun d => !d.isEmpty)
  let mut acc : List String := []
  for d in dirs do
    try
      let entries ← System.FilePath.readDir (System.FilePath.mk d)
      for e in entries do
        if e.fileName.startsWith word then
          let isD ← e.path.isDir
          if !isD then
            acc := e.fileName :: acc
    catch _ => pure ()
  let uniq := ((acc.toArray.qsort (· < ·)).toList).eraseDups.take 48
  pure (uniq.map (fun n => ⟨n, "executable", "exec"⟩))

def listFileCands (home cwd : String) (word : String) : IO (List Cand) := do
  let (dirPart, base) := splitCompWord word
  let dirFs := Leash.ShellParse.expandTildeWord home false dirPart
  let dirFull := Leash.Path.resolvePath cwd (if dirFs.isEmpty then "." else dirFs)
  let homeCands := tildeHomeCands home word
  try
    let entries ← System.FilePath.readDir (System.FilePath.mk dirFull)
    let mut acc : List Cand := []
    for e in entries do
      if e.fileName.startsWith base && (base.startsWith "." || !e.fileName.startsWith ".") then
        let isD ← e.path.isDir
        acc := fileCand dirPart e.fileName isD :: acc
    pure (homeCands ++ (acc.toArray.qsort (fun a b => a.text < b.text)).toList)
  catch _ => pure homeCands

def gitBranchSubcmds : List String :=
  ["switch", "checkout", "merge", "rebase", "branch", "diff", "log", "push", "pull", "show"]

def listCandidates (env : List (String × String)) (cwd : String) (beforeWord : List Char)
    (word : String) (first : Bool) (aliases : List (String × String) := [])
    (customComps : List (String × List String) := []) : IO (List Cand) := do
  let home := (envVal env "HOME").getD ""
  let prevToks := splitPrevTokens beforeWord
  let prevCmd := prevToks.headD ""
  let prevArg := prevToks.drop 1 |>.headD ""
  if word.startsWith "-" && !first then
    let flags := filterByPrefix word (flagCandsFor prevCmd)
    return flags
  if !first && (prevCmd == "alias" || prevCmd == "unalias") then
    return (completeSubcmdOrCustom customComps aliases prevCmd word).take 64
  if !first && prevToks.length == 1 then
    let customAll := customCompletionCands customComps prevCmd
    if !customAll.isEmpty then
      return (filterByPrefix word customAll).take 64
  if !first && prevCmd == "git" && prevToks.length == 1 then
    let subs := filterByPrefix word gitSubcmdCands
    let files ← listFileCands home cwd word
    return (subs ++ files).take 64
  if !first && prevCmd == "git" && gitBranchSubcmds.contains prevArg then
    let brs ← filterByPrefix word <$> listGitBranches cwd
    let tgs ← filterByPrefix word <$> listGitTags cwd
    let rems ← if prevArg == "push" || prevArg == "pull" || prevArg == "fetch" then
        filterByPrefix word <$> listGitRemotes cwd
      else pure []
    let files ← listFileCands home cwd word
    return (brs ++ tgs ++ rems ++ files).take 64
  if !first && prevToks.length == 1 then
    let subs := filterByPrefix word (subcmdsFor prevCmd)
    if !subs.isEmpty then
      let files ← listFileCands home cwd word
      return (subs ++ files).take 64
  let files ← listFileCands home cwd word
  if first && !word.contains '/' then
    let als := filterByPrefix word (aliasNameCands aliases)
    let bs := filterByPrefix word builtinCands
    let exs ← listPathExecs env word
    let seenAl := als.map (·.text)
    let bsFiltered := bs.filter (fun c => !seenAl.contains c.text)
    let seen := seenAl ++ bsFiltered.map (·.text)
    let exFiltered := exs.filter (fun c => !seen.contains c.text)
    pure ((als ++ bsFiltered ++ exFiltered ++ files).take 64)
  else
    pure (files.take 64)

def openOrApplyComplete (env : List (String × String)) (cwd : String) (st : LineSt)
    (aliases : List (String × String) := []) (customComps : List (String × List String) := [])
    (hk : EditHooks := {}) : IO LineSt := do
  let before := st.buf.take st.cur
  let after := st.buf.drop st.cur
  let wordRev := before.reverse.takeWhile (fun c => !isWordBreak c)
  let start := before.length - wordRev.length
  let word := String.ofList wordRev.reverse
  let beforeWord := before.take start
  let head := beforeWord.reverse.dropWhile (· == ' ')
  let first := match head with
    | [] => true
    | c :: _ => c == '|' || c == ';' || c == '&' || c == '('
  let segRev := beforeWord.reverse.takeWhile (fun c => c != '|' && c != ';' && c != '&' && c != '(')
  let toks := splitPrevTokens segRev.reverse
  let dyn ← match toks with
    | cmd :: _ =>
      if !first && hk.compFor cmd then
        hk.runComp cmd (toks ++ [word]) toks.length (String.ofList st.buf) st.cur
      else pure []
    | [] => pure []
  let cands ← if dyn.isEmpty then listCandidates env cwd beforeWord word first aliases customComps
    else pure (dyn.map (fun c => ⟨c, "completion", "arg"⟩))
  match cands with
  | [] => pure st
  | [one] =>
    let fill := one.text.toList ++ (if one.text.endsWith "/" || one.kind == "dir" then [] else [' '])
    let nb := beforeWord ++ fill ++ after
    pure { st with buf := nb, cur := start + fill.length, menu := {} }
  | many =>
    let pre := commonPrefix (many.map (fun c => c.text.toList))
    let (buf1, cur1) :=
      if pre.length > wordRev.length then
        (beforeWord ++ pre ++ after, start + pre.length)
      else
        (st.buf, st.cur)
    let ms := openMenu many start buf1 cur1
    let (pb, pc) := previewMenu ms
    pure { st with buf := pb, cur := pc, menu := ms }

def stepMenu (st : LineSt) (fwd : Bool) : LineSt :=
  let ms' := moveMenu st.menu fwd
  let (pb, pc) := previewMenu ms'
  { st with buf := pb, cur := pc, menu := ms' }

def histAt (history : List String) (i : Nat) : List Char :=
  ((history[i]?).getD "").toList

def physRows (s : String) (w : Nat) : Nat :=
  if s.isEmpty then 0 else (s.splitOn "\n").foldl (fun acc l => acc + max 1 ((visibleLen l + w - 1) / max 1 w)) 0

def redrawTop (hk : EditHooks) (oldW newW laidW : Nat) (extra : String) (oldHead newHead : String := "") : IO Unit := do
  let t0 := hk.top oldW
  let rows := physRows t0 laidW + physRows oldHead laidW
  let up := if rows == 0 then "" else esc ++ toString rows ++ "A"
  let t1 := hk.top newW
  let body := if t1.isEmpty then "" else String.join (t1.splitOn "\n" |>.map (· ++ "\r\n"))
  let headS := if newHead.isEmpty then "" else String.intercalate "\r\n" (newHead.splitOn "\n") ++ "\r\n"
  putOut ("\r" ++ esc ++ "2K" ++ (if extra.isEmpty then up else "") ++ "\r" ++ esc ++ "J" ++ extra ++ headS ++ body)

def insCh (st : LineSt) (c : Char) : LineSt :=
  { st with buf := st.buf.take st.cur ++ c :: st.buf.drop st.cur, cur := st.cur + 1 }

def delBack (st : LineSt) : LineSt :=
  if st.cur == 0 then st else { st with buf := st.buf.take (st.cur - 1) ++ st.buf.drop st.cur, cur := st.cur - 1 }

def toEnd (history : List String) (st : LineSt) : LineSt :=
  let nb := if st.cur == st.buf.length then st.buf ++ suggestion history st.buf else st.buf
  { st with buf := nb, cur := nb.length }

def eofOut (back : Nat) : IO Unit := putOut ((goUp back).val ++ "\r" ++ esc ++ "2K" ++ esc ++ "J\r\n")

def signalMark : String := "\x00"

def awaitWake (hk : EditHooks) : IO Unit := do
  repeat
    let pids ← hk.children
    let beside ← Leash.Sys.watchFds pids
    let _ ← Leash.Sys.awaitWithin none 0 hk.wake beside
    for fd in beside do Leash.Sys.closeFd fd
    if beside.isEmpty then break
    hk.settle
    if (← hk.children).length == pids.length then break

def awaitKey (hk : EditHooks) : IO Key := do
  let wake := hk.wake
  if ← nativePollWinch then return .winch
  if wake != 0 then
    awaitWake hk
    if (← Leash.Sys.pendingSignal wake).isSome then return .signal
    if ← nativePollWinch then return .winch
  readKey

def interruptMark : String := "\x03"

def ctrlCOut (t : Theme) (p2 : String) (st : LineSt) (back : Nat) : IO Unit :=
  putOut ((goUp back).val ++ "\r" ++ esc ++ "2K" ++ esc ++ "J" ++ p2 ++ highlightCmd t (String.ofList st.buf) ++ t.paint t.muted " ^C" ++ "\r\n")

def editLoop (t : Theme) (p2 : String) (env : List (String × String))
    (history : List String) (cwd : String) (width : Nat) (init : LineSt)
    (aliases : List (String × String) := []) (customComps : List (String × List String) := [])
    (hk : EditHooks := {}) : IO (Option String) := do
  let mut st := init
  let mut done := false
  let mut out : Option String := none
  let mut width := width
  let mut head := hk.head
  let mut drawn : Drawn := {}
  while !done do
    drawn ← redraw t p2 history width st hk.rprompt drawn
    let k ← awaitKey hk
    if let .signal := k then
      if hk.drop != 0 && (← Leash.Sys.takeSignal hk.drop).isSome then continue
      out := some signalMark
      break
    if let .winch := k then
      let _ ← nativePollWinch
      let w ← termWidth
      let kept := envVal env "TERM_PROGRAM" == some "tern" && (p2.splitOn "\x1b]133;").length > 1
      let laidW := if kept then width else w
      putOut (goUp (if kept then drawn.back else (place (max w 2) drawn.pre drawn.rest).val.1)).val
      drawn := {}
      if head.isEmpty then
        redrawTop hk width w laidW ""
      else
        let nh ← hk.reHead w
        redrawTop hk width w laidW "" head nh
        head := nh
      width := w
      continue
    if !st.searching && !hk.binds.isEmpty && hk.binds.contains (keyBytes k) then
      let (nb, nc, wout) ← hk.runBind (keyBytes k) st.buf st.cur
      st := { st with buf := nb, cur := min nc nb.length, menu := {} }
      if !wout.isEmpty then
        head := ""
        putOut (goUp drawn.back).val
        drawn := {}
        let o := String.join ((wout.splitOn "\n").intersperse "\r\n")
        redrawTop hk width width width (o ++ (if wout.endsWith "\n" then "" else "\r\n"))
      continue
    if st.searching then
      match k with
      | .enter =>
        let q := String.ofList st.searchQuery
        let chosen := (reverseSearch history q st.searchSkip).getD (String.ofList st.searchSavedBuf)
        clearBelowRedrawFinal t p2 chosen drawn.back
        out := some chosen
        done := true
      | .escKey | .ctrl 'G' | .ctrl 'C' =>
        st := { st with searching := false, buf := st.searchSavedBuf, cur := st.searchSavedCur, searchQuery := [], searchSkip := 0 }
      | .ctrl 'R' =>
        st := { st with searchSkip := st.searchSkip + 1 }
      | .backspace =>
        let nq := if st.searchQuery.isEmpty then [] else st.searchQuery.dropLast
        st := { st with searchQuery := nq, searchSkip := 0 }
      | .ch c =>
        st := { st with searchQuery := st.searchQuery ++ [c], searchSkip := 0 }
      | .left | .right | .home | .endK =>
        let q := String.ofList st.searchQuery
        let chosen := (reverseSearch history q st.searchSkip).getD (String.ofList st.searchSavedBuf)
        let nb := chosen.toList
        st := { st with searching := false, buf := nb, cur := nb.length, searchQuery := [], searchSkip := 0 }
      | .eof =>
        eofOut drawn.back
        done := true
      | _ => pure ()
    else if st.menu.active then
      match k with
      | .tab | .down | .right =>
        st := stepMenu st true
      | .backTab | .up | .left =>
        st := stepMenu st false
      | .enter =>
        let (nb, nc) := acceptMenu st.menu
        st := { st with buf := nb, cur := nc, menu := {} }
      | .escKey | .ctrl 'G' =>
        let (nb, nc) := cancelMenu st.menu
        st := { st with buf := nb, cur := nc, menu := {} }
      | .ch c =>
        st := { insCh st c with menu := {} }
      | .backspace => st := { delBack st with menu := {} }
      | .ctrl 'C' =>
        ctrlCOut t p2 st drawn.back
        out := some interruptMark
        done := true
      | .eof =>
        eofOut drawn.back
        done := true
      | _ =>
        st := { st with menu := {} }
    else
      match k with
      | .enter =>
        clearBelowRedrawFinal t p2 (String.ofList st.buf) drawn.back
        out := some (String.ofList st.buf)
        done := true
      | .eof =>
        eofOut drawn.back
        done := true
      | .ch c => st := insCh st c
      | .backspace => st := delBack st
      | .delete =>
        st := { st with buf := st.buf.take st.cur ++ st.buf.drop (st.cur + 1) }
      | .left =>
        st := { st with cur := st.cur - 1 }
      | .right =>
        st := if st.cur == st.buf.length then toEnd history st else { st with cur := st.cur + 1 }
      | .home =>
        st := { st with cur := 0 }
      | .endK | .ctrl 'E' => st := toEnd history st
      | .up =>
        if st.hidx != 0 then
          let draft := if st.hidx == history.length then st.buf else st.draft
          let nb := histAt history (st.hidx - 1)
          st := { st with buf := nb, cur := nb.length, hidx := st.hidx - 1, draft := draft }
      | .down =>
        if st.hidx < history.length then
          let ni := st.hidx + 1
          let nb := if ni == history.length then st.draft else histAt history ni
          st := { st with buf := nb, cur := nb.length, hidx := ni }
      | .tab =>
        st ← openOrApplyComplete env cwd st aliases customComps hk
      | .ctrl 'R' =>
        st := { st with searching := true, searchQuery := [], searchSkip := 0, searchSavedBuf := st.buf, searchSavedCur := st.cur }
      | .ctrl 'A' => st := { st with cur := 0 }
      | .ctrl 'B' => st := { st with cur := st.cur - 1 }
      | .ctrl 'F' => st := { st with cur := min st.buf.length (st.cur + 1) }
      | .ctrl 'K' => st := { st with buf := st.buf.take st.cur }
      | .ctrl 'U' => st := { st with buf := st.buf.drop st.cur, cur := 0 }
      | .ctrl 'W' =>
        let before := st.buf.take st.cur
        let keep := (before.reverse.dropWhile (· == ' ')).dropWhile (· != ' ') |>.reverse
        st := { st with buf := keep ++ st.buf.drop st.cur, cur := keep.length }
      | .ctrl 'C' =>
        ctrlCOut t p2 st drawn.back
        out := some interruptMark
        done := true
      | .ctrl 'D' =>
        if st.buf.isEmpty then
          putOut "\r\n"
          done := true
        else
          st := { st with buf := st.buf.take st.cur ++ st.buf.drop (st.cur + 1) }
      | .ctrl 'L' =>
        head := ""
        drawn := { drawn with back := 0 }
        putOut (esc ++ "H" ++ esc ++ "2J")
      | _ => pure ()
  pure out

def readLineInteractive (t : Theme) (promptLine2 : String) (env : List (String × String))
    (history : List String) (cwd : String) (width : Nat) (osc : Bool)
    (aliases : List (String × String) := []) (customComps : List (String × List String) := [])
    (hk : EditHooks := {}) : IO (Option String) := do
  if !(← isInteractiveTty) then
    putOut promptLine2
    let line ← (← IO.getStdin).getLine
    if line.isEmpty then return none
    let s1 := if line.endsWith "\n" then (line.dropEnd 1).toString else line
    return some (if s1.endsWith "\r" then (s1.dropEnd 1).toString else s1)
  let (gc, saved) ← runCapture "stty" #["-g"]
  let _ ← runInherit "stty" #["raw", "-echo", "min", "1", "time", "0"]
  try
    let p2 := promptLine2 ++ osc133Mark osc "B"
    editLoop t p2 env history cwd width { hidx := history.length } aliases customComps hk
  finally
    let restored ← if gc == 0 && !saved.trimAscii.toString.isEmpty then
        runInherit "stty" #[saved.trimAscii.toString]
      else pure 1
    if restored != 0 then
      let _ ← runInherit "stty" #["sane"]

theorem findHistMatch_contains (query : String) (skip : Nat) (hs : List String) (m : String)
    (hm : findHistMatch query skip hs = some m) :
    containsSub m query = true := by
  induction hs generalizing skip with
  | nil => simp [findHistMatch] at hm
  | cons h rest ih =>
    unfold findHistMatch at hm
    split at hm
    · rename_i hsub
      cases skip with
      | zero =>
        simp at hm
        subst hm
        exact hsub
      | succ k => exact ih k hm
    · exact ih skip hm

theorem reverseSearch_contains (history : List String) (query : String) (skip : Nat) (m : String)
    (hq : query ≠ "")
    (hm : reverseSearch history query skip = some m) :
    containsSub m query = true := by
  have he : query.isEmpty = false := by
    cases h : query.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hq
  simp only [reverseSearch, he, Bool.false_eq_true, ↓reduceIte] at hm
  exact findHistMatch_contains query skip history.reverse m hm

end Leash.Tty
