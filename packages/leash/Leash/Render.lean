import Leash.Theme
import Leash.Highlight
import Leash.ShellAst
import Leash.ShellParse
import Leash.Eval

namespace Leash.Render

open Leash.Style
open Leash.Highlight
open Leash.ShellAst
open Leash.State (unlines)

def clean (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '\t' then "  " else if c.toNat < 0x20 && c != '\x1b' then "" else String.singleton c)

def outLines (s : String) : List String :=
  let ls := s.splitOn "\n"
  if s.endsWith "\n" then ls.dropLast else if s.isEmpty then [] else ls

def edge (t : Theme) (s : String) : String := t.paint t.border s

def hline (t : Theme) (n : Nat) : String :=
  if n == 0 then "" else t.paint t.border (rep t.sy.hline n)

def lr (t : Theme) (left right : String) (w : Nat) : String :=
  let r := truncateVisT t right w
  let l := truncateVisT t left (w - visibleLen r - (if visibleLen r > 0 then 1 else 0))
  l ++ spaces (w - visibleLen l - visibleLen r) ++ r

def framedTop (t : Theme) (c : RGB) (title right : String) (w : Nat) : String :=
  let inner := w - 2
  let tr := if right.isEmpty then "" else " " ++ right ++ " "
  let room := inner - 2 - visibleLen tr
  let tl := if title.isEmpty then "" else truncateVisT t (" " ++ title ++ " ") room
  let fill := inner - 2 - visibleLen tl - visibleLen tr
  t.paint c t.sy.tl ++ tl ++ hline t fill ++ tr ++ edge t t.sy.tr

def boxTop (t : Theme) (title right : String) (w : Nat) : String :=
  framedTop t t.border title right w

def boxRow (t : Theme) (content : String) (w : Nat) : String :=
  edge t t.sy.sep ++ " " ++ fitVisT t content (w - 4) ++ " " ++ edge t t.sy.sep

def boxSep (t : Theme) (w : Nat) : String :=
  edge t (t.sy.teeL ++ rep t.sy.hline (w - 2) ++ t.sy.teeR)

def boxBottomC (t : Theme) (c : RGB) (footer : String) (w : Nat) : String :=
  if footer.isEmpty then t.paint c t.sy.bl ++ hline t (w - 2) ++ edge t t.sy.br
  else
    let f := truncateVisT t (" " ++ footer ++ " ") (w - 6)
    t.paint c t.sy.bl ++ hline t (w - 4 - visibleLen f) ++ f ++ edge t (rep t.sy.hline 2 ++ t.sy.br)

def boxBottom (t : Theme) (footer : String) (w : Nat) : String :=
  boxBottomC t t.border footer w

def fmtDur (us : Nat) : String :=
  if us < 1000 then s!"{us}µs"
  else if us < 1000000 then s!"{us / 1000}ms"
  else
    let ms := us / 1000
    let cs := (ms % 1000) / 10
    s!"{ms / 1000}.{if cs < 10 then "0" else ""}{cs}s"

def statusPill (t : Theme) (code : Int) : String :=
  if code == 0 then t.paintOkBadge "[0]"
  else t.paintErrBadge (" [err " ++ toString code ++ "] ")

def renderBanner (t : Theme) (version kernel gen host : String) (width : Nat) : String :=
  let w := width
  let inner := w - 4
  let d := t.sy.dot
  let chip (k v : String) : String := t.paint t.muted k ++ " " ++ t.paintTextBold v
  let r1l := t.paintBold t.accent t.sy.diamond ++ "  " ++ t.paintTextBold "Lean Shell" ++ "  " ++ t.paint t.muted version
  let r1r := chip "gen" gen ++ t.paint t.border ("  " ++ d ++ "  ") ++ t.paintTextBold host
  let r2l := "   " ++ t.paint t.muted "POSIX shell" ++ t.paint t.border (" " ++ d ++ " ") ++ t.paint t.muted "pure Lean 4"
  let r2r := chip "kernel" kernel
  unlines [
    boxTop t (t.paintBold t.accent "leash") "" w,
    boxRow t (lr t r1l r1r inner) w,
    boxRow t (lr t r2l r2r inner) w,
    boxBottom t "" w ]


def centerBlock (block : String) (boxW termW : Nat) : String :=
  if termW ≤ boxW then block
  else
    let pad := String.ofList (List.replicate ((termW - boxW) / 2) ' ')
    let lines := block.splitOn "\n"
    String.intercalate "\n" (lines.map (fun l => if l.isEmpty then l else pad ++ l))

def renderBannerCentered (t : Theme) (version kernel gen host : String) (width : Nat) : String :=
  let boxW := min width 78
  centerBlock (renderBanner t version kernel gen host boxW) boxW width

def clipBlock (t : Theme) (s : String) (width : Nat) : String :=
  String.intercalate "\n" ((s.splitOn "\n").map fun l => if visibleLen l > width then truncateVisT t l width else l)

def promptTop (t : Theme) (cwd badge : String) (lastExit : Int) (durUs : Nat) (width : Nat) : String :=
  let pl := if badge.isEmpty then "" else "  " ++ t.paint t.muted badge
  let right := " " ++ t.paint t.muted (fmtDur durUs) ++ "  " ++ statusPill t lastExit
  let budget := width - visibleLen right - 5 - visibleLen pl
  let left := edge t t.sy.tl ++ " " ++ t.paintBold t.accent (truncateVisT t cwd budget) ++ pl ++ " "
  let fill := width - visibleLen left - visibleLen right
  left ++ hline t fill ++ right

def promptLine2 (t : Theme) (lastExit : Int) : String :=
  edge t t.sy.corner ++ t.paintBold (if lastExit == 0 then t.accent else t.err) t.sy.prompt ++ " "

def renderPrompt (t : Theme) (cwd badge : String) (lastExit : Int) (durUs : Nat) (width : Nat) : String :=
  promptTop t cwd badge lastExit durUs width ++ "\n" ++ promptLine2 t lastExit

def upper (s : String) : String := s.map Char.toUpper

def cellAt (row : List String) (i : Nat) : String := (row[i]?).getD ""

def colWidths (headers : List String) (rows : List (List String)) : List Nat :=
  (List.range headers.length).map fun i =>
    (headers :: rows).foldl (fun acc r => max acc (visibleLen (clean (cellAt r i)))) 0

def fitWidths (ws : List Nat) (avail gap : Nat) : List Nat :=
  let total := ws.foldl (· + ·) 0 + gap * (ws.length - 1)
  if total ≤ avail then ws
  else
    match ws.reverse with
    | [] => []
    | last :: restRev =>
      let others := restRev.foldl (· + ·) 0 + gap * (ws.length - 1)
      let lastW := max 4 (avail - others)
      (last :: restRev).reverse.set (ws.length - 1) (min last lastW)

def renderTableWith (t : Theme) (title right : String) (headers : List String) (rows : List (List String))
    (style : Nat → String → String) (width : Nat) : String :=
  let inner := width - 4
  let gap := 3
  let ws := fitWidths (colWidths headers rows) inner gap
  let mkRow (cells : List String) (f : Nat → String → String) : String :=
    let parts := (List.range ws.length).map fun i =>
      let w := (ws[i]?).getD 0
      let s := clean (cellAt cells i)
      if i + 1 == ws.length then truncateVisT t (f i s) w else fitVisT t (f i s) w
    String.intercalate (spaces gap) parts
  let hdr := mkRow headers (fun _ s => t.paintBold t.muted (upper s))
  let body := rows.map fun r => boxRow t (mkRow r style) width
  unlines ([boxTop t title right width, boxRow t hdr width, boxSep t width] ++ body ++
    [boxBottom t "" width])

def splitAtChar (sep : Char) (cs : List Char) : Option (List Char × List Char) :=
  match cs.span (· != sep) with
  | (a, _ :: b) => some (a, b)
  | _ => Option.none

def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

def parseGrepLine (s : String) : Option String × Option String × String :=
  match splitAtChar ':' s.toList with
  | some (a, rest) =>
    if allDigits a then (Option.none, some (String.ofList a), String.ofList rest)
    else
      match splitAtChar ':' rest with
      | some (b, rest2) =>
        if allDigits b then (some (String.ofList a), some (String.ofList b), String.ofList rest2)
        else (Option.none, Option.none, s)
      | Option.none => (Option.none, Option.none, s)
  | Option.none => (Option.none, Option.none, s)

def markMatches (t : Theme) (pat text : String) : String :=
  if pat.isEmpty then t.paintText text
  else
    let parts := text.splitOn pat
    String.intercalate (t.paintMatch pat) (parts.map (t.paintText))

def renderGrep (t : Theme) (pat : String) (lines : List String) (width : Nat) : String :=
  let parsed := lines.map parseGrepLine
  let numW := parsed.foldl (fun acc (_, n, _) => max acc ((n.getD "").length)) 0
  let fileW := parsed.foldl (fun acc (f, _, _) => max acc ((f.getD "").length)) 0
  let files := (parsed.filterMap (fun (f, _, _) => f)).eraseDups.length
  let row := fun (p : Option String × Option String × String) =>
    let (f, n, txt) := p
    let fcol := if fileW == 0 then "" else padRight (t.paint t.accent2 (f.getD "")) fileW ++ "  "
    let ncol := if numW == 0 then "" else padLeft (t.paint t.muted (n.getD "")) numW ++ " " ++ edge t t.sy.sep ++ " "
    boxRow t (fcol ++ ncol ++ markMatches t pat (clean txt.trimAsciiStart.toString)) width
  let n := lines.length
  let noun := if n == 1 then "match" else "matches"
  let foot := if files > 1 then t.paint t.muted s!"{n} {noun} {t.sy.dot} {files} files" else ""
  unlines ([boxTop t (t.paintTextBold "grep" ++ " " ++ t.paintBold t.accent pat) (t.paintAccentBadge s!" {n} ") width] ++
    parsed.map row ++ [boxBottom t foot width])

def renderSysCard (t : Theme) (title : String) (kv : List (String × String)) (width : Nat) : String :=
  let kw := kv.foldl (fun acc (k, _) => max acc (visibleLen k)) 0
  let rows := kv.map fun (k, v) =>
    boxRow t (t.paint t.accent2 t.sy.bullet ++ " " ++ padRight (t.paint t.muted k) kw ++ "   " ++ t.paintTextBold (clean v)) width
  unlines ([boxTop t (t.paintTextBold title) (t.paint t.muted "sys") width] ++ rows ++ [boxBottom t "" width])

def caretSpan (src : List Char) (col : Nat) : Nat :=
  let rest := src.drop (col - 1)
  match rest with
  | c :: _ => if c == '\'' || c == '"' then rest.length else max 1 (rest.takeWhile (· != ' ')).length
  | [] => 1

def renderErrorBox (t : Theme) (title msg : String) (srcLine : Option String) (col : Option Nat) (exitCode : Int) (width : Nat) : String :=
  let bar := t.paintBold t.err t.sy.heavyBar
  let row := fun (c : String) => bar ++ " " ++ fitVisT t c (width - 4) ++ " " ++ edge t t.sy.sep
  let top := framedTop t t.err (t.paintBold t.err (t.sy.err ++ " " ++ title)) (t.paintErrBadge s!" [err {exitCode}] ") width
  let msgRows := (outLines msg).map (fun l => row (t.paintText (clean l)))
  let srcRows := match srcLine with
    | Option.none => []
    | some src =>
      let gutter := t.paint t.muted " 1 " ++ edge t t.sy.sep ++ " "
      let codeRow := row (gutter ++ highlightCmd t (clean src))
      match col with
      | Option.none => [row "", codeRow]
      | some c =>
        let n := caretSpan src.toList c
        let caret := t.paint t.muted "   " ++ edge t t.sy.sep ++ " " ++ spaces (c - 1) ++
          t.paintBold t.err (t.sy.caret ++ rep t.sy.tilde (n - 1)) ++ " " ++ t.paintItalic t.err s!"column {c}"
        [row "", codeRow, row caret]
  unlines ([top] ++ msgRows ++ srcRows ++ [boxBottomC t t.err "" width])

def litWord (w : Word) : Option String :=
  w.foldl (fun acc p =>
    match acc, p with
    | some s, .lit x => some (s ++ x)
    | some s, .sgl x => some (s ++ x)
    | _, _ => Option.none) (some "")

def simpleArgv (line : String) : Option (List String) :=
  match Leash.ShellParse.parseShell line with
  | .ok [(_, [sc])] => if sc.redirs.isEmpty && sc.assigns.isEmpty then sc.argv.mapM litWord else Option.none
  | _ => Option.none

def parseErrInfo (stderr : String) : Option (Nat × String) :=
  let pre := "parse error at column "
  if stderr.startsWith pre then
    let rest := stderr.toList.drop pre.length
    let (ds, tail) := rest.span Char.isDigit
    match (String.ofList ds).toNat?, tail with
    | some c, ':' :: ' ' :: m => some (c, String.ofList m)
    | _, _ => Option.none
  else Option.none

def kvSplit (s : String) : String × String :=
  match splitAtChar '=' s.toList with
  | some (a, b) => (String.ofList a, String.ofList b)
  | Option.none => (s, "")

def shortKernel (v : String) : String :=
  match v.splitOn " " with
  | "Linux" :: "version" :: ver :: _ => "Linux " ++ ver
  | ws => String.intercalate " " (ws.take 3)

def splitTwoSpace (acc : List Char) : List Char → List Char × List Char
  | ' ' :: ' ' :: rest => (acc.reverse, rest)
  | c :: rest => splitTwoSpace (c :: acc) rest
  | [] => (acc.reverse, [])

def helpRow (line : String) : Option (List String) :=
  let cs := line.toList.dropWhile (· == ' ')
  if cs.isEmpty then Option.none
  else
    let (a, b) := splitTwoSpace [] cs
    some [String.ofList a, String.ofList (b.dropWhile (· == ' '))]

def lsKind (name : String) : String × String :=
  if name.endsWith "/" then ("dir", "directory")
  else if name.endsWith ".lean" then ("lean", "Lean 4 source")
  else if name.endsWith ".md" then ("md", "markdown")
  else ("file", "file")

def paintStderr (t : Theme) (stderr : String) : String :=
  if stderr.isEmpty then ""
  else
    let es := if stderr.endsWith "\n" then stderr else stderr ++ "\n"
    if t.mode == .none then es
    else
      let ls := outLines es
      String.join (ls.map (fun l => t.paintErrLine l ++ "\n"))

def plainOut (t : Theme) (res : Eval.EvalResult) : String :=
  let o := if res.stdout.isEmpty then "" else if res.stdout.endsWith "\n" then res.stdout else res.stdout ++ "\n"
  o ++ paintStderr t res.stderr

def styleName (t : Theme) (isDir isLink isExec : Bool) (name : String) : String :=
  if t.mode == .none then name
  else if isDir || name.endsWith "/" then t.paintBold t.accent name
  else if isLink then t.paint t.linkRgb name
  else if isExec then t.paintBold t.ok name
  else t.paintText name

def styleEntryName (t : Theme) (isDir isLink isBroken isExec : Bool) (name : String) : String :=
  if t.mode == .none then name
  else if isBroken then t.paintBold t.err name
  else styleName t isDir isLink isExec name

def splitLongLsLine (line : String) : Option (String × String) :=
  let cs := line.toList
  match cs with
  | c :: _ =>
    if (c == 'd' || c == '-' || c == 'l' || c == 'c' || c == 'b' || c == 'p' || c == 's') && cs.length > 20 then
      let rec go (fields : Nat) (inSp : Bool) (acc : List Char) : List Char → Option (String × String)
        | [] => Option.none
        | ch :: rest =>
          if ch == ' ' then
            if !inSp then
              let nf := fields + 1
              if nf == 8 then
                let sp := rest.takeWhile (· == ' ')
                let name := rest.dropWhile (· == ' ')
                if name.isEmpty then Option.none
                else some (String.ofList ((ch :: acc).reverse ++ sp), String.ofList name)
              else go nf true (ch :: acc) rest
            else go fields true (ch :: acc) rest
          else go fields false (ch :: acc) rest
      go 0 false [] cs
    else Option.none
  | [] => Option.none

def styleLsPrefixLoop (t : Theme) (isDir isLink : Bool) : Nat → Nat → List Char → String → String
  | 0, _, cs, out => out ++ String.ofList cs
  | _ + 1, _, [], out => out
  | fuel + 1, field, cs@(c :: _), out =>
    if c == ' ' then
      let (sp, rest) := cs.span (· == ' ')
      styleLsPrefixLoop t isDir isLink fuel field rest (out ++ String.ofList sp)
    else
      let (tok, rest) := cs.span (· != ' ')
      let s := String.ofList tok
      let styled :=
        if field == 0 then
          if isDir then t.paintBold t.accent s
          else if isLink then t.paint t.linkRgb s
          else t.paint t.muted s
        else t.paint t.muted s
      styleLsPrefixLoop t isDir isLink fuel (field + 1) rest (out ++ styled)

def colorLsLine (t : Theme) (line : String) : String :=
  if t.mode == .none then line
  else if line.startsWith "total " then t.paint t.muted line
  else match splitLongLsLine line with
    | some (pfx, name) =>
      let cs := pfx.toList
      let c0 := cs.headD '-'
      let isDir := c0 == 'd'
      let isLink := c0 == 'l'
      let perms := cs.take 10
      let isExec := !isDir && !isLink && (perms.any (fun ch => ch == 'x' || ch == 's'))
      styleLsPrefixLoop t isDir isLink (cs.length + 1) 0 cs "" ++ styleName t isDir isLink isExec name
    | Option.none =>
      styleName t false false false line

def highlightSpan (t : Theme) (pat : String) (text : String) : String :=
  if t.mode == .none || pat.isEmpty then text
  else
    let parts := text.splitOn pat
    if parts.length <= 1 then text
    else String.intercalate (t.paintMatch pat) parts

def colorGrepLine (t : Theme) (pat : String) (line : String) : String :=
  if t.mode == .none then line
  else
    match splitAtChar ':' line.toList with
    | some (a, rest) =>
      let aStr := String.ofList a
      if !aStr.isEmpty && a.all Char.isDigit then
        t.paintBold t.muted aStr ++ t.paint t.border ":" ++ highlightSpan t pat (String.ofList rest)
      else
        match splitAtChar ':' rest with
        | some (b, rest2) =>
          let bStr := String.ofList b
          if !bStr.isEmpty && b.all Char.isDigit then
            t.paint t.muted aStr ++ t.paint t.border ":" ++ t.paintBold t.muted bStr ++ t.paint t.border ": " ++ highlightSpan t pat (String.ofList rest2)
          else highlightSpan t pat line
        | Option.none => highlightSpan t pat line
    | Option.none => highlightSpan t pat line

def statLabels : List String := [
  "  File:", "  Size:", "Blocks:", "IO Block:", "Device:", "Inode:", "Links:",
  "Access:", "Uid:", "Gid:", "Context:", "Modify:", "Change:", "Birth:", "File:"
]

def dimFracNs (t : Theme) (cs : List Char) : Option (String × List Char) :=
  match cs with
  | '.' :: rest =>
    let ds := rest.takeWhile Char.isDigit
    if ds.length ≥ 6 then
      let frac := String.ofList ('.' :: ds)
      let tail := rest.drop ds.length
      some (t.dim ++ t.fg t.muted ++ frac ++ t.reset, tail)
    else Option.none
  | _ => Option.none

def colorStatTokens (t : Theme) (line : String) : String :=
  if t.mode == .none then line
  else
    let rec go (fuel : Nat) (s : String) : String :=
      match fuel with
      | 0 => s
      | fuel' + 1 =>
        if s.isEmpty then ""
        else
          match statLabels.find? (fun lbl => s.startsWith lbl) with
          | some lbl =>
            let rest := (s.drop lbl.length).toString
            if lbl == "  File:" || lbl == "File:" then
              let sp := (rest.takeWhile (· == ' ')).toString
              let val := (rest.drop sp.length).toString
              t.paintBold t.muted lbl ++ sp ++ t.paintTextBold val
            else
              t.paint t.muted lbl ++ go fuel' rest
          | Option.none =>
            match dimFracNs t s.toList with
            | some (rendered, tail) => rendered ++ go fuel' (String.ofList tail)
            | Option.none =>
              match s.toList with
              | [] => ""
              | c :: cs => String.singleton c ++ go fuel' (String.ofList cs)
    go (line.length + 1) line

def grepPattern (args : List String) : String :=
  let rec go : List String → String
    | [] => ""
    | "-e" :: p :: _ => p
    | "-f" :: _ :: rest => go rest
    | "-m" :: _ :: rest => go rest
    | "-A" :: _ :: rest => go rest
    | "-B" :: _ :: rest => go rest
    | "-C" :: _ :: rest => go rest
    | "--" :: p :: _ => p
    | a :: rest => if a.startsWith "-" then go rest else a
  go args

def colorizePosix (t : Theme) (argv : List String) (res : Eval.EvalResult) : String :=
  if t.mode == .none || res.stdout.isEmpty || hasEsc res.stdout then plainOut t res
  else
    let ls := outLines res.stdout
    let styled := match argv with
      | "ls" :: _ => ls.map (colorLsLine t)
      | "grep" :: gargs =>
        if gargs.contains "-c" || gargs.contains "-l" then ls
        else
          let pat := grepPattern gargs
          ls.map (colorGrepLine t pat)
      | "stat" :: _ => ls.map (colorStatTokens t)
      | _ => ls
    let o := unlines styled
    o ++ paintStderr t res.stderr

def renderResult (t : Theme) (cmdLine : String) (res : Eval.EvalResult) (width : Nat) : String :=
  if t.mode == .none then plainOut t res
  else
    match parseErrInfo res.stderr with
    | some (c, m) => renderErrorBox t "syntax error" m (some cmdLine) (some c) res.exitCode width
    | Option.none =>
      match simpleArgv cmdLine with
      | some ["help"] =>
        if res.exitCode != 0 then plainOut t res
        else
          let lines := outLines res.stdout
          let rows := (lines.drop 1).filterMap helpRow
          renderTableWith t (t.paintTextBold "help") (t.paint t.muted "builtins") ["command", "description"] rows
            (fun i s => if i == 0 then t.paintBold t.accent s else t.paintText s) width
      | some ["gen"] | some ["sys"] =>
        if res.exitCode != 0 then plainOut t res
        else
          let lines := outLines res.stdout
          let kv := lines.map fun l => let (k, v) := kvSplit l; (k, if k == "kernel" then shortKernel v else v)
          renderSysCard t "system" (kv ++ [("shell", "leash " ++ t.sy.dot ++ " pure Lean 4"), ("theme", t.name)]) width
      | some argv => colorizePosix t argv res
      | Option.none => plainOut t res

def lsPositionalArgs (args : List String) : List String × Bool :=
  let rec go (afterDD hasD : Bool) (acc : List String) : List String → List String × Bool
    | [] => (acc.reverse, hasD)
    | a :: rest =>
      if afterDD then go true hasD (a :: acc) rest
      else if a == "--" then go true hasD acc rest
      else if a == "--directory" then go false true acc rest
      else if a.startsWith "--" then go false hasD acc rest
      else if a.startsWith "-" && a.length > 1 then
        let d := a.toList.drop 1 |>.contains 'd'
        go false (hasD || d) acc rest
      else go false hasD (a :: acc) rest
  go false false [] args

def stripLsClassify (name : String) : String :=
  if name.endsWith "/" || name.endsWith "@" || name.endsWith "*" then
    (name.dropEnd 1).toString
  else name

def batchCheckExec (paths : List String) : IO (List Bool) := do
  if paths.isEmpty then return []
  let payload := String.intercalate "\n" paths ++ "\n"
  try
    let child ← IO.Process.spawn {
      cmd := "sh"
      args := #["-c", "while IFS= read -r p; do [ -x \"$p\" ] && printf '1\n' || printf '0\n'; done"]
      stdin := .piped
      stdout := .piped
      stderr := .null
    }
    let (stdinH, child') ← child.takeStdin
    let writeTask ← IO.asTask (do
      try
        stdinH.putStr payload
        stdinH.flush
      catch _ =>
        pure ())
    let out ← child'.stdout.readToEnd
    let _ ← IO.wait writeTask
    let _ ← child'.wait
    let flags := outLines out |>.map (· == "1")
    if flags.length == paths.length then pure flags else pure (paths.map fun _ => false)
  catch _ =>
    pure (paths.map fun _ => false)

def lsWantsSingleColumn (args : List String) : Bool :=
  let rec go (afterDD single : Bool) : List String → Bool
    | [] => single
    | a :: rest =>
      if afterDD then single
      else if a == "--" then go true single rest
      else if a == "--format=single-column" || a == "--format=long" || a == "--format=verbose" ||
              a == "--format=commas" || a == "--format=across" || a == "--format=horizontal" then
        go false true rest
      else if a == "--format=vertical" || a == "--format=columns" then
        go false false rest
      else match a.toList with
        | '-' :: '-' :: _ => go false single rest
        | '-' :: ch1 :: chRest =>
          let single' := (ch1 :: chRest).foldl (fun acc ch =>
            if ch == '1' || ch == 'l' || ch == 'g' || ch == 'n' || ch == 'o' || ch == 'm' || ch == 'x' then true
            else if ch == 'C' then false
            else acc) single
          go false single' rest
        | _ => go false single rest
  go false false args

def colMaxWidth (arr : Array (String × Nat)) (startIdx count : Nat) : Nat :=
  let rec go (i acc : Nat) : Nat → Nat
    | 0 => acc
    | k + 1 =>
      let w := match arr[i]? with | some (_, len) => len | none => 0
      go (i + 1) (max acc w) k
  go startIdx 0 count

def lsColsWidths (arr : Array (String × Nat)) (rows : Nat) : List Nat :=
  if rows == 0 || arr.isEmpty then []
  else
    let n := arr.size
    let cols := (n + rows - 1) / rows
    let rec go (c : Nat) (acc : List Nat) : Nat → List Nat
      | 0 => acc.reverse
      | k + 1 =>
        let startIdx := c * rows
        let count := min rows (n - startIdx)
        go (c + 1) (colMaxWidth arr startIdx count :: acc) k
    go 0 [] cols

def lsTotalWidth (widths : List Nat) : Nat :=
  match widths with
  | [] => 0
  | [w] => w
  | w :: rest => w + 2 + lsTotalWidth rest

def findMinRows (arr : Array (String × Nat)) (maxWidth : Nat) : Nat :=
  let n := arr.size
  if n <= 1 then n
  else
    let rec go (r : Nat) : Nat → Nat
      | 0 => n
      | k + 1 =>
        if lsTotalWidth (lsColsWidths arr r) <= maxWidth then r
        else go (r + 1) k
    go 1 (n - 1)

def renderLsRow (arr : Array (String × Nat)) (rows rowIdx : Nat) (widths : List Nat) : String :=
  let n := arr.size
  let rec go (c : Nat) (ws : List Nat) (acc : String) : String :=
    match ws with
    | [] => acc
    | cw :: rest =>
      let idx := c * rows + rowIdx
      match arr[idx]? with
      | none => acc
      | some (txt, len) =>
        let hasMore := !rest.isEmpty && ((c + 1) * rows + rowIdx < n)
        if hasMore then
          let pad := String.ofList (List.replicate (cw - len + 2) ' ')
          go (c + 1) rest (acc ++ txt ++ pad)
        else
          acc ++ txt
  go 0 widths ""

def packLsColumns (width : Nat) (items : List (String × Nat)) : List String :=
  if items.isEmpty then []
  else
    let arr := items.toArray
    let rows := findMinRows arr width
    let widths := lsColsWidths arr rows
    let rec go (r : Nat) (acc : List String) : Nat → List String
      | 0 => acc.reverse
      | k + 1 => go (r + 1) (renderLsRow arr rows r widths :: acc) k
    go 0 [] rows

def packLsSections (width : Nat) (rows : List (Bool × String × Nat)) : List String :=
  let rec go (buf : List (String × Nat)) (out : List String) : List (Bool × String × Nat) → List String
    | [] =>
      let out' := if buf.isEmpty then out else (packLsColumns width buf.reverse).reverse ++ out
      out'.reverse
    | (isPackable, txt, vlen) :: rest =>
      if isPackable then
        go ((txt, vlen) :: buf) out rest
      else
        let out' := if buf.isEmpty then out else (packLsColumns width buf.reverse).reverse ++ out
        go [] (txt :: out') rest
  go [] [] rows

def classifyEntryMeta (full : String) : IO (Bool × Bool × Bool × Bool) := do
  try
    let m ← (System.FilePath.mk full).symlinkMetadata
    match m.type with
    | .dir => pure (true, false, false, false)
    | .symlink =>
      let targetOk ← try (System.FilePath.mk full).pathExists catch _ => pure false
      pure (false, true, !targetOk, false)
    | .file => pure (false, false, false, true)
    | .other => pure (false, false, false, false)
  catch _ =>
    pure (false, false, false, false)

def colorLsLinesIO (t : Theme) (cwd : String) (args : List String) (lines : List String) (width : Nat := 96) : IO (List String) := do
  let (posArgs, hasD) := lsPositionalArgs args
  let singleCol := lsWantsSingleColumn args
  let multi := posArgs.length > 1 && !hasD
  let initDir ←
    if hasD then pure cwd
    else
      match posArgs with
      | [p] =>
        let full := Leash.Path.resolvePath cwd p
        let isD ← try (System.FilePath.mk full).isDir catch _ => pure false
        pure (if isD then full else cwd)
      | _ => pure cwd
  let mut curDir := initDir
  let mut entries : List (Nat × String × String × Bool × Bool × Bool × Bool) := []
  let mut filePaths : List String := []
  let mut fileIdxs : List Nat := []
  let mut idx : Nat := 0
  for line in lines do
    if line.isEmpty || line.startsWith "total " || (splitLongLsLine line).isSome then
      entries := (idx, line, "", false, false, false, false) :: entries
    else if multi && line.endsWith ":" && line.length > 1 then
      let hdr := (line.dropEnd 1).toString
      let full := Leash.Path.resolvePath cwd hdr
      let isD ← try (System.FilePath.mk full).isDir catch _ => pure false
      if isD then
        curDir := full
        entries := (idx, line, "", true, false, false, false) :: entries
      else
        let stripped := stripLsClassify line
        let ef := Leash.Path.resolvePath curDir stripped
        let (isDir, isLink, isBroken, maybeExec) ← classifyEntryMeta ef
        let safeExec := maybeExec && !ef.toList.contains '\n'
        entries := (idx, line, ef, isDir, isLink, isBroken, safeExec) :: entries
        if safeExec then
          filePaths := ef :: filePaths
          fileIdxs := idx :: fileIdxs
    else
      let stripped := stripLsClassify line
      let full := Leash.Path.resolvePath curDir stripped
      let (isDir, isLink, isBroken, maybeExec) ←
        if stripped != line then
          let r0 ← classifyEntryMeta (Leash.Path.resolvePath curDir line)
          if r0.1 || r0.2.1 || r0.2.2.2 then pure r0 else classifyEntryMeta full
        else classifyEntryMeta full
      let safeExec := maybeExec && !full.toList.contains '\n'
      entries := (idx, line, full, isDir, isLink, isBroken, safeExec) :: entries
      if safeExec then
        filePaths := full :: filePaths
        fileIdxs := idx :: fileIdxs
    idx := idx + 1
  let execFlags ← batchCheckExec filePaths.reverse
  let execMap := (fileIdxs.reverse.zip execFlags).foldl
    (fun acc (i, fl) => if fl then i :: acc else acc) []
  let ordered := entries.reverse
  let tagged := ordered.map fun (i, line, full, isDir, isLink, isBroken, _maybeExec) =>
    if line.isEmpty then (false, "", 0)
    else if line.startsWith "total " || (splitLongLsLine line).isSome then (false, colorLsLine t line, line.length)
    else if multi && line.endsWith ":" && full.isEmpty && isDir then (false, t.paintBold t.accent line, line.length)
    else
      let isExec := execMap.contains i
      (!singleCol, styleEntryName t isDir isLink isBroken isExec line, line.length)
  if singleCol then
    pure (tagged.map (fun (_, txt, _) => txt))
  else
    pure (packLsSections width tagged)

def renderResultIO (t : Theme) (cwd cmdLine : String) (res : Eval.EvalResult) (width : Nat) : IO String := do
  if t.mode == .none then return plainOut t res
  match parseErrInfo res.stderr with
  | some _ => return renderResult t cmdLine res width
  | Option.none =>
    match simpleArgv cmdLine with
    | some ("ls" :: largs) =>
      if res.stdout.isEmpty || hasEsc res.stdout then return plainOut t res
      else
        let ls := outLines res.stdout
        let styled ← colorLsLinesIO t cwd largs ls width
        let o := unlines styled
        return o ++ paintStderr t res.stderr
    | _ => return renderResult t cmdLine res width

private theorem mode_none_beq (t : Theme) (hm : t.mode = .none) :
    (t.mode == .none) = true := by
  rw [hm]; decide

theorem styleName_none (t : Theme) (isDir isLink isExec : Bool) (name : String) (hm : t.mode = .none) :
    styleName t isDir isLink isExec name = name := by
  simp [styleName, mode_none_beq t hm]

theorem highlightSpan_none (t : Theme) (pat text : String) (hm : t.mode = .none) :
    highlightSpan t pat text = text := by
  simp [highlightSpan, mode_none_beq t hm]

theorem colorLsLine_none (t : Theme) (line : String) (hm : t.mode = .none) :
    colorLsLine t line = line := by
  simp [colorLsLine, mode_none_beq t hm]

theorem colorGrepLine_none (t : Theme) (pat line : String) (hm : t.mode = .none) :
    colorGrepLine t pat line = line := by
  simp [colorGrepLine, mode_none_beq t hm]

theorem colorStatTokens_none (t : Theme) (line : String) (hm : t.mode = .none) :
    colorStatTokens t line = line := by
  simp [colorStatTokens, mode_none_beq t hm]

theorem renderResult_none (t : Theme) (cmdLine : String) (res : Eval.EvalResult) (width : Nat) (hm : t.mode = .none) :
    renderResult t cmdLine res width = plainOut t res := by
  simp [renderResult, mode_none_beq t hm]


theorem styleEntryName_none (t : Theme) (isDir isLink isBroken isExec : Bool) (name : String) (hm : t.mode = .none) :
    styleEntryName t isDir isLink isBroken isExec name = name := by
  simp [styleEntryName, mode_none_beq t hm]

theorem lsWantsSingleColumn_default :
    lsWantsSingleColumn [] = false := by
  decide

theorem lsWantsSingleColumn_dash1 :
    lsWantsSingleColumn ["-1"] = true := by
  decide

theorem lsWantsSingleColumn_dash1_then_C :
    lsWantsSingleColumn ["-1", "-C"] = false := by
  decide

theorem packLsColumns_fits_single_row :
    packLsColumns 40 [("AGENTS.md", 9), ("dev", 3), ("luin", 4)] = ["AGENTS.md  dev  luin"] := by
  decide

end Leash.Render
