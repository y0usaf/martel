namespace Leash.Style

inductive SymbolPreset where
  | ascii
  | unicode
  deriving DecidableEq

inductive ColorMode where
  | none
  | ansi16
  | truecolor
  deriving BEq, DecidableEq

structure Symbols where
  prompt : String
  sep : String
  heavyBar : String
  branch : String
  ok : String
  err : String
  arrow : String
  dot : String
  tree : String
  corner : String
  tl : String
  tr : String
  bl : String
  br : String
  teeL : String
  teeR : String
  hline : String
  diamond : String
  bullet : String
  ellipsis : String
  upDown : String
  caret : String
  tilde : String

def asciiSymbols : Symbols where
  prompt := ">"
  sep := "|"
  heavyBar := "|"
  branch := "git:"
  ok := "+"
  err := "x"
  arrow := "->"
  dot := "|"
  tree := "|-"
  corner := "\\-"
  tl := "+-"
  tr := "-+"
  bl := "+"
  br := "+"
  teeL := "+"
  teeR := "+"
  hline := "-"
  diamond := "*"
  bullet := "-"
  ellipsis := "..."
  upDown := "Up/Dn"
  caret := "^"
  tilde := "~"

def unicodeSymbols : Symbols where
  prompt := "❯"
  sep := "│"
  heavyBar := "┃"
  branch := "git "
  ok := "●"
  err := "×"
  arrow := "→"
  dot := "·"
  tree := "├─"
  corner := "╰─"
  tl := "╭─"
  tr := "─╮"
  bl := "╰"
  br := "╯"
  teeL := "├"
  teeR := "┤"
  hline := "─"
  diamond := "◆"
  bullet := "▪"
  ellipsis := "…"
  upDown := "↑↓"
  caret := "^"
  tilde := "~"

def symbolsOf : SymbolPreset → Symbols
  | .ascii => asciiSymbols
  | .unicode => unicodeSymbols

def allGlyphs (sy : Symbols) : List String :=
  [ sy.prompt, sy.sep, sy.heavyBar, sy.branch, sy.ok, sy.err, sy.arrow, sy.dot,
    sy.tree, sy.corner, sy.tl, sy.tr, sy.bl, sy.br, sy.teeL, sy.teeR, sy.hline,
    sy.diamond, sy.bullet, sy.ellipsis, sy.upDown, sy.caret, sy.tilde ]

def isPrintableAsciiChar (c : Char) : Bool :=
  32 ≤ c.toNat && c.toNat ≤ 126

def isPrintableAscii (s : String) : Bool :=
  s.toList.all isPrintableAsciiChar

def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

def containsSubList (hay needle : List Char) : Bool :=
  match needle with
  | [] => true
  | _ =>
    match hay with
    | [] => false
    | _ :: rest => needle.isPrefixOf hay || containsSubList rest needle

def containsSub (hay needle : String) : Bool :=
  containsSubList hay.toList needle.toList

def isWsChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile isWsChar).reverse.dropWhile isWsChar).reverse)

def parseSymbolPreset (s : String) : Option SymbolPreset :=
  match toLowerStr (trimWs s) with
  | "ascii" => some .ascii
  | "unicode" => some .unicode
  | _ => Option.none

def resolveEnvSymbols (leashSym leanReplSym : Option String) : Option String :=
  match leashSym with
  | some v => if v.isEmpty then leanReplSym else some v
  | Option.none => leanReplSym

def resolveSymbolPreset (cliFlag : Option SymbolPreset) (envSymbols : Option String) (term : Option String) : SymbolPreset :=
  match cliFlag with
  | some p => p
  | Option.none =>
    match term with
    | some "linux" => .ascii
    | some "dumb" => .ascii
    | _ =>
      match envSymbols.bind parseSymbolPreset with
      | some p => p
      | Option.none => .ascii

def shouldEmitOsc133 (isTty replMode jsonMode : Bool) (term : Option String) : Bool :=
  if !isTty || replMode || jsonMode then false
  else match term with
  | some "linux" => false
  | some "dumb" => false
  | _ => true

def osc133Mark (enabled : Bool) (code : String) : String :=
  if enabled then "\x1b]133;" ++ code ++ "\x07" else ""

def isTruecolorTerm (term : Option String) (colorterm : Option String) : Bool :=
  let ct := toLowerStr (colorterm.getD "")
  if containsSub ct "truecolor" || containsSub ct "24bit" then true
  else
    match term with
    | Option.none => false
    | some t =>
      let tl := toLowerStr t
      containsSub tl "256color" || containsSub tl "truecolor" ||
      containsSub tl "kitty" || containsSub tl "xterm-256color" ||
      containsSub tl "alacritty" || containsSub tl "foot" ||
      containsSub tl "wezterm" || containsSub tl "ghostty"

def resolveColorMode (isTty replMode jsonMode : Bool) (noColor term colorterm : Option String) : ColorMode :=
  let hasNoColor := match noColor with
    | some v => !v.isEmpty
    | Option.none => false
  if !isTty || replMode || jsonMode || hasNoColor || term == some "dumb" then .none
  else if term == some "linux" then .ansi16
  else if isTruecolorTerm term colorterm then .truecolor
  else .ansi16

structure RGB where
  r : UInt8
  g : UInt8
  b : UInt8

structure Theme where
  name : String
  isDark : Bool
  mode : ColorMode := .truecolor
  symbols : SymbolPreset := .ascii
  canvas : RGB
  surface : RGB
  border : RGB
  text : RGB
  muted : RGB
  accent : RGB
  accent2 : RGB
  ok : RGB
  warn : RGB
  err : RGB
  str : RGB
  var : RGB
  op : RGB

def hexNibble (c : Char) : Nat :=
  if c ≥ '0' && c ≤ '9' then c.toNat - '0'.toNat
  else if c ≥ 'a' && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if c ≥ 'A' && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

def hexByte (a b : Char) : UInt8 :=
  (hexNibble a * 16 + hexNibble b).toUInt8

def RGB.ofHex (s : String) : RGB :=
  match s.toList.filter (· != '#') with
  | [r1, r2, g1, g2, b1, b2] => ⟨hexByte r1 r2, hexByte g1 g2, hexByte b1 b2⟩
  | _ => ⟨0, 0, 0⟩

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('A'.toNat + n - 10)

def osc633EscapeChar (c : Char) : String :=
  if c == '\\' then "\\\\"
  else if c.toNat ≤ 0x20 || c == ';' || c.toNat == 0x7f then
    "\\x" ++ (hexDigit (c.toNat / 16 % 16)).toString ++ (hexDigit (c.toNat % 16)).toString
  else c.toString

def osc633Escape (cmd : String) : String :=
  String.join (cmd.toList.map osc633EscapeChar)

def osc633Command (enabled : Bool) (cmd : String) : String :=
  if enabled then "\x1b]633;E;" ++ osc633Escape cmd ++ "\x07" else ""

def esc : String := "\x1b["

def sgr (n : Nat) : String := esc ++ toString n ++ "m"

def bold : String := esc ++ "1m"
def dim : String := esc ++ "2m"
def italic : String := esc ++ "3m"
def underline : String := esc ++ "4m"
def reverse : String := esc ++ "7m"
def reset : String := esc ++ "0m"

def ansi16FgCodes : List Nat :=
  [30, 31, 32, 33, 34, 35, 36, 37, 90, 91, 92, 93, 94, 95, 96, 97]

def ansi16BgCodes : List Nat :=
  [40, 41, 42, 43, 44, 45, 46, 47]

def rgbHueBase (r g b : Nat) : Nat :=
  if r ≥ g && r ≥ b then
    if g ≥ b + 45 then 3
    else if b ≥ g + 45 then 5
    else 1
  else if g ≥ r && g ≥ b then
    if r ≥ b + 45 then 3
    else if b ≥ r + 40 && g < b + 40 then 6
    else 2
  else
    if g ≥ r + 55 then 6
    else if r ≥ g + 55 then 5
    else 4

def rgbToAnsi16Fg (isDark : Bool) (c : RGB) : Nat :=
  let r := c.r.toNat
  let g := c.g.toNat
  let b := c.b.toNat
  let mx := max r (max g b)
  let mn := min r (min g b)
  let chroma := mx - mn
  if chroma < 40 then
    if mx < 70 then 30
    else if mx < 220 then 37
    else 97
  else
    let base := 30 + rgbHueBase r g b
    if isDark && mx ≥ 165 then base + 60 else base

def rgbToAnsi16Bg (c : RGB) : Nat :=
  let r := c.r.toNat
  let g := c.g.toNat
  let b := c.b.toNat
  let mx := max r (max g b)
  let mn := min r (min g b)
  let chroma := mx - mn
  if chroma < 12 then
    if mx ≥ 192 then 47 else 40
  else
    40 + rgbHueBase r g b

def contrastAnsi16Fg (bgCode fgCode : Nat) : Nat :=
  if bgCode != 40 && (fgCode + 10 == bgCode || fgCode == bgCode + 50) then
    if bgCode == 47 || bgCode == 43 || bgCode == 46 then 30 else 97
  else fgCode

def fgTruecolor (c : RGB) : String :=
  esc ++ "38;2;" ++ toString c.r.toNat ++ ";" ++ toString c.g.toNat ++ ";" ++ toString c.b.toNat ++ "m"

def bgTruecolor (c : RGB) : String :=
  esc ++ "48;2;" ++ toString c.r.toNat ++ ";" ++ toString c.g.toNat ++ ";" ++ toString c.b.toNat ++ "m"

def fgM (mode : ColorMode) (isDark : Bool) (c : RGB) : String :=
  match mode with
  | .none => ""
  | .ansi16 => sgr (rgbToAnsi16Fg isDark c)
  | .truecolor => fgTruecolor c

def bgM (mode : ColorMode) (c : RGB) : String :=
  match mode with
  | .none => ""
  | .ansi16 => sgr (rgbToAnsi16Bg c)
  | .truecolor => bgTruecolor c

def boldM : ColorMode → String
  | .none => ""
  | _ => bold

def dimM : ColorMode → String
  | .none => ""
  | _ => dim

def italicM : ColorMode → String
  | .none => ""
  | _ => italic

def resetM : ColorMode → String
  | .none => ""
  | _ => reset

def paintM (mode : ColorMode) (isDark : Bool) (c : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | _ => if s.isEmpty then "" else fgM mode isDark c ++ s ++ resetM mode

def paintBoldM (mode : ColorMode) (isDark : Bool) (c : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | _ => if s.isEmpty then "" else boldM mode ++ fgM mode isDark c ++ s ++ resetM mode

def paintItalicM (mode : ColorMode) (isDark : Bool) (c : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | _ => if s.isEmpty then "" else italicM mode ++ fgM mode isDark c ++ s ++ resetM mode

def paintDimM (mode : ColorMode) (isDark : Bool) (c : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | _ => if s.isEmpty then "" else dimM mode ++ fgM mode isDark c ++ s ++ resetM mode

def paintOnM (mode : ColorMode) (isDark : Bool) (bgc fgc : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | .ansi16 =>
    if s.isEmpty then ""
    else
      let bc := rgbToAnsi16Bg bgc
      let fc := contrastAnsi16Fg bc (rgbToAnsi16Fg isDark fgc)
      sgr bc ++ sgr fc ++ s ++ reset
  | .truecolor =>
    if s.isEmpty then "" else bgTruecolor bgc ++ fgTruecolor fgc ++ s ++ reset

def paintOnBoldM (mode : ColorMode) (isDark : Bool) (bgc fgc : RGB) (s : String) : String :=
  match mode with
  | .none => s
  | .ansi16 =>
    if s.isEmpty then ""
    else
      let bc := rgbToAnsi16Bg bgc
      let fc := contrastAnsi16Fg bc (rgbToAnsi16Fg isDark fgc)
      bold ++ sgr bc ++ sgr fc ++ s ++ reset
  | .truecolor =>
    if s.isEmpty then "" else bold ++ bgTruecolor bgc ++ fgTruecolor fgc ++ s ++ reset

def Theme.withMode (t : Theme) (m : ColorMode) (sy : SymbolPreset) : Theme :=
  { t with mode := m, symbols := sy }

def Theme.sy (t : Theme) : Symbols :=
  symbolsOf t.symbols

def Theme.fg (t : Theme) (c : RGB) : String := fgM t.mode t.isDark c
def Theme.dim (t : Theme) : String := dimM t.mode
def Theme.reset (t : Theme) : String := resetM t.mode

def Theme.paint (t : Theme) (c : RGB) (s : String) : String := paintM t.mode t.isDark c s
def Theme.paintBold (t : Theme) (c : RGB) (s : String) : String := paintBoldM t.mode t.isDark c s
def Theme.linkRgb (t : Theme) : RGB :=
  if t.isDark then RGB.ofHex "#22D3EE" else RGB.ofHex "#0E7490"
def Theme.paintText (_t : Theme) (s : String) : String := s
def Theme.paintTextBold (t : Theme) (s : String) : String :=
  if t.mode == .none || s.isEmpty then s else boldM t.mode ++ s ++ resetM t.mode
def Theme.paintItalic (t : Theme) (c : RGB) (s : String) : String := paintItalicM t.mode t.isDark c s

def pillWhite : RGB := RGB.ofHex "#FFFFFF"

def Theme.paintErrBadge (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | .ansi16 => if s.isEmpty then "" else boldM .ansi16 ++ sgr 41 ++ sgr 97 ++ s ++ resetM .ansi16
  | .truecolor => if s.isEmpty then "" else boldM .truecolor ++ bgTruecolor (RGB.ofHex "#B91C1C") ++ fgTruecolor pillWhite ++ s ++ resetM .truecolor

def Theme.paintErrLine (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | _ => t.paint t.err s

def Theme.paintOkBadge (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | _ => t.paintBold t.ok s

def Theme.paintAccentBadge (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | .ansi16 => if s.isEmpty then "" else boldM .ansi16 ++ sgr 44 ++ sgr 97 ++ s ++ resetM .ansi16
  | .truecolor => if s.isEmpty then "" else boldM .truecolor ++ bgTruecolor (RGB.ofHex "#1D4ED8") ++ fgTruecolor pillWhite ++ s ++ resetM .truecolor

def Theme.paintInfoBadge (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | _ => t.paint t.muted s

def Theme.paintSelectRow (t : Theme) (s : String) : String :=
  match t.mode with
  | .none => s
  | .ansi16 => if s.isEmpty then "" else boldM .ansi16 ++ sgr 44 ++ sgr 97 ++ s ++ resetM .ansi16
  | .truecolor => if s.isEmpty then "" else boldM .truecolor ++ bgTruecolor (RGB.ofHex "#1D4ED8") ++ fgTruecolor pillWhite ++ s ++ resetM .truecolor

abbrev Theme.paintMatch (t : Theme) (s : String) : String := t.paintSelectRow s

inductive ScanMode where
  | plain
  | escape
  | csi
  | osc
  | oscEsc

def isFinalByte (c : Char) : Bool :=
  c.toNat ≥ 0x40 && c.toNat ≤ 0x7E

def stripLoop (mode : ScanMode) (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: rest =>
    match mode with
    | .plain => if c == '\x1b' then stripLoop .escape acc rest else stripLoop .plain (c :: acc) rest
    | .escape =>
      if c == '[' then stripLoop .csi acc rest
      else if c == ']' then stripLoop .osc acc rest
      else stripLoop .plain acc rest
    | .csi => if isFinalByte c then stripLoop .plain acc rest else stripLoop .csi acc rest
    | .osc =>
      if c == '\x07' then stripLoop .plain acc rest
      else if c == '\x1b' then stripLoop .oscEsc acc rest
      else stripLoop .osc acc rest
    | .oscEsc => if c == '\\' then stripLoop .plain acc rest else stripLoop .osc acc rest

def stripAnsiList (cs : List Char) : List Char :=
  stripLoop .plain [] cs

def hasEscChars (cs : List Char) : Bool :=
  cs.any (· == '\x1b')

def hasEsc (s : String) : Bool :=
  hasEscChars s.toList

def isZeroWidth (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (n ≥ 0x300 && n < 0x370) || n == 0x200B || n == 0x200D || n == 0xFE0F

def isWide (c : Char) : Bool :=
  let n := c.toNat
  (n ≥ 0x1100 && n ≤ 0x115F) || (n ≥ 0x2E80 && n ≤ 0xA4CF) || (n ≥ 0xAC00 && n ≤ 0xD7A3) ||
  (n ≥ 0xF900 && n ≤ 0xFAFF) || (n ≥ 0xFE30 && n ≤ 0xFE4F) || (n ≥ 0xFF00 && n ≤ 0xFF60) ||
  (n ≥ 0xFFE0 && n ≤ 0xFFE6) || (n ≥ 0x1F300 && n ≤ 0x1FAFF) || (n ≥ 0x20000 && n ≤ 0x3FFFD)

def charWidth (c : Char) : Nat :=
  if isZeroWidth c then 0 else if isWide c then 2 else 1

def visibleLen (s : String) : Nat :=
  (stripAnsiList s.toList).foldl (fun acc c => acc + charWidth c) 0

def spaces (n : Nat) : String := "".pushn ' ' n

def rep (s : String) (n : Nat) : String :=
  String.join (List.replicate n s)

def padRight (s : String) (w : Nat) : String :=
  s ++ spaces (w - visibleLen s)

def padLeft (s : String) (w : Nat) : String :=
  spaces (w - visibleLen s) ++ s

def truncLoop (budget : Nat) (inEsc : Bool) (acc : List Char) : List Char → List Char
  | [] => acc
  | c :: rest =>
    if inEsc then
      if isFinalByte c && c != '[' then truncLoop budget false (c :: acc) rest
      else truncLoop budget true (c :: acc) rest
    else if c == '\x1b' then truncLoop budget true (c :: acc) rest
    else
      let w := charWidth c
      if w > budget then acc else truncLoop (budget - w) false (c :: acc) rest

def truncateVisWith (ellipsis rst : String) (s : String) (w : Nat) : String :=
  if visibleLen s ≤ w then s
  else if w == 0 then ""
  else
    let elen := visibleLen ellipsis
    if w ≤ elen then String.ofList (ellipsis.toList.take w)
    else String.ofList (truncLoop (w - elen) false [] s.toList).reverse ++ ellipsis ++ rst

def truncateVisT (t : Theme) (s : String) (w : Nat) : String :=
  truncateVisWith t.sy.ellipsis (resetM t.mode) s w

def fitVisT (t : Theme) (s : String) (w : Nat) : String :=
  padRight (truncateVisT t s w) w

def truncateVis (s : String) (w : Nat) : String :=
  truncateVisWith "…" reset s w

def monoSurgeDark : Theme where
  name := "mono-surge"
  isDark := true
  canvas := RGB.ofHex "#10131A"
  surface := RGB.ofHex "#161B25"
  border := RGB.ofHex "#64748B"
  text := RGB.ofHex "#64748B"
  muted := RGB.ofHex "#707B8E"
  accent := RGB.ofHex "#3B82F6"
  accent2 := RGB.ofHex "#64748B"
  ok := RGB.ofHex "#059669"
  warn := RGB.ofHex "#707B8E"
  err := RGB.ofHex "#EF4444"
  str := RGB.ofHex "#059669"
  var := RGB.ofHex "#3B82F6"
  op := RGB.ofHex "#64748B"

def monoSurgeLight : Theme where
  name := "mono-surge-light"
  isDark := false
  canvas := RGB.ofHex "#ECEEF0"
  surface := RGB.ofHex "#F3F5F8"
  border := RGB.ofHex "#64748B"
  text := RGB.ofHex "#111318"
  muted := RGB.ofHex "#64748B"
  accent := RGB.ofHex "#1D4ED8"
  accent2 := RGB.ofHex "#64748B"
  ok := RGB.ofHex "#047857"
  warn := RGB.ofHex "#64748B"
  err := RGB.ofHex "#B91C1C"
  str := RGB.ofHex "#047857"
  var := RGB.ofHex "#1D4ED8"
  op := RGB.ofHex "#64748B"

def obsidianTintDark : Theme where
  name := "obsidian-tint"
  isDark := true
  canvas := RGB.ofHex "#10131A"
  surface := RGB.ofHex "#162033"
  border := RGB.ofHex "#64748B"
  text := RGB.ofHex "#64748B"
  muted := RGB.ofHex "#64748B"
  accent := RGB.ofHex "#38BDF8"
  accent2 := RGB.ofHex "#60A5FA"
  ok := RGB.ofHex "#34D399"
  warn := RGB.ofHex "#64748B"
  err := RGB.ofHex "#F87171"
  str := RGB.ofHex "#7DD3FC"
  var := RGB.ofHex "#60A5FA"
  op := RGB.ofHex "#64748B"

def obsidianTintLight : Theme where
  name := "obsidian-tint-light"
  isDark := false
  canvas := RGB.ofHex "#FFFFFF"
  surface := RGB.ofHex "#EFF4FB"
  border := RGB.ofHex "#64748B"
  text := RGB.ofHex "#1E293B"
  muted := RGB.ofHex "#64748B"
  accent := RGB.ofHex "#1D4ED8"
  accent2 := RGB.ofHex "#0284C7"
  ok := RGB.ofHex "#047857"
  warn := RGB.ofHex "#475569"
  err := RGB.ofHex "#B91C1C"
  str := RGB.ofHex "#0369A1"
  var := RGB.ofHex "#1D4ED8"
  op := RGB.ofHex "#475569"

def inkRibbonDark : Theme where
  name := "ink-ribbon"
  isDark := true
  canvas := RGB.ofHex "#10131A"
  surface := RGB.ofHex "#1D283A"
  border := RGB.ofHex "#6F7D92"
  text := RGB.ofHex "#6F7D92"
  muted := RGB.ofHex "#6F7D92"
  accent := RGB.ofHex "#4DD8F0"
  accent2 := RGB.ofHex "#52CFA8"
  ok := RGB.ofHex "#52CFA8"
  warn := RGB.ofHex "#6F7D92"
  err := RGB.ofHex "#FF6B7F"
  str := RGB.ofHex "#4DD8F0"
  var := RGB.ofHex "#52CFA8"
  op := RGB.ofHex "#6F7D92"

def inkRibbonLight : Theme where
  name := "ink-ribbon-light"
  isDark := false
  canvas := RGB.ofHex "#FFFFFF"
  surface := RGB.ofHex "#EBF1F6"
  border := RGB.ofHex "#586578"
  text := RGB.ofHex "#0B0F17"
  muted := RGB.ofHex "#586578"
  accent := RGB.ofHex "#006B82"
  accent2 := RGB.ofHex "#005E73"
  ok := RGB.ofHex "#0B6B53"
  warn := RGB.ofHex "#586578"
  err := RGB.ofHex "#A61731"
  str := RGB.ofHex "#005E73"
  var := RGB.ofHex "#006B82"
  op := RGB.ofHex "#637083"

def phosphorGlassDark : Theme where
  name := "phosphor-glass"
  isDark := true
  canvas := RGB.ofHex "#10131A"
  surface := RGB.ofHex "#112C28"
  border := RGB.ofHex "#7888A3"
  text := RGB.ofHex "#7888A3"
  muted := RGB.ofHex "#7C8CA6"
  accent := RGB.ofHex "#34D399"
  accent2 := RGB.ofHex "#22D3EE"
  ok := RGB.ofHex "#34D399"
  warn := RGB.ofHex "#7C8CA6"
  err := RGB.ofHex "#F87171"
  str := RGB.ofHex "#5EEAD4"
  var := RGB.ofHex "#22D3EE"
  op := RGB.ofHex "#7888A3"

def phosphorGlassLight : Theme where
  name := "phosphor-glass-light"
  isDark := false
  canvas := RGB.ofHex "#FFFFFF"
  surface := RGB.ofHex "#D7F5EE"
  border := RGB.ofHex "#526074"
  text := RGB.ofHex "#1E293B"
  muted := RGB.ofHex "#526074"
  accent := RGB.ofHex "#047857"
  accent2 := RGB.ofHex "#0E7490"
  ok := RGB.ofHex "#047857"
  warn := RGB.ofHex "#526074"
  err := RGB.ofHex "#BE123C"
  str := RGB.ofHex "#0F766E"
  var := RGB.ofHex "#0E7490"
  op := RGB.ofHex "#5A697E"

def cryoLatticeDark : Theme where
  name := "cryo-lattice"
  isDark := true
  canvas := RGB.ofHex "#10131A"
  surface := RGB.ofHex "#122B36"
  border := RGB.ofHex "#687891"
  text := RGB.ofHex "#687891"
  muted := RGB.ofHex "#687891"
  accent := RGB.ofHex "#67E8F9"
  accent2 := RGB.ofHex "#A5B4FC"
  ok := RGB.ofHex "#52D9A0"
  warn := RGB.ofHex "#687891"
  err := RGB.ofHex "#FB7185"
  str := RGB.ofHex "#52D9A0"
  var := RGB.ofHex "#67E8F9"
  op := RGB.ofHex "#A5B4FC"

def cryoLatticeLight : Theme where
  name := "cryo-lattice-light"
  isDark := false
  canvas := RGB.ofHex "#FFFFFF"
  surface := RGB.ofHex "#E0F2FE"
  border := RGB.ofHex "#64748B"
  text := RGB.ofHex "#0F172A"
  muted := RGB.ofHex "#64748B"
  accent := RGB.ofHex "#0369A1"
  accent2 := RGB.ofHex "#4338CA"
  ok := RGB.ofHex "#047857"
  warn := RGB.ofHex "#64748B"
  err := RGB.ofHex "#BE123C"
  str := RGB.ofHex "#047857"
  var := RGB.ofHex "#0369A1"
  op := RGB.ofHex "#4338CA"

inductive ThemePreset where
  | monoSurge
  | obsidianTint
  | inkRibbon
  | phosphorGlass
  | cryoLattice
  deriving DecidableEq

def allThemePresets : List ThemePreset :=
  [.monoSurge, .obsidianTint, .inkRibbon, .phosphorGlass, .cryoLattice]

def ThemePreset.canonicalName : ThemePreset → String
  | .monoSurge => "mono-surge"
  | .obsidianTint => "obsidian-tint"
  | .inkRibbon => "ink-ribbon"
  | .phosphorGlass => "phosphor-glass"
  | .cryoLattice => "cryo-lattice"

def parseThemePreset (s : String) : Option ThemePreset :=
  match toLowerStr (trimWs s) with
  | "mono-surge" | "monosurge" | "v4" | "dark" | "default" => some .monoSurge
  | "obsidian-tint" | "obsidiantint" | "obsidian" | "v1" => some .obsidianTint
  | "ink-ribbon" | "inkribbon" | "ribbon" | "v2" => some .inkRibbon
  | "phosphor-glass" | "phosphorglass" | "phosphor" | "v3" => some .phosphorGlass
  | "cryo-lattice" | "cryolattice" | "cryo" | "v5" => some .cryoLattice
  | _ => Option.none

def stripLightSuffix (s : String) : Option String :=
  match s.toList.reverse with
  | 't' :: 'h' :: 'g' :: 'i' :: 'l' :: '-' :: revStem => some (String.ofList revStem.reverse)
  | _ => Option.none

def parseThemeChoice (s : String) : Option (ThemePreset × Bool) :=
  let low := toLowerStr (trimWs s)
  if low == "light" || low == "paper" then some (.monoSurge, false)
  else if low == "dark" then some (.monoSurge, true)
  else
    match stripLightSuffix low with
    | some stem => (parseThemePreset stem).map (fun p => (p, false))
    | Option.none => (parseThemePreset low).map (fun p => (p, true))

def resolveThemePreset (cliOpt : Option String) (envOpt : Option String) : ThemePreset × Bool :=
  match cliOpt.bind parseThemeChoice with
  | some pair => pair
  | Option.none =>
    match envOpt.bind parseThemeChoice with
    | some pair => pair
    | Option.none => (.monoSurge, true)

def themeForPreset (p : ThemePreset) (isDark : Bool) : Theme :=
  match p, isDark with
  | .monoSurge, true => monoSurgeDark
  | .monoSurge, false => monoSurgeLight
  | .obsidianTint, true => obsidianTintDark
  | .obsidianTint, false => obsidianTintLight
  | .inkRibbon, true => inkRibbonDark
  | .inkRibbon, false => inkRibbonLight
  | .phosphorGlass, true => phosphorGlassDark
  | .phosphorGlass, false => phosphorGlassLight
  | .cryoLattice, true => cryoLatticeDark
  | .cryoLattice, false => cryoLatticeLight

def themeFgSlots (t : Theme) : List RGB :=
  [ t.border, t.text, t.muted, t.accent, t.accent2,
    t.ok, t.warn, t.err, t.str, t.var, t.op ]

def allPresetThemes : List Theme :=
  allThemePresets.flatMap (fun p => [themeForPreset p true, themeForPreset p false])

def darkTheme : Theme := monoSurgeDark

def lightTheme : Theme := monoSurgeLight

theorem resolveColorMode_non_tty (repl json : Bool) (noColor term ct : Option String) :
    resolveColorMode false repl json noColor term ct = .none := by
  simp [resolveColorMode]

theorem resolveColorMode_repl (isTty json : Bool) (noColor term ct : Option String) :
    resolveColorMode isTty true json noColor term ct = .none := by
  simp [resolveColorMode]

theorem resolveColorMode_json (isTty repl : Bool) (noColor term ct : Option String) :
    resolveColorMode isTty repl true noColor term ct = .none := by
  simp [resolveColorMode]

theorem resolveColorMode_no_color (isTty repl json : Bool) (v : String) (hv : v ≠ "") (term ct : Option String) :
    resolveColorMode isTty repl json (some v) term ct = .none := by
  have hne : v.isEmpty = false := by
    cases h : v.isEmpty with
    | false => rfl
    | true => exact False.elim (hv (String.isEmpty_iff.mp h))
  simp [resolveColorMode, hne]

theorem resolveColorMode_dumb (isTty repl json : Bool) (noColor ct : Option String) :
    resolveColorMode isTty repl json noColor (some "dumb") ct = .none := by
  simp [resolveColorMode]

theorem resolveColorMode_linux (ct : Option String) :
    resolveColorMode true false false Option.none (some "linux") ct = .ansi16 := by
  simp [resolveColorMode]

theorem resolveColorMode_linux_never_truecolor (isTty repl json : Bool) (noColor ct : Option String) :
    resolveColorMode isTty repl json noColor (some "linux") ct ≠ .truecolor := by
  unfold resolveColorMode
  dsimp only
  have h1 : (some "linux" == some "dumb") = false := by decide
  have h2 : (some "linux" == some "linux") = true := by decide
  simp only [h1, h2, Bool.or_false, ↓reduceIte]
  split <;> split <;> decide

theorem resolveColorMode_xterm_truecolor :
    resolveColorMode true false false Option.none (some "xterm-256color") (some "truecolor") = .truecolor := by
  decide

theorem resolveSymbolPreset_cli_overrides (p : SymbolPreset) (envSym term : Option String) :
    resolveSymbolPreset (some p) envSym term = p := by
  rfl

theorem resolveSymbolPreset_linux_ascii (envSym : Option String) :
    resolveSymbolPreset Option.none envSym (some "linux") = .ascii := by
  rfl

theorem resolveSymbolPreset_dumb_ascii (envSym : Option String) :
    resolveSymbolPreset Option.none envSym (some "dumb") = .ascii := by
  rfl

theorem parseSymbolPreset_unicode : parseSymbolPreset "unicode" = some .unicode := by
  decide

theorem resolveSymbolPreset_env_unicode (term : Option String) (hl : term ≠ some "linux") (hd : term ≠ some "dumb") :
    resolveSymbolPreset Option.none (some "unicode") term = .unicode := by
  unfold resolveSymbolPreset
  cases term with
  | none => simp [parseSymbolPreset_unicode]
  | some t =>
    by_cases h1 : t = "linux"
    · exact False.elim (hl (by simp [h1]))
    · by_cases h2 : t = "dumb"
      · exact False.elim (hd (by simp [h2]))
      · simp [parseSymbolPreset_unicode]

theorem resolveSymbolPreset_default_ascii (term : Option String) :
    resolveSymbolPreset Option.none Option.none term = .ascii := by
  unfold resolveSymbolPreset
  cases term with
  | none => rfl
  | some t =>
    by_cases h1 : t = "linux"
    · simp [h1]
    · by_cases h2 : t = "dumb"
      · simp [h2]
      · simp [h1, h2]

theorem fgM_none (isDark : Bool) (c : RGB) : fgM .none isDark c = "" := rfl
theorem bgM_none (c : RGB) : bgM .none c = "" := rfl
theorem boldM_none : boldM .none = "" := rfl
theorem dimM_none : dimM .none = "" := rfl
theorem resetM_none : resetM .none = "" := rfl

theorem paintM_none (isDark : Bool) (c : RGB) (s : String) :
    paintM .none isDark c s = s := rfl

theorem paintBoldM_none (isDark : Bool) (c : RGB) (s : String) :
    paintBoldM .none isDark c s = s := rfl

theorem paintItalicM_none (isDark : Bool) (c : RGB) (s : String) :
    paintItalicM .none isDark c s = s := rfl

theorem paintDimM_none (isDark : Bool) (c : RGB) (s : String) :
    paintDimM .none isDark c s = s := rfl

theorem paintOnM_none (isDark : Bool) (bgc fgc : RGB) (s : String) :
    paintOnM .none isDark bgc fgc s = s := rfl

theorem paintOnBoldM_none (isDark : Bool) (bgc fgc : RGB) (s : String) :
    paintOnBoldM .none isDark bgc fgc s = s := rfl

theorem paintM_none_no_esc (isDark : Bool) (c : RGB) (s : String)
    (h : hasEsc s = false) :
    hasEsc (paintM .none isDark c s) = false := by
  exact h

theorem paintErrBadge_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintErrBadge s = s := by
  simp [Theme.paintErrBadge, hm]

theorem paintMatch_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintMatch s = s := by
  simp [Theme.paintMatch, Theme.paintSelectRow, hm]

theorem rgbHueBase_mem (r g b : Nat) : rgbHueBase r g b ∈ [1, 2, 3, 4, 5, 6] := by
  unfold rgbHueBase
  split
  · split <;> (try split) <;> decide
  · split
    · split <;> (try split) <;> decide
    · split <;> (try split) <;> decide

theorem rgbToAnsi16Fg_mem (isDark : Bool) (c : RGB) : rgbToAnsi16Fg isDark c ∈ ansi16FgCodes := by
  unfold rgbToAnsi16Fg ansi16FgCodes
  dsimp only
  split
  · split <;> (try split) <;> (try split) <;> decide
  · have hb := rgbHueBase_mem c.r.toNat c.g.toNat c.b.toNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with h | h | h | h | h | h <;> rw [h] <;> split <;> decide

theorem rgbToAnsi16Bg_mem (c : RGB) : rgbToAnsi16Bg c ∈ ansi16BgCodes := by
  unfold rgbToAnsi16Bg ansi16BgCodes
  dsimp only
  split
  · split <;> decide
  · have hb := rgbHueBase_mem c.r.toNat c.g.toNat c.b.toNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with h | h | h | h | h | h <;> rw [h] <;> decide

theorem ansi16Fg_sgr_no_truecolor :
    ansi16FgCodes.all (fun n => !containsSub (sgr n) "38;2;" && !containsSub (sgr n) "48;2;") = true := by
  decide

theorem ansi16Bg_sgr_no_truecolor :
    ansi16BgCodes.all (fun n => !containsSub (sgr n) "38;2;" && !containsSub (sgr n) "48;2;") = true := by
  decide

theorem ansi16_attrs_no_truecolor :
    [bold, dim, italic, underline, reverse, reset].all
      (fun s => !containsSub s "38;2;" && !containsSub s "48;2;") = true := by
  decide

theorem fgM_ansi16_no_truecolor (isDark : Bool) (c : RGB) :
    containsSub (fgM .ansi16 isDark c) "38;2;" = false ∧
    containsSub (fgM .ansi16 isDark c) "48;2;" = false := by
  have hm := rgbToAnsi16Fg_mem isDark c
  have hall := List.all_eq_true.mp ansi16Fg_sgr_no_truecolor (rgbToAnsi16Fg isDark c) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
  exact hall

theorem bgM_ansi16_no_truecolor (c : RGB) :
    containsSub (bgM .ansi16 c) "38;2;" = false ∧
    containsSub (bgM .ansi16 c) "48;2;" = false := by
  have hm := rgbToAnsi16Bg_mem c
  have hall := List.all_eq_true.mp ansi16Bg_sgr_no_truecolor (rgbToAnsi16Bg c) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
  exact hall

theorem asciiSymbols_pure_ascii :
    (allGlyphs asciiSymbols).all isPrintableAscii = true := by
  decide

theorem asciiSymbols_forall_printable_ascii (g : String) (hg : g ∈ allGlyphs asciiSymbols)
    (c : Char) (hc : c ∈ g.toList) :
    32 ≤ c.toNat ∧ c.toNat ≤ 126 := by
  have h1 := List.all_eq_true.mp asciiSymbols_pure_ascii g hg
  have h2 := List.all_eq_true.mp h1 c hc
  simp only [isPrintableAsciiChar, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2

def isNearWhite (c : RGB) : Bool :=
  c.r.toNat > 210 && c.g.toNat > 210 && c.b.toNat > 210

theorem paintText_verbatim (t : Theme) (s : String) :
    t.paintText s = s := rfl

theorem paintText_no_esc (t : Theme) (s : String) (h : hasEsc s = false) :
    hasEsc (t.paintText s) = false := h

theorem paintTextBold_none_verbatim (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintTextBold s = s := by
  have hbeq : (t.mode == ColorMode.none) = true := by rw [hm]; decide
  simp [Theme.paintTextBold, hbeq]

private theorem prefix382_append_reset (cs : List Char) :
    ['3', '8', ';', '2', ';'].isPrefixOf (cs ++ ['\x1b', '[', '0', 'm']) =
      ['3', '8', ';', '2', ';'].isPrefixOf cs := by
  match cs with
  | [] => decide
  | [a] =>
    by_cases h : a = '3' <;> simp [h, List.isPrefixOf]
  | [a, b] =>
    by_cases h1 : a = '3' <;> by_cases h2 : b = '8' <;> simp [h1, h2, List.isPrefixOf]
  | [a, b, c] =>
    by_cases h1 : a = '3' <;> by_cases h2 : b = '8' <;> by_cases h3 : c = ';' <;> simp [h1, h2, h3, List.isPrefixOf]
  | [a, b, c, d] =>
    by_cases h1 : a = '3' <;> by_cases h2 : b = '8' <;> by_cases h3 : c = ';' <;> by_cases h4 : d = '2' <;> simp [h1, h2, h3, h4, List.isPrefixOf]
  | _ :: _ :: _ :: _ :: _ :: _ => rfl

private theorem containsSubList_append_reset (cs : List Char)
    (h : containsSubList cs ['3', '8', ';', '2', ';'] = false) :
    containsSubList (cs ++ ['\x1b', '[', '0', 'm']) ['3', '8', ';', '2', ';'] = false := by
  induction cs with
  | nil => decide
  | cons c rest ih =>
    simp only [containsSubList, List.cons_append, Bool.or_eq_false_iff] at h ⊢
    constructor
    · rw [← List.cons_append, prefix382_append_reset]
      exact h.1
    · exact ih h.2

private theorem containsSub_bold_reset_no_truecolor (s : String)
    (hs : containsSub s "38;2;" = false) :
    containsSub (bold ++ s ++ reset) "38;2;" = false := by
  have hbr : (bold ++ s ++ reset).toList =
      '\x1b' :: '[' :: '1' :: 'm' :: (s.toList ++ ['\x1b', '[', '0', 'm']) := by
    simp [bold, reset, esc, String.toList_append]
  unfold containsSub
  rw [hbr]
  have hnd : "38;2;".toList = ['3', '8', ';', '2', ';'] := by decide
  rw [hnd]
  simp only [containsSubList, List.isPrefixOf]
  have hmid : containsSubList s.toList ['3', '8', ';', '2', ';'] = false := by
    simpa [containsSub, hnd] using hs
  exact containsSubList_append_reset s.toList hmid

theorem paintTextBold_no_truecolor (t : Theme) (s : String)
    (hs : containsSub s "38;2;" = false) :
    containsSub (t.paintTextBold s) "38;2;" = false := by
  unfold Theme.paintTextBold
  cases hm : t.mode with
  | none =>
    simp
    exact hs
  | ansi16 =>
    split
    · exact hs
    · exact containsSub_bold_reset_no_truecolor s hs
  | truecolor =>
    split
    · exact hs
    · exact containsSub_bold_reset_no_truecolor s hs

theorem darkTheme_fg_no_near_white :
    [ darkTheme.border, darkTheme.text, darkTheme.muted,
      darkTheme.accent, darkTheme.accent2, darkTheme.ok,
      darkTheme.warn, darkTheme.err, darkTheme.str,
      darkTheme.var, darkTheme.op ].all (fun c => !isNearWhite c) = true := by
  decide

def lightThemeFgSlots : List RGB :=
  [ lightTheme.border, lightTheme.text, lightTheme.muted,
    lightTheme.accent, lightTheme.accent2, lightTheme.ok,
    lightTheme.warn, lightTheme.err, lightTheme.str,
    lightTheme.var, lightTheme.op ]

def darkThemeFgSlots : List RGB :=
  [ darkTheme.border, darkTheme.text, darkTheme.muted,
    darkTheme.accent, darkTheme.accent2, darkTheme.ok,
    darkTheme.warn, darkTheme.err, darkTheme.str,
    darkTheme.var, darkTheme.op ]

def isOrangeOrAmber (c : RGB) : Bool :=
  let r := c.r.toNat
  let g := c.g.toNat
  let b := c.b.toNat
  r ≥ g && g ≥ b + 45

def isPurpleOrMagenta (c : RGB) : Bool :=
  let r := c.r.toNat
  let g := c.g.toNat
  let b := c.b.toNat
  (r ≥ g && b ≥ g + 45) || (b > r && r ≥ g + 55)

def luma255 (c : RGB) : Nat :=
  (2126 * c.r.toNat + 7152 * c.g.toNat + 722 * c.b.toNat) / 10000

def isDualLegibleMuted (c : RGB) : Bool :=
  100 < luma255 c && luma255 c < 140

theorem lightTheme_fg_no_near_white :
    lightThemeFgSlots.all (fun c => !isNearWhite c) = true := by
  decide

theorem monoSurge_dark_no_orange :
    darkThemeFgSlots.all (fun c => !isOrangeOrAmber c) = true := by
  decide

theorem monoSurge_light_no_orange :
    lightThemeFgSlots.all (fun c => !isOrangeOrAmber c) = true := by
  decide

theorem monoSurge_dark_no_purple :
    darkThemeFgSlots.all (fun c => !isPurpleOrMagenta c) = true := by
  decide

theorem monoSurge_light_no_purple :
    lightThemeFgSlots.all (fun c => !isPurpleOrMagenta c) = true := by
  decide

theorem monoSurge_dark_muted_dual_legible :
    isDualLegibleMuted darkTheme.muted = true ∧ isDualLegibleMuted darkTheme.border = true := by
  decide

theorem monoSurge_light_muted_dual_legible :
    isDualLegibleMuted lightTheme.muted = true ∧ isDualLegibleMuted lightTheme.border = true := by
  decide

theorem rgbToAnsi16Fg_never_90 (isDark : Bool) (c : RGB) :
    rgbToAnsi16Fg isDark c ≠ 90 := by
  unfold rgbToAnsi16Fg
  dsimp only
  split
  · split <;> (try split) <;> decide
  · have hb := rgbHueBase_mem c.r.toNat c.g.toNat c.b.toNat
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h <;> rw [h] <;> split <;> decide

theorem resolveEnvSymbols_leash_wins (v : String) (hv : v ≠ "") (fallback : Option String) :
    resolveEnvSymbols (some v) fallback = some v := by
  have he : v.isEmpty = false := by
    cases h : v.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hv
  simp [resolveEnvSymbols, he]

theorem resolveEnvSymbols_fallback (fallback : Option String) :
    resolveEnvSymbols Option.none fallback = fallback := rfl

theorem resolveEnvSymbols_empty_fallback (fallback : Option String) :
    resolveEnvSymbols (some "") fallback = fallback := by
  simp [resolveEnvSymbols]

theorem shouldEmitOsc133_non_tty (repl json : Bool) (term : Option String) :
    shouldEmitOsc133 false repl json term = false := by
  simp [shouldEmitOsc133]

theorem shouldEmitOsc133_repl (isTty json : Bool) (term : Option String) :
    shouldEmitOsc133 isTty true json term = false := by
  simp [shouldEmitOsc133]

theorem shouldEmitOsc133_json (isTty repl : Bool) (term : Option String) :
    shouldEmitOsc133 isTty repl true term = false := by
  simp [shouldEmitOsc133]

theorem shouldEmitOsc133_linux (isTty repl json : Bool) :
    shouldEmitOsc133 isTty repl json (some "linux") = false := by
  unfold shouldEmitOsc133
  split <;> rfl

theorem shouldEmitOsc133_dumb (isTty repl json : Bool) :
    shouldEmitOsc133 isTty repl json (some "dumb") = false := by
  unfold shouldEmitOsc133
  split <;> rfl

theorem shouldEmitOsc133_xterm :
    shouldEmitOsc133 true false false (some "xterm-256color") = true := by
  decide

theorem osc133Mark_disabled (code : String) :
    osc133Mark false code = "" := rfl

theorem osc633Command_disabled (cmd : String) :
    osc633Command false cmd = "" := rfl

theorem paintErrLine_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintErrLine s = s := by
  simp [Theme.paintErrLine, hm]

theorem paintOkBadge_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintOkBadge s = s := by
  simp [Theme.paintOkBadge, hm]

theorem paintInfoBadge_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintInfoBadge s = s := by
  simp [Theme.paintInfoBadge, hm]

theorem paintSelectRow_none (t : Theme) (s : String) (hm : t.mode = .none) :
    t.paintSelectRow s = s := by
  simp [Theme.paintSelectRow, hm]

theorem paintErrLine_ansi16_eq_paint (t : Theme) (s : String) (hm : t.mode = .ansi16) :
    t.paintErrLine s = t.paint t.err s := by
  simp [Theme.paintErrLine, hm]

theorem paintOkBadge_ansi16_eq_paintBold (t : Theme) (s : String) (hm : t.mode = .ansi16) :
    t.paintOkBadge s = t.paintBold t.ok s := by
  simp [Theme.paintOkBadge, hm]

theorem paintInfoBadge_ansi16_eq_paint (t : Theme) (s : String) (hm : t.mode = .ansi16) :
    t.paintInfoBadge s = t.paint t.muted s := by
  simp [Theme.paintInfoBadge, hm]

theorem paintErrLine_tc_eq_paint (t : Theme) (s : String) (hm : t.mode = .truecolor) :
    t.paintErrLine s = t.paint t.err s := by
  simp [Theme.paintErrLine, hm]

theorem paintOkBadge_tc_eq_paintBold (t : Theme) (s : String) (hm : t.mode = .truecolor) :
    t.paintOkBadge s = t.paintBold t.ok s := by
  simp [Theme.paintOkBadge, hm]

theorem paintInfoBadge_tc_eq_paint (t : Theme) (s : String) (hm : t.mode = .truecolor) :
    t.paintInfoBadge s = t.paint t.muted s := by
  simp [Theme.paintInfoBadge, hm]

theorem parseThemePreset_roundtrip (p : ThemePreset) :
    parseThemePreset p.canonicalName = some p := by
  cases p <;> decide

theorem resolveThemePreset_default :
    resolveThemePreset Option.none Option.none = (.monoSurge, true) := by
  rfl

theorem resolveThemePreset_cli_overrides (envOpt : Option String) :
    resolveThemePreset (some "ink-ribbon") envOpt = (.inkRibbon, true) := by
  have h : parseThemeChoice "ink-ribbon" = some (.inkRibbon, true) := by decide
  simp [resolveThemePreset, h]

theorem resolveThemePreset_light_alias :
    resolveThemePreset Option.none (some "light") = (.monoSurge, false) := by
  decide

theorem resolveThemePreset_dark_alias :
    resolveThemePreset Option.none (some "dark") = (.monoSurge, true) := by
  decide

theorem allPresets_no_orange :
    allPresetThemes.all (fun t => (themeFgSlots t).all (fun c => !isOrangeOrAmber c)) = true := by
  decide

theorem allPresets_no_near_white :
    allPresetThemes.all (fun t => (themeFgSlots t).all (fun c => !isNearWhite c)) = true := by
  decide

end Leash.Style
