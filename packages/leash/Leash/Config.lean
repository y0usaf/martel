import Leash.Theme

namespace Leash.Config

open Leash.Style

inductive BannerMode where
  | left
  | center
  | none
  deriving DecidableEq

inductive HistControl where
  | none
  | ignoreSpace
  | ignoreDups
  | ignoreBoth
  | eraseDups
  deriving BEq, DecidableEq

def defaultHistSize : Nat := 2000

def maxHistSizeCap : Nat := 100000

def maxAliasDepth : Nat := 8

structure LeashConfig where
  aliases : List (String × String) := []
  completions : List (String × List String) := []
  themePreset : ThemePreset := .monoSurge
  themeDark : Bool := true
  symbols : Option SymbolPreset := Option.none
  histSize : Nat := defaultHistSize
  histControl : HistControl := .ignoreBoth
  bannerMode : BannerMode := .left

def lookupAssocCfg (k : String) : List (String × String) → Option String
  | [] => Option.none
  | (ek, ev) :: rest => if ek == k then some ev else lookupAssocCfg k rest

def envNonEmpty (env : List (String × String)) (k : String) : Option String :=
  match lookupAssocCfg k env with
  | some v => if v.isEmpty then Option.none else some v
  | Option.none => Option.none

def resolveRcPath (env : List (String × String)) : Option String :=
  match envNonEmpty env "LEASH_RC" with
  | some p => some p
  | Option.none =>
    match envNonEmpty env "XDG_CONFIG_HOME" with
    | some xdg => some (xdg ++ "/leash/rc")
    | Option.none =>
      match envNonEmpty env "HOME" with
      | some h => some (h ++ "/.config/leash/rc")
      | Option.none => Option.none

def parseNatChars : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if '0' ≤ c && c ≤ '9' then
      parseNatChars rest (acc * 10 + (c.toNat - '0'.toNat))
    else Option.none

def parseNatStr (s : String) : Option Nat :=
  let cs := (trimWs s).toList
  if cs.isEmpty then Option.none else parseNatChars cs 0

def splitColonChars : List Char → List Char → List String → List String
  | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
  | ':' :: rest, cur, acc => splitColonChars rest [] (String.ofList cur.reverse :: acc)
  | c :: rest, cur, acc => splitColonChars rest (c :: cur) acc

def parseBannerMode (s : String) : BannerMode :=
  match toLowerStr (trimWs s) with
  | "center" | "centered" => .center
  | "none" | "off" | "0" | "false" => .none
  | _ => .left

def bannerModeFromEnv (env : List (String × String)) : BannerMode :=
  match envNonEmpty env "LEASH_BANNER" with
  | some v => parseBannerMode v
  | Option.none => .left

def parseHistSize (s : String) : Nat :=
  match parseNatStr s with
  | some n => if n == 0 then defaultHistSize else min n maxHistSizeCap
  | Option.none => defaultHistSize

def parseHistControl (s : String) : HistControl :=
  let low := toLowerStr (trimWs s)
  if low.isEmpty || low == "none" then .none
  else
    let parts := (splitColonChars low.toList [] []).map trimWs
    let hasErase := parts.contains "erasedups"
    let hasBoth := parts.contains "ignoreboth"
    let hasSpace := parts.contains "ignorespace" || hasBoth
    let hasDups := parts.contains "ignoredups" || hasBoth
    if hasErase then .eraseDups
    else if hasSpace && hasDups then .ignoreBoth
    else if hasSpace then .ignoreSpace
    else if hasDups then .ignoreDups
    else .ignoreBoth

def histSizeFromEnv (env : List (String × String)) : Nat :=
  match envNonEmpty env "HISTSIZE" with
  | some s => parseHistSize s
  | Option.none => defaultHistSize

def histControlFromEnv (env : List (String × String)) : HistControl :=
  match envNonEmpty env "HISTCONTROL" with
  | some s => parseHistControl s
  | Option.none => .ignoreBoth

def trimHistory (maxSize : Nat) (hist : List String) : List String :=
  if hist.length > maxSize then hist.drop (hist.length - maxSize) else hist

def isLeadingSpace (s : String) : Bool :=
  match s.toList with
  | ' ' :: _ => true
  | '\t' :: _ => true
  | _ => false

def isBlankStr (s : String) : Bool :=
  (trimWs s).isEmpty

def recordHistory (maxSize : Nat) (ctrl : HistControl) (hist : List String) (line : String) : List String :=
  if isBlankStr line then trimHistory maxSize hist
  else
    let skipSpace := (ctrl == .ignoreSpace || ctrl == .ignoreBoth) && isLeadingSpace line
    let skipDup := (ctrl == .ignoreDups || ctrl == .ignoreBoth) && hist.getLast? == some line
    if skipSpace || skipDup then trimHistory maxSize hist
    else
      let base := if ctrl == .eraseDups then hist.filter (· != line) else hist
      trimHistory maxSize (base ++ [line])

def lookupAlias (aliases : List (String × String)) (name : String) : Option String :=
  lookupAssocCfg name aliases

def removeAlias (aliases : List (String × String)) (name : String) : List (String × String) :=
  aliases.filter (fun p => p.1 != name)

def setAlias (aliases : List (String × String)) (name val : String) : List (String × String) :=
  (name, val) :: removeAlias aliases name

def lookupCompletion (defs : List (String × List String)) (cmd : String) : List String :=
  match defs.find? (fun p => p.1 == cmd) with
  | some (_, words) => words
  | Option.none => []

def setCompletion (defs : List (String × List String)) (cmd : String) (words : List String) : List (String × List String) :=
  (cmd, words) :: defs.filter (fun p => p.1 != cmd)

def stripMatchingQuotes (s : String) : String :=
  let cs := s.toList
  match cs with
  | '\'' :: rest =>
    match rest.reverse with
    | '\'' :: midRev => String.ofList midRev.reverse
    | _ => s
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: midRev => String.ofList midRev.reverse
    | _ => s
  | _ => s

def tokenizeLoop : List Char → Option Char → Bool → List Char → List String → List String
  | [], _, _, cur, acc =>
    let out := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
    out.reverse
  | c :: rest, quote, escNext, cur, acc =>
    if escNext then
      tokenizeLoop rest quote false (c :: cur) acc
    else
      match quote with
      | some q =>
        if c == q then
          tokenizeLoop rest Option.none false (c :: cur) acc
        else if q == '"' && c == '\\' then
          tokenizeLoop rest quote true (c :: cur) acc
        else
          tokenizeLoop rest quote false (c :: cur) acc
      | Option.none =>
        if c == '\\' then
          tokenizeLoop rest Option.none true (c :: cur) acc
        else if c == '\'' || c == '"' then
          tokenizeLoop rest (some c) false (c :: cur) acc
        else if c == ' ' || c == '\t' || c == '\r' || c == '\n' then
          if cur.isEmpty then tokenizeLoop rest Option.none false [] acc
          else tokenizeLoop rest Option.none false [] (String.ofList cur.reverse :: acc)
        else
          tokenizeLoop rest Option.none false (c :: cur) acc

def tokenizeConfigLine (s : String) : List String :=
  tokenizeLoop s.toList Option.none false [] []

def validIdentName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    let isStart := c.isAlpha || c == '_'
    let isCont (x : Char) := x.isAlphanum || x == '_'
    isStart && rest.all isCont

def validAliasName (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c =>
    c != ' ' && c != '\t' && c != '\n' && c != '\r' &&
    c != '=' && c != '\'' && c != '"' && c != '/' && c != '\\' && c != '$')

def splitFirstEq : List Char → List Char → Option (String × String)
  | [], _ => Option.none
  | '=' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
  | c :: rest, acc => splitFirstEq rest (c :: acc)

def parseAliasDef (arg : String) : Option (String × String) :=
  match splitFirstEq arg.toList [] with
  | Option.none => Option.none
  | some (name, rawVal) =>
    if validAliasName name then some (name, stripMatchingQuotes rawVal)
    else Option.none

def isWordWs (c : Char) : Bool :=
  c == ' ' || c == '\t'

def isWordBreakAlias (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
  c == ';' || c == '|' || c == '&' || c == '(' || c == ')'

def splitLeadingWord (s : String) : String × String × String :=
  let cs := s.toList
  let (lead, afterLead) := cs.span isWordWs
  let (word, rest) := afterLead.span (fun c => !isWordBreakAlias c)
  (String.ofList lead, String.ofList word, String.ofList rest)

def firstWordOf (s : String) : String :=
  (splitLeadingWord s).2.1

def isQuotedWord (w : String) : Bool :=
  match w.toList with
  | '\'' :: _ => true
  | '"' :: _ => true
  | '\\' :: _ => true
  | _ => false

def expandAliasFuel : Nat → List String → List (String × String) → String → String
  | 0, _, _, line => line
  | fuel + 1, seen, aliases, line =>
    let (lead, word, rest) := splitLeadingWord line
    if word.isEmpty || isQuotedWord word || seen.contains word then line
    else
      match lookupAlias aliases word with
      | Option.none => line
      | some val =>
        let seen' := word :: seen
        let restExp :=
          if val.endsWith " " || val.endsWith "\t" then
            expandAliasFuel fuel seen' aliases rest
          else rest
        let combined := lead ++ val ++ restExp
        let nextWord := firstWordOf combined
        if nextWord != word && !seen'.contains nextWord then
          expandAliasFuel fuel seen' aliases combined
        else combined

def expandAlias (aliases : List (String × String)) (line : String) : String :=
  expandAliasFuel (aliases.length + maxAliasDepth) [] aliases line

inductive RcAction where
  | noop
  | aliasArgs (args : List String)
  | unaliasAll
  | unaliasNames (names : List String)
  | completeDef (cmd : String) (words : List String)
  | envAssign (key : String) (val : String)
  | execCmd (line : String)

def parseRcLine (line : String) : RcAction :=
  let t := trimWs line
  if t.isEmpty || t.startsWith "#" then .noop
  else
    let toks := tokenizeConfigLine t
    match toks with
    | [] => .noop
    | "alias" :: rest => .aliasArgs rest
    | "unalias" :: "-a" :: _ => .unaliasAll
    | "unalias" :: rest => .unaliasNames rest
    | "complete" :: cmd :: words =>
      if cmd.startsWith "-" then .execCmd t else .completeDef cmd words
    | "export" :: assign :: _ =>
      match splitFirstEq assign.toList [] with
      | some (k, v) =>
        if validIdentName k then .envAssign k (stripMatchingQuotes v)
        else .execCmd t
      | Option.none => .execCmd t
    | single :: [] =>
      match splitFirstEq single.toList [] with
      | some (k, v) =>
        if validIdentName k then .envAssign k (stripMatchingQuotes v)
        else .execCmd t
      | Option.none => .execCmd t
    | _ => .execCmd t

def applyEnvSetting (cfg : LeashConfig) (k v : String) : LeashConfig :=
  match k with
  | "LEASH_THEME" =>
    match parseThemeChoice v with
    | some (p, isDark) => { cfg with themePreset := p, themeDark := isDark }
    | Option.none => cfg
  | "LEASH_SYMBOLS" =>
    match parseSymbolPreset v with
    | some sy => { cfg with symbols := some sy }
    | Option.none => cfg
  | "HISTSIZE" =>
    { cfg with histSize := parseHistSize v }
  | "HISTCONTROL" =>
    { cfg with histControl := parseHistControl v }
  | "LEASH_BANNER" =>
    { cfg with bannerMode := parseBannerMode v }
  | _ => cfg

def applyAliasArgs (aliases : List (String × String)) : List String → List (String × String)
  | [] => aliases
  | arg :: rest =>
    match parseAliasDef arg with
    | some (k, v) => applyAliasArgs (setAlias aliases k v) rest
    | Option.none => applyAliasArgs aliases rest

def applyRcAction (cfg : LeashConfig) (act : RcAction) : LeashConfig × Option (String × String) × Option String :=
  match act with
  | .noop => (cfg, Option.none, Option.none)
  | .aliasArgs args =>
    ({ cfg with aliases := applyAliasArgs cfg.aliases args }, Option.none, Option.none)
  | .unaliasAll =>
    ({ cfg with aliases := [] }, Option.none, Option.none)
  | .unaliasNames names =>
    let al' := names.foldl removeAlias cfg.aliases
    ({ cfg with aliases := al' }, Option.none, Option.none)
  | .completeDef cmd words =>
    let ws := words.map stripMatchingQuotes |>.filter (fun w => !w.isEmpty)
    if cmd.isEmpty || ws.isEmpty then (cfg, Option.none, Option.none)
    else ({ cfg with completions := setCompletion cfg.completions cmd ws }, Option.none, Option.none)
  | .envAssign k v =>
    (applyEnvSetting cfg k v, some (k, v), Option.none)
  | .execCmd line =>
    (cfg, Option.none, some line)

def formatAliasEntry (k v : String) : String :=
  "alias " ++ k ++ "='" ++ v ++ "'"

def formatAllAliases (aliases : List (String × String)) : String :=
  let sorted := aliases.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  String.join (sorted.map (fun (k, v) => formatAliasEntry k v ++ "\n"))

def formatAllCompletions (defs : List (String × List String)) : String :=
  let sorted := defs.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  String.join (sorted.map (fun (cmd, ws) => "complete " ++ cmd ++ " " ++ String.intercalate " " ws ++ "\n"))

def configFromEnv (env : List (String × String)) : LeashConfig :=
  let (preset, isDark) := resolveThemePreset Option.none (envNonEmpty env "LEASH_THEME")
  let sy := (envNonEmpty env "LEASH_SYMBOLS").bind parseSymbolPreset
  { aliases := []
    completions := []
    themePreset := preset
    themeDark := isDark
    symbols := sy
    histSize := histSizeFromEnv env
    histControl := histControlFromEnv env
    bannerMode := bannerModeFromEnv env }

def loadRcLines (path : String) : IO (List String) := do
  try
    let fp := System.FilePath.mk path
    if !(← fp.pathExists) then return []
    let txt ← IO.FS.readFile fp
    let ls := (txt.splitOn "\n").map (fun l =>
      if l.endsWith "\r" then (l.dropEnd 1).toString else l)
    pure ls
  catch _ => pure []

def splitStmtsLoop : List Char → Option Char → Bool → List Char → List String → List String
  | [], _, _, cur, acc =>
    let s := trimWs (String.ofList cur.reverse)
    let out := if s.isEmpty then acc else s :: acc
    out.reverse
  | c :: rest, quote, escNext, cur, acc =>
    if escNext then
      splitStmtsLoop rest quote false (c :: cur) acc
    else
      match quote with
      | some q =>
        if c == q then splitStmtsLoop rest Option.none false (c :: cur) acc
        else if q == '"' && c == '\\' then splitStmtsLoop rest quote true (c :: cur) acc
        else splitStmtsLoop rest quote false (c :: cur) acc
      | Option.none =>
        if c == '\\' then splitStmtsLoop rest Option.none true (c :: cur) acc
        else if c == '\'' || c == '"' then splitStmtsLoop rest (some c) false (c :: cur) acc
        else if c == ';' || c == '\n' then
          let s := trimWs (String.ofList cur.reverse)
          let acc' := if s.isEmpty then acc else s :: acc
          splitStmtsLoop rest Option.none false [] acc'
        else
          splitStmtsLoop rest Option.none false (c :: cur) acc

def splitConfigStmts (src : String) : List String :=
  splitStmtsLoop src.toList Option.none false [] []

def isConfigBuiltinWord (w : String) : Bool :=
  w == "alias" || w == "unalias" || w == "complete"

def hasConfigBuiltinStmt (src : String) : Bool :=
  let stmts := splitConfigStmts src
  stmts.any (fun s => isConfigBuiltinWord (firstWordOf s) &&
    match tokenizeConfigLine s.trimAscii.toString with
    | "complete" :: a :: _ :: _ => !a.startsWith "-"
    | "complete" :: _ => false
    | _ => true)

theorem resolveRcPath_leash_rc_wins (p : String) (hp : p ≠ "") (rest : List (String × String)) :
    resolveRcPath (("LEASH_RC", p) :: rest) = some p := by
  have he : p.isEmpty = false := by
    cases h : p.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hp
  simp [resolveRcPath, envNonEmpty, lookupAssocCfg, he]

theorem resolveRcPath_xdg_fallback (xdg : String) (hx : xdg ≠ "") (home : String) :
    resolveRcPath [("XDG_CONFIG_HOME", xdg), ("HOME", home)] = some (xdg ++ "/leash/rc") := by
  have he : xdg.isEmpty = false := by
    cases h : xdg.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hx
  simp [resolveRcPath, envNonEmpty, lookupAssocCfg, he]

theorem resolveRcPath_home_fallback (home : String) (hh : home ≠ "") :
    resolveRcPath [("HOME", home)] = some (home ++ "/.config/leash/rc") := by
  have he : home.isEmpty = false := by
    cases h : home.isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hh
  simp [resolveRcPath, envNonEmpty, lookupAssocCfg, he]

theorem lookupAlias_setAlias_self (aliases : List (String × String)) (k v : String) :
    lookupAlias (setAlias aliases k v) k = some v := by
  simp [lookupAlias, setAlias, lookupAssocCfg]

private theorem lookupAssocCfg_filter_ne (aliases : List (String × String)) (k : String) :
    lookupAssocCfg k (aliases.filter (fun p => p.1 != k)) = Option.none := by
  induction aliases with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter]
    split
    · rename_i hne
      have hbeq : (hd.1 == k) = false := by
        simpa [bne] using hne
      simp [lookupAssocCfg, hbeq, ih]
    · exact ih

theorem lookupAlias_removeAlias_self (aliases : List (String × String)) (k : String) :
    lookupAlias (removeAlias aliases k) k = Option.none := by
  exact lookupAssocCfg_filter_ne aliases k

theorem expandAliasFuel_zero (seen : List String) (aliases : List (String × String)) (line : String) :
    expandAliasFuel 0 seen aliases line = line := rfl

theorem expandAlias_empty_aliases (line : String) :
    expandAlias [] line = line := by
  unfold expandAlias maxAliasDepth expandAliasFuel
  dsimp only
  split
  · rfl
  · simp [lookupAlias, lookupAssocCfg]

theorem expandAlias_non_alias (aliases : List (String × String)) (line : String)
    (h : lookupAlias aliases (firstWordOf line) = Option.none) :
    expandAlias aliases line = line := by
  unfold expandAlias maxAliasDepth expandAliasFuel
  dsimp only
  split
  · rfl
  · have hl : lookupAlias aliases (splitLeadingWord line).2.1 = Option.none := h
    simp [hl]

theorem trimHistory_length_le (maxSize : Nat) (hist : List String) :
    (trimHistory maxSize hist).length ≤ maxSize := by
  unfold trimHistory
  split
  · simp [List.length_drop]
    omega
  · omega

theorem recordHistory_length_le (maxSize : Nat) (ctrl : HistControl) (hist : List String) (line : String) :
    (recordHistory maxSize ctrl hist line).length ≤ maxSize := by
  unfold recordHistory
  split
  · exact trimHistory_length_le maxSize hist
  · dsimp only
    split
    · exact trimHistory_length_le maxSize hist
    · exact trimHistory_length_le maxSize _

theorem recordHistory_ignorespace (maxSize : Nat) (hist : List String) (rest : String) :
    recordHistory maxSize .ignoreSpace hist (" " ++ rest) = trimHistory maxSize hist := by
  unfold recordHistory
  split
  · rfl
  · have hs : isLeadingSpace (" " ++ rest) = true := by
      unfold isLeadingSpace
      rw [String.toList_append]
      simp
    have hsp : (HistControl.ignoreSpace == HistControl.ignoreSpace) = true := by decide
    simp [hs, hsp]

theorem recordHistory_ignoreboth_space (maxSize : Nat) (hist : List String) (rest : String) :
    recordHistory maxSize .ignoreBoth hist (" " ++ rest) = trimHistory maxSize hist := by
  unfold recordHistory
  split
  · rfl
  · have hs : isLeadingSpace (" " ++ rest) = true := by
      unfold isLeadingSpace
      rw [String.toList_append]
      simp
    have hbo : (HistControl.ignoreBoth == HistControl.ignoreBoth) = true := by decide
    simp [hs, hbo]

theorem recordHistory_ignoredups_same (maxSize : Nat) (hist : List String) (line : String)
    (hl : hist.getLast? = some line) :
    recordHistory maxSize .ignoreDups hist line = trimHistory maxSize hist := by
  unfold recordHistory
  split
  · rfl
  · have hdp : (HistControl.ignoreDups == HistControl.ignoreDups) = true := by decide
    simp [hl, hdp]

private theorem count_filter_ne_zero (xs : List String) (x : String) :
    (xs.filter (· != x)).count x = 0 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter]
    split
    · rename_i hne
      have hbeq : (hd == x) = false := by
        simpa [bne] using hne
      have hne' : hd ≠ x := by
        intro heq
        subst heq
        simp at hbeq
      rw [List.count_cons, ih]
      simp [hne']
    · exact ih

private theorem count_drop_le (xs : List String) (k : Nat) (x : String) :
    (xs.drop k).count x ≤ xs.count x := by
  induction k generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons hd tl =>
      simp only [List.drop_succ_cons]
      have h1 := ih tl
      rw [List.count_cons]
      omega

private theorem trimHistory_count_le (maxSize : Nat) (xs : List String) (x : String) :
    (trimHistory maxSize xs).count x ≤ xs.count x := by
  unfold trimHistory
  split
  · exact count_drop_le xs _ x
  · exact Nat.le_refl _

theorem recordHistory_erasedups_count_le_one (maxSize : Nat) (hist : List String) (line : String)
    (hne : isBlankStr line = false) :
    (recordHistory maxSize .eraseDups hist line).count line ≤ 1 := by
  unfold recordHistory
  have h1 : (HistControl.eraseDups == HistControl.ignoreSpace) = false := by decide
  have h2 : (HistControl.eraseDups == HistControl.ignoreBoth) = false := by decide
  have h3 : (HistControl.eraseDups == HistControl.ignoreDups) = false := by decide
  have h4 : (HistControl.eraseDups == HistControl.eraseDups) = true := by decide
  simp only [hne, h1, h2, h3, h4, Bool.false_eq_true, Bool.false_or, Bool.false_and, ↓reduceIte]
  have htrim := trimHistory_count_le maxSize (hist.filter (· != line) ++ [line]) line
  have hcnt : (hist.filter (· != line) ++ [line]).count line = 1 := by
    rw [List.count_append, count_filter_ne_zero]
    simp
  omega

theorem parseHistControl_ignoreboth :
    parseHistControl "ignoreboth" = .ignoreBoth := by
  decide

theorem parseHistSize_zero_default :
    parseHistSize "0" = defaultHistSize := by
  decide

theorem parseHistSize_bounds (s : String) :
    0 < parseHistSize s ∧ parseHistSize s ≤ maxHistSizeCap := by
  unfold parseHistSize
  cases parseNatStr s with
  | none => decide
  | some n =>
    dsimp only
    split
    · decide
    · rename_i hne
      have hpos : 0 < n := by
        cases n with
        | zero => simp at hne
        | succ k => omega
      unfold maxHistSizeCap
      omega

theorem parseBannerMode_center :
    parseBannerMode "center" = .center := by
  decide

theorem parseBannerMode_none :
    parseBannerMode "none" = .none := by
  decide

theorem parseBannerMode_default :
    parseBannerMode "" = .left := by
  decide

end Leash.Config
