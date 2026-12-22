import Leash.Theme
import Leash.ShellAst

namespace Leash.Highlight

open Leash.Style
open Leash.ShellAst

def isBuiltin (w : String) : Bool :=
  match w with
  | "cd" | "pwd" | "env" | "reset" | "history" | "help" | "exit" | "export" | "set" | "unset"
  | "read" | "write" | "patch" | "ls" | "find" | "grep" | "stat" | "echo" | "printf" | "test" | "["
  | "alias" | "unalias" | "complete" | "source" | "." | "eval" | "exec" | "shift" | "return"
  | "trap" | "wait" | "jobs" | "fg" | "bg" | "kill" | "type" | "command" | "hash" | "umask"
  | "ulimit" | "let" | "getopts" | "true" | "false" | "local" | "readonly" | "times" | "break" | "continue"
  | ":" | "gen" | "sys" | "clear" | "theme" => true
  | _ => false

def isKeyword (w : String) : Bool :=
  match w with
  | "if" | "then" | "else" | "elif" | "fi" | "for" | "while" | "until" | "do" | "done" | "case"
  | "esac" | "in" | "function" | "select" | "!" | "{" | "}" => true
  | _ => false

def keepsCmdPosW (w : String) : Bool :=
  match w with
  | "if" | "then" | "else" | "elif" | "do" | "while" | "until" | "!" | "{" => true
  | _ => false

def isSpaceC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isOpC (c : Char) : Bool :=
  c == '|' || c == '&' || c == ';' || c == '<' || c == '>' || c == '(' || c == ')'

inductive Part where
  | base
  | squote
  | dquote
  | var
  | escape

def flush (k : Part) (cur : List Char) (out : List (Part × String)) : List (Part × String) :=
  if cur.isEmpty then out else (k, String.ofList cur.reverse) :: out

def takeWhileL (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if p c then
      let (a, b) := takeWhileL p rest
      (c :: a, b)
    else ([], c :: rest)

def takeUntilIncl (stop : Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: rest =>
    if c == stop then ([c], rest)
    else
      let (a, b) := takeUntilIncl stop rest
      (c :: a, b)

def scanVar (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | '$' :: '{' :: rest =>
    let (body, tail) := takeUntilIncl '}' rest
    some ('$' :: '{' :: body, tail)
  | '$' :: '(' :: rest =>
    let (body, tail) := takeUntilIncl ')' rest
    some ('$' :: '(' :: body, tail)
  | '$' :: c :: rest =>
    if isIdentStart c then
      let (nm, tail) := takeWhileL isIdentChar rest
      some ('$' :: c :: nm, tail)
    else if isSpecialParamChar c then some (['$', c], rest)
    else Option.none
  | _ => Option.none

def partsLoop : Nat → Part → List Char → List (Part × String) → List Char → List (Part × String)
  | 0, k, cur, out, _ => (flush k cur out).reverse
  | _ + 1, k, cur, out, [] => (flush k cur out).reverse
  | fuel + 1, k, cur, out, c :: rest =>
    match k with
    | .squote =>
      if c == '\'' then partsLoop fuel .base [] (flush .squote (c :: cur) out) rest
      else partsLoop fuel .squote (c :: cur) out rest
    | .dquote =>
      if c == '"' then partsLoop fuel .base [] (flush .dquote (c :: cur) out) rest
      else if c == '\\' then
        match rest with
        | d :: rest2 => partsLoop fuel .dquote (d :: c :: cur) out rest2
        | [] => partsLoop fuel .dquote (c :: cur) out rest
      else if c == '$' then
        match scanVar (c :: rest) with
        | some (v, tail) =>
          partsLoop fuel .dquote [] ((Part.var, String.ofList v) :: flush .dquote cur out) tail
        | Option.none => partsLoop fuel .dquote (c :: cur) out rest
      else partsLoop fuel .dquote (c :: cur) out rest
    | _ =>
      if c == '\'' then partsLoop fuel .squote [c] (flush .base cur out) rest
      else if c == '"' then partsLoop fuel .dquote [c] (flush .base cur out) rest
      else if c == '\\' then
        let pair := match rest with
          | d :: _ => String.ofList [c, d]
          | [] => String.ofList [c]
        partsLoop fuel .base [] ((Part.escape, pair) :: flush .base cur out) (rest.drop 1)
      else if c == '$' then
        match scanVar (c :: rest) with
        | some (v, tail) =>
          partsLoop fuel .base [] ((Part.var, String.ofList v) :: flush .base cur out) tail
        | Option.none => partsLoop fuel .base (c :: cur) out rest
      else partsLoop fuel .base (c :: cur) out rest

def wordParts (cs : List Char) : List (Part × String) :=
  partsLoop (cs.length + 1) .base [] [] cs

def renderParts (t : Theme) (base : String → String) (cs : List Char) : String :=
  String.join ((wordParts cs).map fun (k, s) =>
    match k with
    | .base => base s
    | .squote => t.paint t.str s
    | .dquote => t.paint t.str s
    | .var => t.paint t.var s
    | .escape => t.paint t.muted s)

def scanWordLoop : Nat → Nat → List Char → List Char → List Char × List Char
  | 0, _, acc, rest => (acc.reverse, rest)
  | _ + 1, _, acc, [] => (acc.reverse, [])
  | fuel + 1, q, acc, c :: rest =>
    if q == 1 then
      if c == '\'' then scanWordLoop fuel 0 (c :: acc) rest else scanWordLoop fuel 1 (c :: acc) rest
    else if q == 2 then
      if c == '"' then scanWordLoop fuel 0 (c :: acc) rest
      else if c == '\\' then
        match rest with
        | d :: r2 => scanWordLoop fuel 2 (d :: c :: acc) r2
        | [] => scanWordLoop fuel 2 (c :: acc) []
      else scanWordLoop fuel 2 (c :: acc) rest
    else if q == 3 then
      if c == '}' then scanWordLoop fuel 0 (c :: acc) rest else scanWordLoop fuel 3 (c :: acc) rest
    else if isSpaceC c || isOpC c then (acc.reverse, c :: rest)
    else if c == '\'' then scanWordLoop fuel 1 (c :: acc) rest
    else if c == '"' then scanWordLoop fuel 2 (c :: acc) rest
    else if c == '\\' then
      match rest with
      | d :: r2 => scanWordLoop fuel 0 (d :: c :: acc) r2
      | [] => scanWordLoop fuel 0 (c :: acc) []
    else if c == '$' then
      match rest with
      | '(' :: _ => if acc.isEmpty then scanWordLoop fuel 0 (c :: acc) rest else (acc.reverse, c :: rest)
      | '{' :: r2 => scanWordLoop fuel 3 ('{' :: c :: acc) r2
      | _ => scanWordLoop fuel 0 (c :: acc) rest
    else scanWordLoop fuel 0 (c :: acc) rest

def scanWord (cs : List Char) : List Char × List Char :=
  scanWordLoop (cs.length + 1) 0 [] cs

def splitAssign (cs : List Char) : Option (List Char × List Char) :=
  match cs with
  | c :: _ =>
    if isIdentStart c then
      let (nm, tail) := takeWhileL isIdentChar cs
      match tail with
      | '=' :: v => some (nm, v)
      | _ => Option.none
    else Option.none
  | [] => Option.none

def opList : List String :=
  [ "&&", "||", ";;", ">>", "<<", ">&", "<&", "&>", ">|", "$(", "|", "&", ";", ">", "<", "(", ")" ]

def matchOp (cs : List Char) : Option (String × List Char) :=
  match opList.find? (fun o => o.toList.isPrefixOf cs) with
  | some o => some (o, cs.drop o.length)
  | Option.none => Option.none

def matchFdRedir (cs : List Char) : Option (String × Bool × List Char) :=
  let (ds, tail) := takeWhileL Char.isDigit cs
  if ds.isEmpty then Option.none
  else
    match tail with
    | '>' :: '&' :: rest =>
      let (ds2, rest2) := takeWhileL (fun c => c.isDigit || c == '-') rest
      if ds2.isEmpty then some (String.ofList (ds ++ ['>', '&']), true, rest)
      else some (String.ofList (ds ++ ['>', '&'] ++ ds2), false, rest2)
    | '<' :: '&' :: rest =>
      let (ds2, rest2) := takeWhileL (fun c => c.isDigit || c == '-') rest
      some (String.ofList (ds ++ ['<', '&'] ++ ds2), ds2.isEmpty, rest2)
    | '>' :: '>' :: rest => some (String.ofList (ds ++ ['>', '>']), true, rest)
    | '>' :: rest => some (String.ofList (ds ++ ['>']), true, rest)
    | '<' :: rest => some (String.ofList (ds ++ ['<']), true, rest)
    | _ => Option.none

def opOpensCmd (o : String) : Bool :=
  o == "&&" || o == "||" || o == ";;" || o == "|" || o == "&" || o == ";" || o == "(" || o == "$("

def opIsRedir (o : String) : Bool :=
  o == ">" || o == ">>" || o == "<" || o == "<<" || o == ">&" || o == "<&" || o == "&>" || o == ">|"

def renderWord (t : Theme) (cmdPos : Bool) (redir : Bool) (w : List Char) : String × Bool :=
  let ws := String.ofList w
  if redir then
    (renderParts t (t.paintText) w, cmdPos)
  else if cmdPos then
    match splitAssign w with
    | some (nm, v) =>
      (t.paint t.var (String.ofList nm) ++ t.paintBold t.op "=" ++ renderParts t (t.paint t.str) v, true)
    | Option.none =>
      if isKeyword ws then (t.paintItalic t.accent ws, keepsCmdPosW ws)
      else if isBuiltin ws then (t.paintBold t.accent ws, false)
      else (renderParts t (t.paintTextBold) w, false)
  else
    match w with
    | '-' :: _ :: _ =>
      let (flag, tail) := takeWhileL (· != '=') w
      match tail with
      | '=' :: v => (t.paint t.accent2 (String.ofList flag) ++ t.paint t.muted "=" ++ renderParts t (t.paintText) v, false)
      | _ => (t.paint t.accent2 ws, false)
    | _ => (renderParts t (t.paintText) w, false)

def hlLoop (t : Theme) : Nat → Bool → Bool → List Char → String → String
  | 0, _, _, _, out => out
  | _ + 1, _, _, [], out => out
  | fuel + 1, cmdPos, redir, cs@(c :: rest), out =>
    if isSpaceC c then
      let (sp, tail) := takeWhileL isSpaceC cs
      hlLoop t fuel cmdPos redir tail (out ++ String.ofList sp)
    else if c == '#' then
      out ++ t.paint t.muted (String.ofList cs)
    else
      match matchFdRedir cs with
      | some (o, needsTarget, tail) => hlLoop t fuel cmdPos needsTarget tail (out ++ t.paintBold t.op o)
      | Option.none =>
        match matchOp cs with
        | some (o, tail) =>
          let nextCmd := if opOpensCmd o then true else if o == ")" then false else cmdPos
          hlLoop t fuel nextCmd (opIsRedir o) tail (out ++ t.paintBold t.op o)
        | Option.none =>
          let (w, tail) := scanWord cs
          if w.isEmpty then hlLoop t fuel cmdPos redir rest (out ++ t.paintText (String.ofList [c]))
          else
            let (rendered, nextCmd) := renderWord t cmdPos redir w
            hlLoop t fuel nextCmd false tail (out ++ rendered)

def highlightCmd (t : Theme) (line : String) : String :=
  if t.mode == .none then line
  else
    let cs := line.toList
    hlLoop t (cs.length + 1) true false cs ""

theorem highlightCmd_none (t : Theme) (line : String) (hm : t.mode = .none) :
    highlightCmd t line = line := by
  have hbeq : (t.mode == ColorMode.none) = true := by rw [hm]; decide
  simp [highlightCmd, hbeq]

end Leash.Highlight
