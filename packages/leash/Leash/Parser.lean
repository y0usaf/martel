import Leash.Config

namespace Leash.Parser

def isSpaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

def splitEq (s : String) : Option (String × String) :=
  let rec go (acc : List Char) : List Char → Option (String × String)
    | [] => none
    | '=' :: rest => some (String.ofList acc.reverse, String.ofList rest)
    | c :: rest => go (c :: acc) rest
  go [] s.toList

def unescapeDoubleChar (c : Char) : Char :=
  match c with
  | 'n' => '\n'
  | 'r' => '\r'
  | 't' => '\t'
  | '\\' => '\\'
  | '"' => '"'
  | _ => c

def tokenizeAux : List Char → Option Char → List Char → List String → Except String (List String)
  | [], some _, _, _ => .error "unterminated quote"
  | [], none, [], acc => .ok acc.reverse
  | [], none, cur, acc => .ok ((String.ofList cur.reverse) :: acc).reverse
  | c :: rest, none, cur, acc =>
    if c == ' ' || c == '\t' then
      if cur.isEmpty then
        tokenizeAux rest none [] acc
      else
        tokenizeAux rest none [] ((String.ofList cur.reverse) :: acc)
    else if c == '\'' then
      tokenizeAux rest (some '\'') cur acc
    else if c == '"' then
      tokenizeAux rest (some '"') cur acc
    else if c == '\\' then
      match rest with
      | [] => .error "trailing backslash"
      | next :: rest2 => tokenizeAux rest2 none (next :: cur) acc
    else
      tokenizeAux rest none (c :: cur) acc
  | c :: rest, some '\'', cur, acc =>
    if c == '\'' then
      tokenizeAux rest none cur acc
    else
      tokenizeAux rest (some '\'') (c :: cur) acc
  | c :: rest, some '"', cur, acc =>
    if c == '"' then
      tokenizeAux rest none cur acc
    else if c == '\\' then
      match rest with
      | [] => .error "unterminated quote"
      | next :: rest2 =>
        if next == '"' || next == '\\' || next == 'n' || next == 'r' || next == 't' then
          tokenizeAux rest2 (some '"') (unescapeDoubleChar next :: cur) acc
        else
          tokenizeAux rest2 (some '"') (next :: '\\' :: cur) acc
    else
      tokenizeAux rest (some '"') (c :: cur) acc
  | _ :: _, some _, _, _ => .error "invalid quote state"

def tokenize (s : String) : Except String (List String) :=
  tokenizeAux s.toList none [] []

def firstToken (line : String) : String :=
  let t := line.trimAscii.toString
  match tokenize t with
  | .ok (hd :: _) => hd
  | _ =>
    String.ofList (t.toList.takeWhile (fun c => !isSpaceChar c))

def isQuotedBuiltinCmd (line : String) : Bool :=
  let ft := firstToken line
  ft == "write" || ft == "patch"

def parseGrepFlags (args : List String) : Bool × Bool × Bool × List String :=
  let rec go (ci ln co : Bool) : List String → Bool × Bool × Bool × List String
    | "--" :: rest => (ci, ln, co, rest)
    | arg :: rest =>
      if arg.startsWith "-" && arg.length > 1 then
        let flags := arg.toList.drop 1
        if flags.all (fun c => c == 'i' || c == 'n' || c == 'c') then
          let ci' := ci || flags.contains 'i'
          let ln' := ln || flags.contains 'n'
          let co' := co || flags.contains 'c'
          go ci' ln' co' rest
        else
          (ci, ln, co, arg :: rest)
      else
        (ci, ln, co, arg :: rest)
    | [] => (ci, ln, co, [])
  go false false false args

def parseWriteHeredoc (input : String) : Option (String × String) :=
  let lines := input.splitOn "\n"
  match lines with
  | [] => none
  | head :: bodyLines =>
    let headTrim := head.trimAscii.toString
    if !headTrim.startsWith "write " then
      none
    else
      match headTrim.splitOn "<<" with
      | [left, right] =>
        let delimRaw := right.trimAscii.toString
        let delim := Leash.Config.stripMatchingQuotes delimRaw
        if delim.isEmpty then
          none
        else
          match tokenize left.trimAscii.toString with
          | .ok ["write", path] =>
            let rec collect (acc : List String) : List String → Option (List String)
              | [] => none
              | l :: rest =>
                if l == delim then
                  let trailing := rest.all (fun x => x.trimAscii.toString.isEmpty)
                  if trailing then some acc.reverse else none
                else
                  collect (l :: acc) rest
            match collect [] bodyLines with
            | none => none
            | some collected =>
              let content :=
                if collected.isEmpty then ""
                else String.intercalate "\n" collected ++ "\n"
              some (path, content)
          | _ => none
      | _ => none

end Leash.Parser
