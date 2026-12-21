import Std.Data.HashMap

namespace Tsp

structure Dec where
  mant : Int
  scale : Nat := 0
  deriving BEq, Inhabited, Repr

instance : OfNat Dec n := ⟨⟨n, 0⟩⟩
instance : Coe Nat Dec := ⟨fun n => ⟨n, 0⟩⟩
instance : Coe Int Dec := ⟨fun n => ⟨n, 0⟩⟩
instance : OfScientific Dec where
  ofScientific m neg e := if neg then ⟨m, e⟩ else ⟨(m * 10 ^ e : Nat), 0⟩

def Dec.ratio (part whole : Nat) : Dec :=
  if whole == 0 then 0 else ⟨(min part whole * 10000 / whole : Nat), 4⟩

def Dec.scaled (d : Dec) (n : Nat) : Int := d.mant * n / (10 ^ d.scale : Nat)

def Dec.floor (d : Dec) : Int := d.scaled 1

inductive Json where
  | null
  | bool (b : Bool)
  | num (d : Dec)
  | str (s : String)
  | arr (items : List Json)
  | obj (fields : List (String × Json))
  deriving BEq, Inhabited

namespace Json

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def escapeChar (c : Char) : String :=
  if c = '"' then "\\\""
  else if c = '\\' then "\\\\"
  else if c = '\n' then "\\n"
  else if c = ';' then "\\u003b"
  else if c.toNat < 32 then
    (("\\u00".push (hexDigit (c.toNat / 16 % 16))).push (hexDigit (c.toNat % 16)))
  else c.toString

def escape (s : String) : String := s.toList.foldl (fun out c => out ++ escapeChar c) ""

def quote (s : String) : String := "\"" ++ escape s ++ "\""

def digits (n : Nat) : String := Nat.repr n

def pad (n : Nat) : Nat → String
  | 0 => ""
  | w + 1 => (pad (n / 10) w).push (hexDigit (n % 10))

def renderDec (d : Dec) : String :=
  let n := d.mant.natAbs
  let sign := if d.mant < 0 then "-" else ""
  if d.scale = 0 then sign ++ digits n
  else sign ++ digits (n / 10 ^ d.scale) ++ "." ++ pad (n % 10 ^ d.scale) d.scale

mutual

def render : Json → String
  | null => "null"
  | bool true => "true"
  | bool false => "false"
  | num d => renderDec d
  | str s => quote s
  | arr items => "[" ++ renderItems items ++ "]"
  | obj fields => "{" ++ renderFields fields ++ "}"

def renderItems : List Json → String
  | [] => ""
  | [j] => render j
  | j :: rest => render j ++ "," ++ renderItems rest

def renderFields : List (String × Json) → String
  | [] => ""
  | [(k, j)] => quote k ++ ":" ++ render j
  | (k, j) :: rest => quote k ++ ":" ++ render j ++ "," ++ renderFields rest

end

def get? (j : Json) (key : String) : Option Json :=
  match j with
  | obj fields => fields.lookup key
  | _ => none

def str? : Json → Option String
  | str s => some s
  | _ => none

def bool? : Json → Option Bool
  | bool b => some b
  | _ => none

def dec? : Json → Option Dec
  | num d => some d
  | _ => none

def items? : Json → Option (List Json)
  | arr l => some l
  | _ => none

def getStr (j : Json) (key : String) : String := ((j.get? key).bind str?).getD ""

def getNat (j : Json) (key : String) (fallback : Nat := 0) : Nat :=
  (((j.get? key).bind dec?).map fun d => d.floor.toNat).getD fallback

def getBool (j : Json) (key : String) : Bool := ((j.get? key).bind bool?).getD false

def skip : List Char → List Char
  | c :: cs => if c == ' ' || c == '\n' || c == '\t' || c == '\r' then skip cs else c :: cs
  | [] => []

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - 48
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55
  else 0

def hex4 (a b c d : Char) : Nat := hexVal a * 4096 + hexVal b * 256 + hexVal c * 16 + hexVal d

def parseStr (out : String) : List Char → Option (String × List Char)
  | '"' :: cs => some (out, cs)
  | '\\' :: 'u' :: a :: b :: c :: d :: '\\' :: 'u' :: e :: f :: g :: h :: cs =>
    let hi := hex4 a b c d
    let lo := hex4 e f g h
    if 0xD800 ≤ hi && hi < 0xDC00 && 0xDC00 ≤ lo && lo < 0xE000 then
      parseStr (out.push (Char.ofNat (0x10000 + (hi - 0xD800) * 1024 + (lo - 0xDC00)))) cs
    else parseStr (out.push (Char.ofNat hi)) ('\\' :: 'u' :: e :: f :: g :: h :: cs)
  | '\\' :: 'u' :: a :: b :: c :: d :: cs => parseStr (out.push (Char.ofNat (hex4 a b c d))) cs
  | '\\' :: c :: cs =>
    let r := match c with
      | 'n' => '\n'
      | 't' => '\t'
      | 'r' => '\r'
      | 'b' => '\x08'
      | 'f' => '\x0c'
      | c => c
    parseStr (out.push r) cs
  | c :: cs => parseStr (out.push c) cs
  | [] => none

def parseDigits (n count : Nat) : List Char → Nat × Nat × List Char
  | c :: cs => if c.isDigit then parseDigits (n * 10 + (c.toNat - 48)) (count + 1) cs else (n, count, c :: cs)
  | [] => (n, count, [])

def parseExp (mant : Int) (scale : Nat) (cs : List Char) : Dec × List Char :=
  match cs with
  | e :: rest =>
    if e == 'e' || e == 'E' then
      let (neg, rest) := match rest with
        | '-' :: r => (true, r)
        | '+' :: r => (false, r)
        | r => (false, r)
      let (n, _, rest) := parseDigits 0 0 rest
      let n := min n 400
      if neg then (⟨mant, scale + n⟩, rest)
      else if n ≤ scale then (⟨mant, scale - n⟩, rest)
      else (⟨mant * (10 ^ (n - scale) : Nat), 0⟩, rest)
    else (⟨mant, scale⟩, cs)
  | [] => (⟨mant, scale⟩, [])

def parseNum (cs : List Char) : Option (Dec × List Char) :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | r => (false, r)
  let (n, count, cs) := parseDigits 0 0 cs
  if count == 0 then none
  else
    let (n, scale, cs) := match cs with
      | '.' :: r => parseDigits n 0 r
      | r => (n, 0, r)
    some (parseExp (if neg then -(n : Int) else n) scale cs)

mutual

def parseValue : Nat → List Char → Option (Json × List Char)
  | 0, _ => none
  | fuel + 1, cs =>
    match skip cs with
    | 't' :: 'r' :: 'u' :: 'e' :: r => some (bool true, r)
    | 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r => some (bool false, r)
    | 'n' :: 'u' :: 'l' :: 'l' :: r => some (null, r)
    | '"' :: r => (parseStr "" r).map fun (s, r) => (str s, r)
    | '[' :: r =>
      match skip r with
      | ']' :: r => some (arr [], r)
      | r => parseItems fuel [] r
    | '{' :: r =>
      match skip r with
      | '}' :: r => some (obj [], r)
      | r => parseFields fuel [] r
    | r => (parseNum r).map fun (d, r) => (num d, r)

def parseItems : Nat → List Json → List Char → Option (Json × List Char)
  | 0, _, _ => none
  | fuel + 1, acc, cs =>
    match parseValue fuel cs with
    | none => none
    | some (j, r) =>
      match skip r with
      | ',' :: r => parseItems fuel (j :: acc) r
      | ']' :: r => some (arr (j :: acc).reverse, r)
      | _ => none

def parseFields : Nat → List (String × Json) → List Char → Option (Json × List Char)
  | 0, _, _ => none
  | fuel + 1, acc, cs =>
    match skip cs with
    | '"' :: r =>
      match parseStr "" r with
      | none => none
      | some (k, r) =>
        match skip r with
        | ':' :: r =>
          match parseValue fuel r with
          | none => none
          | some (j, r) =>
            match skip r with
            | ',' :: r => parseFields fuel ((k, j) :: acc) r
            | '}' :: r => some (obj ((k, j) :: acc).reverse, r)
            | _ => none
        | _ => none
    | _ => none

end

def parse (s : String) : Option Json :=
  let cs := s.toList
  match parseValue (cs.length + 1) cs with
  | some (j, r) => if (skip r).isEmpty then some j else none
  | none => none

end Json

class Enc (α : Type) where
  enc : α → Json

export Enc (enc)

instance : Enc Json := ⟨id⟩
instance : Enc String := ⟨.str⟩
instance : Enc Bool := ⟨.bool⟩
instance : Enc Dec := ⟨.num⟩
instance : Enc Nat := ⟨fun n => .num n⟩
instance {α : Type} [Enc α] : Enc (List α) := ⟨fun l => .arr (l.map enc)⟩
instance {α : Type} [Enc α] : Enc (Option α) := ⟨fun o => (o.map enc).getD .null⟩

abbrev Props := List (String × Json)

def opt {α : Type} [Enc α] (key : String) (value : Option α) : Props :=
  (value.map fun v => (key, enc v)).toList

def flag (key : String) (on : Bool) : Props := if on then [(key, .bool true)] else []

def some1 {α : Type} [Enc α] (key : String) (values : List α) : Props :=
  if values.isEmpty then [] else [(key, enc values)]

end Tsp
