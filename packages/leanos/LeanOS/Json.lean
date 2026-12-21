namespace LeanOS.Json

inductive Val where
  | null
  | bool (b : Bool)
  | num (n : Int) (integral : Bool)
  | str (s : String)
  | arr (xs : Array Val)
  | obj (kvs : Array (String × Val))
  deriving Inhabited

def Val.get? (v : Val) (k : String) : Option Val :=
  match v with
  | .obj kvs => (kvs.find? (fun e => e.1 == k)).map (·.2)
  | _ => none

def Val.str? (v : Val) (k : String) : Option String :=
  match v.get? k with
  | some (.str s) => some s
  | _ => none

def Val.bool? (v : Val) (k : String) : Option Bool :=
  match v.get? k with
  | some (.bool b) => some b
  | _ => none

def Val.int? (v : Val) (k : String) : Option Int :=
  match v.get? k with
  | some (.num n true) => some n
  | _ => none

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

abbrev P := ExceptT String (StateM (Array Char × Nat))

def peek : P (Option Char) := do
  let (cs, i) ← get
  return cs[i]?

def next : P Char := do
  let (cs, i) ← get
  match cs[i]? with
  | some c => set (cs, i + 1); return c
  | none => throw "unexpected end of input"

partial def skipWs : P Unit := do
  match ← peek with
  | some c => if c == ' ' || c == '\n' || c == '\r' || c == '\t' then do let _ ← next; skipWs
  | none => pure ()

def expectChar (c : Char) : P Unit := do
  let d ← next
  if d != c then throw s!"expected '{c}', got '{d}'"

def hex4 : P Nat := do
  let mut v := 0
  for _ in [0:4] do
    match hexVal (← next) with
    | some d => v := v * 16 + d
    | none => throw "bad \\u escape"
  return v

partial def strBody (acc : String) : P String := do
  let c ← next
  if c == '"' then return acc
  if c != '\\' then return ← strBody (acc.push c)
  let e ← next
  match e with
  | '"' => strBody (acc.push '"')
  | '\\' => strBody (acc.push '\\')
  | '/' => strBody (acc.push '/')
  | 'b' => strBody (acc.push (Char.ofNat 8))
  | 'f' => strBody (acc.push (Char.ofNat 12))
  | 'n' => strBody (acc.push '\n')
  | 'r' => strBody (acc.push '\r')
  | 't' => strBody (acc.push '\t')
  | 'u' =>
    let hi ← hex4
    if 0xD800 ≤ hi && hi < 0xDC00 then
      expectChar '\\'
      expectChar 'u'
      let lo ← hex4
      strBody (acc.push (Char.ofNat (0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00))))
    else
      strBody (acc.push (Char.ofNat hi))
  | _ => throw s!"bad escape \\{e}"

partial def digits (acc : Nat) (n : Nat) : P (Nat × Nat) := do
  match ← peek with
  | some c => if c.isDigit then do let _ ← next; digits (acc * 10 + (c.toNat - 48)) (n + 1) else return (acc, n)
  | none => return (acc, n)

def number : P Val := do
  let neg ← do if (← peek) == some '-' then do let _ ← next; pure true else pure false
  let (v, n) ← digits 0 0
  if n == 0 then throw "bad number"
  let mut integral := true
  if (← peek) == some '.' then
    let _ ← next
    let _ ← digits 0 0
    integral := false
  if (← peek) == some 'e' || (← peek) == some 'E' then
    let _ ← next
    if (← peek) == some '+' || (← peek) == some '-' then let _ ← next
    let _ ← digits 0 0
    integral := false
  return .num (if neg then -(v : Int) else v) integral

def lit (w : String) (v : Val) : P Val := do
  for c in w.toList do expectChar c
  return v

mutual
partial def value : P Val := do
  skipWs
  match ← peek with
  | some '{' => let _ ← next; object #[]
  | some '[' => let _ ← next; array #[]
  | some '"' => let _ ← next; return .str (← strBody "")
  | some 't' => lit "true" (.bool true)
  | some 'f' => lit "false" (.bool false)
  | some 'n' => lit "null" .null
  | some _ => number
  | none => throw "unexpected end of input"

partial def object (acc : Array (String × Val)) : P Val := do
  skipWs
  if (← peek) == some '}' then let _ ← next; return .obj acc
  if !acc.isEmpty then
    expectChar ','
    skipWs
  expectChar '"'
  let k ← strBody ""
  skipWs
  expectChar ':'
  let v ← value
  object (acc.push (k, v))

partial def array (acc : Array Val) : P Val := do
  skipWs
  if (← peek) == some ']' then let _ ← next; return .arr acc
  if !acc.isEmpty then expectChar ','
  let v ← value
  array (acc.push v)
end

def parse (s : String) : Except String Val :=
  let act : P Val := do
    let v ← value
    skipWs
    if (← peek).isSome then throw "trailing characters"
    return v
  (act.run.run (s.toList.toArray, 0)).1

def hex2 (n : Nat) : String :=
  let d := fun (k : Nat) => if k < 10 then Char.ofNat (48 + k) else Char.ofNat (87 + k)
  String.ofList ['0', '0', d (n / 16), d (n % 16)]

def quote (s : String) : String :=
  let body := s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c == '\n' then acc ++ "\\n"
    else if c == '\r' then acc ++ "\\r"
    else if c == '\t' then acc ++ "\\t"
    else if c.toNat < 32 then acc ++ "\\u" ++ hex2 c.toNat
    else acc.push c) ""
  "\"" ++ body ++ "\""

end LeanOS.Json
