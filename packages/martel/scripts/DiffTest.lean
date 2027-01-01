import Std.Data.HashSet
namespace DiffTest

inductive T where
  | nat | int | bool | char | str | ba | unit
  | word (k : Nat)
  | arr (a : T)
  | list (a : T)
  | opt (a : T)
  | prod (a b : T)
  | fn (a b : T)
  | user (k : Nat)
  deriving BEq, Inhabited, Repr

inductive Tm where
  | s (x : String)
  | cat (a b : Tm)
  | ty (t : T) (a : Tm)
  | stmt (a : Tm)
  | nil
  deriving BEq, Inhabited

def Tm.renderGo : Tm → String → String
  | .s x, acc => acc ++ x
  | .cat a b, acc => b.renderGo (a.renderGo acc)
  | .ty _ a, acc => a.renderGo acc
  | .stmt a, acc => a.renderGo acc
  | .nil, acc => acc

def Tm.render (t : Tm) : String := t.renderGo ""

instance : Coe String Tm := ⟨.s⟩
instance : Append Tm := ⟨.cat⟩

def joinTm (sep : String) : List Tm → Tm
  | [] => .nil
  | [a] => a
  | a :: rest => .cat a (.cat (.s sep) (joinTm sep rest))

def wordNames : Array String :=
  #["UInt8", "UInt16", "UInt32", "UInt64", "USize", "Int8", "Int16", "Int32", "Int64", "ISize"]

def wordBits (k : Nat) : Nat := #[8, 16, 32, 64, 64, 8, 16, 32, 64, 64][k]!

def T.render : T → String
  | .nat => "Nat"
  | .int => "Int"
  | .bool => "Bool"
  | .char => "Char"
  | .str => "String"
  | .ba => "ByteArray"
  | .unit => "Unit"
  | .word k => wordNames[k]!
  | .arr a => s!"(Array {a.render})"
  | .list a => s!"(List {a.render})"
  | .opt a => s!"(Option {a.render})"
  | .prod a b => s!"({a.render} × {b.render})"
  | .fn a b => s!"({a.render} → {b.render})"
  | .user k => s!"U{k}"

def T.dflt : T → String
  | .nat => "0"
  | .int => "0"
  | .bool => "false"
  | .char => "'a'"
  | .str => "\"\""
  | .ba => "ByteArray.empty"
  | .unit => "()"
  | .word _ => "0"
  | .arr _ => "#[]"
  | .list _ => "[]"
  | .opt _ => "none"
  | .prod a b => s!"({a.dflt}, {b.dflt})"
  | .fn _ b => s!"(fun _ => {b.dflt})"
  | .user k => s!"U{k}.dv"

def T.hasFn : T → Bool
  | .fn .. => true
  | .arr a | .list a | .opt a => a.hasFn
  | .prod a b => a.hasFn || b.hasFn
  | _ => false

structure Op where
  res : T
  args : List T
  tmpl : String
  deriving Inhabited

def op (r : T) (a : List T) (s : String) : Op := ⟨r, a, s⟩

def natOps : List Op :=
  (["+", "-", "*", "/", "%", "&&&", "|||", "^^^"].map fun o => op .nat [.nat, .nat] s!"($0 {o} $1)") ++
  (["<", "≤", "=", "≠", ">"].map fun o => op .bool [.nat, .nat] s!"(decide ($0 {o} $1))") ++
  [ op .nat [.nat, .nat] "($0 <<< ($1 % 130))",
    op .nat [.nat, .nat] "($0 >>> ($1 % 200))",
    op .nat [.nat, .nat] "($0 >>> $1)",
    op .nat [.nat, .nat] "(($0 % 100000) ^ ($1 % 9))",
    op .nat [.nat, .nat] "(Nat.gcd $0 $1)",
    op .nat [.nat, .nat] "(min $0 $1)",
    op .nat [.nat, .nat] "(max $0 $1)",
    op .nat [.nat, .nat] "(Nat.lcm $0 $1)",
    op .nat [.nat] "(Nat.log2 $0)",
    op .nat [.nat] "(Nat.succ $0)",
    op .nat [.nat] "(Nat.pred $0)",
    op .nat [.nat, .nat, .nat] "(Nat.powMod $0 ($1 % 50) $2)",
    op .bool [.nat, .nat] "(Nat.testBit $0 $1)",
    op .bool [.nat, .nat] "($0 == $1)",
    op .str [.nat] "(toString $0)",
    op .str [.nat, .nat] "(String.ofList (Nat.toDigits ($0 % 15 + 2) $1))",
    op .int [.nat, .nat] "(Int.subNatNat $0 $1)",
    op .int [.nat] "(Int.ofNat $0)",
    op .int [.nat] "(Int.negSucc $0)" ]

def intOps : List Op :=
  (["+", "-", "*", "/", "%"].map fun o => op .int [.int, .int] s!"($0 {o} $1)") ++
  (["<", "≤", "=", "≠"].map fun o => op .bool [.int, .int] s!"(decide ($0 {o} $1))") ++
  [ op .int [.int, .int] "(Int.tdiv $0 $1)",
    op .int [.int, .int] "(Int.tmod $0 $1)",
    op .int [.int, .int] "(Int.fdiv $0 $1)",
    op .int [.int, .int] "(Int.fmod $0 $1)",
    op .int [.int] "(- $0)",
    op .int [.int, .nat] "($0 >>> ($1 % 80))",
    op .int [.int, .nat] "(($0 % 1000) ^ ($1 % 7))",
    op .int [.int, .int] "(min $0 $1)",
    op .nat [.int] "(Int.natAbs $0)",
    op .nat [.int] "(Int.toNat $0)",
    op .int [.int] "(Int.sign $0)",
    op .str [.int] "(toString $0)",
    op .bool [.int, .int] "($0 == $1)" ]

def wordOps (k : Nat) : List Op :=
  let w := T.word k
  let n := wordNames[k]!
  (["+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>"].map fun o => op w [w, w] s!"($0 {o} $1)") ++
  (["<", "≤", "=", "≠"].map fun o => op .bool [w, w] s!"(decide ($0 {o} $1))") ++
  [ op .bool [w, w] "($0 == $1)",
    op w [w] "(~~~ $0)",
    op w [w] "(- $0)",
    op w [w, w] "(max $0 $1)",
    op .str [w] "(toString $0)" ] ++
  (if k < 5 then
    [ op .nat [w] s!"({n}.toNat $0)",
      op w [.nat] s!"({n}.ofNat $0)",
      op w [.nat] s!"(Nat.to{n} $0)",
      op w [w] s!"({n}.log2 $0)" ] ++
    (((List.range 5).filter (· != k)).map fun j => op (.word j) [w] s!"({n}.to{wordNames[j]!} $0)")
  else
    [ op .int [w] s!"({n}.toInt $0)",
      op w [.int] s!"({n}.ofInt $0)",
      op w [w] s!"({n}.abs $0)" ])

def strOps : List Op :=
  [ op .str [.str, .str] "($0 ++ $1)",
    op .str [.str, .str, .str] "($0 ++ $1 ++ $2)",
    op .str [.str, .char] "(String.push $0 $1)",
    op .nat [.str] "(String.length $0)",
    op .nat [.str] "(String.utf8ByteSize $0)",
    op .str [.str] "(String.toUpper $0)",
    op .str [.str] "(String.toLower $0)",
    op .str [.str] "(String.capitalize $0)",
    op .str [.str] "(String.trimAscii $0).toString",
    op .str [.str, .nat] "(String.take $0 ($1 % 9)).toString",
    op .str [.str, .nat] "(String.drop $0 ($1 % 9)).toString",
    op .str [.str, .nat] "(String.takeEnd $0 ($1 % 9)).toString",
    op .str [.str, .nat] "(String.dropEnd $0 ($1 % 9)).toString",
    op .str [.str, .char] "(String.takeWhile $0 (· != $1)).toString",
    op .str [.str, .char] "(String.dropWhile $0 (· != $1)).toString",
    op .str [.str, .nat, .char] "(String.pushn $0 $2 ($1 % 9))",
    op .str [.str, .str, .str] "(String.replace $0 $1 $2)",
    op (.list .str) [.str, .str] "(String.splitOn $0 $1)",
    op (.list .str) [.str, .char] "(String.split $0 $1).toStringList",
    op .str [.str, .list .str] "(String.intercalate $0 $1)",
    op .str [.list .str] "(String.join $0)",
    op .bool [.str, .str] "(String.startsWith $0 $1)",
    op .bool [.str, .str] "(String.endsWith $0 $1)",
    op .bool [.str, .char] "(String.contains $0 $1)",
    op .bool [.str, .str] "(String.contains $0 $1)",
    op .bool [.str] "(String.isEmpty $0)",
    op .bool [.str] "(String.isNat $0)",
    op (.opt .nat) [.str] "(String.toNat? $0)",
    op (.opt .int) [.str] "(String.toInt? $0)",
    op .bool [.str, .str] "($0 == $1)",
    op .bool [.str, .str] "(decide ($0 < $1))",
    op .bool [.str, .str] "(compare $0 $1).isLT",
    op .char [.str] "(String.front $0)",
    op .char [.str] "(String.back $0)",
    op .char [.str, .nat] "(String.Pos.Raw.get $0 ⟨$1⟩)",
    op .nat [.str, .nat] "(String.Pos.Raw.next $0 ⟨$1⟩).byteIdx",
    op .nat [.str, .nat] "(String.Pos.Raw.prev $0 ⟨$1⟩).byteIdx",
    op .bool [.str, .nat] "(String.Pos.Raw.atEnd $0 ⟨$1⟩)",
    op .str [.str, .nat, .nat] "(String.Pos.Raw.extract $0 ⟨$1⟩ ⟨$2⟩)",
    op .str [.str, .nat, .char] "(String.Pos.Raw.set $0 ⟨$1⟩ $2)",
    op .bool [.str, .nat] "(String.Pos.Raw.isValid $0 ⟨$1⟩)",
    op .ba [.str] "(String.toUTF8 $0)",
    op (.word 3) [.str] "(hash $0)",
    op (.list .char) [.str] "(String.toList $0)",
    op .str [.list .char] "(String.ofList $0)",
    op .str [.str, .fn .char .char] "(String.map $1 $0)",
    op .bool [.str, .fn .char .bool] "(String.any $0 $1)",
    op .nat [.str, .nat, .fn .nat (.fn .char .nat)] "(String.foldl $2 $1 $0)",
    op .str [.str] "(String.quote $0)",
    op .str [.str] "(repr $0).pretty" ]

def charOps : List Op :=
  [ op .nat [.char] "(Char.toNat $0)",
    op (.word 2) [.char] "(Char.val $0)",
    op .char [.nat] "(Char.ofNat $0)",
    op .char [.char] "(Char.toUpper $0)",
    op .bool [.char] "(Char.isAlpha $0)",
    op .bool [.char] "(Char.isDigit $0)",
    op .bool [.char] "(Char.isWhitespace $0)",
    op .bool [.char, .char] "($0 == $1)",
    op .bool [.char, .char] "(decide ($0 < $1))",
    op .nat [.char] "(Char.utf8Size $0)",
    op .str [.char] "(String.singleton $0)",
    op .str [.char] "(toString $0)" ]

def baOps : List Op :=
  let w := T.word 0
  [ op .ba [.ba, w] "(ByteArray.push $0 $1)",
    op .ba [.ba, .ba] "($0 ++ $1)",
    op .ba [.ba, .nat, .nat] "(ByteArray.extract $0 ($1 % 100000) ($2 % 100000))",
    op .nat [.ba] "(ByteArray.size $0)",
    op w [.ba, .nat] "(ByteArray.get! $0 $1)",
    op w [.ba, .nat] "($0[$1]!)",
    op w [.ba, .nat, w] "(if h : $1 < ($0).size then ($0)[$1] else $2)",
    op .ba [.ba, .nat, w] "(ByteArray.set! $0 $1 $2)",
    op (.list w) [.ba] "(ByteArray.toList $0)",
    op .ba [.ba, .nat, .ba, .nat, .nat] "(ByteArray.copySlice $0 ($1 % 100000) $2 ($3 % 100000) ($4 % 100000))",
    op .ba [.ba, .nat, .ba, .nat, .nat] "(ByteArray.copySlice $0 ($1 % 9) $2 ($3 % 9) ($4 % 9) false)",
    op .bool [.ba, .ba] "($0 == $1)",
    op .bool [.ba] "(ByteArray.isEmpty $0)",
    op (.word 3) [.ba] "(hash $0)",
    op (.opt .str) [.ba] "(String.fromUTF8? $0)",
    op .bool [.ba] "(ByteArray.validateUTF8 $0)",
    op .ba [.arr w] "(ByteArray.mk $0)",
    op (.arr w) [.ba] "(ByteArray.data $0)",
    op .ba [.list w] "(List.toByteArray $0)",
    op (.word 3) [.ba] "(ByteArray.toUInt64LE! ($0 ++ ByteArray.mk #[1,2,3,4,5,6,7,8]))",
    op .nat [.ba, .nat, .fn .nat (.fn w .nat)] "(ByteArray.foldl $2 $1 $0)",
    op .nat [.ba, w] "(bcount $0 $1)",
    op (.word 4) [.ba, w, .nat] "(bcountFrom $0 $1 0 ($0).usize (USize.ofNat $2))",
    op .nat [.ba, w] "(bfind $0 $1)" ]

def boolOps : List Op :=
  [ op .bool [.bool, .bool] "($0 && $1)",
    op .bool [.bool, .bool] "($0 || $1)",
    op .bool [.bool, .bool] "(xor $0 $1)",
    op .bool [.bool] "(!$0)",
    op .nat [.bool] "(Bool.toNat $0)",
    op (.word 3) [.bool] "(Bool.toUInt64 $0)",
    op .str [.bool] "(toString $0)",
    op (.word 3) [.word 3, .word 3] "(mixHash $0 $1)",
    op (.word 3) [.nat] "(hash $0)",
    op (.word 3) [.int] "(hash $0)" ]

def allOps : List Op :=
  natOps ++ intOps ++ (List.range 10).flatMap wordOps ++ strOps ++ charOps ++ baOps ++ boolOps

def opId (o : Op) : String :=
  s!"{o.tmpl} : {" → ".intercalate ((o.args ++ [o.res]).map T.render)}"

def T.has (p : T → Bool) : T → Bool
  | .arr a => p (.arr a) || a.has p
  | .list a => p (.list a) || a.has p
  | .opt a => p (.opt a) || a.has p
  | .prod a b => p (.prod a b) || a.has p || b.has p
  | .fn a b => p (.fn a b) || a.has p || b.has p
  | t => p t

def refusedAnywhere : List String :=
  ["(~~~ $0)", "(Nat.powMod $0 ($1 % 50) $2)", "(Nat.pred $0)", "(Int.tdiv $0 $1)", "(Int.tmod $0 $1)",
   "(String.Pos.Raw.prev $0 ⟨$1⟩).byteIdx", "(ByteArray.set! $0 $1 $2)", "(ByteArray.data $0)"]

def refusedWord16 : List String :=
  ["($0 + $1)", "($0 - $1)", "($0 * $1)", "($0 / $1)", "($0 % $1)", "($0 &&& $1)", "($0 ||| $1)", "($0 ^^^ $1)",
   "($0 <<< $1)", "(UInt16.toUInt32 $0)", "(UInt16.toUInt64 $0)", "(UInt16.toUSize $0)"]

def refused (o : Op) : Bool :=
  let word := o.args.any (· matches .word _)
  (o.res :: o.args).any (·.has fun | .word k => k ≥ 5 | _ => false) ||
  refusedAnywhere.contains o.tmpl ||
  (o.args.contains (.word 1) && refusedWord16.contains o.tmpl) ||
  (word && (o.tmpl.contains ".toUInt16 " || o.tmpl.contains ".log2 " || o.tmpl == "(- $0)")) ||
  (o.args.contains .ba && (o.tmpl == "($0 == $1)" || o.tmpl == "(hash $0)"))

structure Fn where
  name : String
  args : List T
  res : T
  cost : Nat
  deriving Inhabited

structure Ctor where
  name : String
  args : List T

structure G where
  rng : UInt64
  next : Nat := 0
  vars : List (String × T) := []
  muts : List (String × T) := []
  fns : List Fn := []
  users : Array (List Ctor) := #[]
  mult : Nat := 1
  cost : Nat := 1
  ops : Array Op := #[]
  dense : Bool := false
  deriving Inhabited

abbrev M := StateM G

def rand (n : Nat) : M Nat := modifyGet fun g =>
  let s : UInt64 := g.rng + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  let z := z ^^^ (z >>> 31)
  (if n == 0 then 0 else z.toNat % n, { g with rng := s })

def pick [Inhabited α] (l : List α) : M α := do
  return l.getD (← rand l.length) default

def chance (p : Nat) : M Bool := return (← rand 100) < p

def fresh (p : String) : M String := modifyGet fun g => (s!"{p}{g.next}", { g with next := g.next + 1 })

def inScope (x : M α) : M α := do
  let g ← get
  let r ← x
  modify fun h => { h with vars := g.vars, muts := g.muts }
  return r

def withMult (k : Nat) (x : M α) : M α := do
  let m := (← get).mult
  modify fun h => { h with mult := m * k }
  let r ← x
  modify fun h => { h with mult := m }
  return r

def bind1 (v : String) (t : T) : M Unit := modify fun g => { g with vars := (v, t) :: g.vars }

def baseTypes : List T :=
  [.nat, .nat, .nat, .int, .int, .bool, .char, .str, .str, .ba,
   .word 0, .word 1, .word 2, .word 3, .word 4]

def genTy : Nat → M T
  | 0 => pick baseTypes
  | d + 1 => do
    match ← rand 14 with
    | 0 | 1 => return .arr (← genTy d)
    | 2 => return .list (← genTy d)
    | 3 => return .opt (← genTy d)
    | 4 | 5 => return .prod (← genTy d) (← genTy d)
    | 6 => return .fn (← genTy 0) (← genTy d)
    | 7 | 8 =>
      let n := (← get).users.size
      if n == 0 then pick baseTypes else return .user (← rand n)
    | _ => pick baseTypes

def natLit : M String := do
  match ← rand 6 with
  | 0 | 1 => return toString (← rand 20)
  | 2 => return toString (← rand 300)
  | 3 =>
    let k ← pick [8, 16, 31, 32, 61, 62, 63, 64, 65, 96, 126, 127]
    let d ← rand 5
    return toString (2 ^ k + d - 2)
  | 4 =>
    let k ← pick [31, 32, 62, 63, 64, 65, 127, 128, 192]
    let d ← rand 3
    return s!"((oq 1 <<< {k}) + {d} - 1)"
  | _ => return toString ((← rand (2 ^ 62)) >>> (← rand 62))

def strLits : List String :=
  ["\"\"", "\"a\"", "\"abc\"", "\"hello world\"", "\"é\"", "\"日本語\"", "\"a😀b\"", "\"x,y,,z\"", "\"12345\"",
   "\"-17\"", "\"  pad \"", "\"\\n\\t\\\"\\\\\"", "\"\\x00z\"", "\"abcabcabc\"", "\"ÀÉß\"", "\"0123456789abcdef\"",
   "\"exactly seven\"", "\"1_000\"", "\"ab\"", "\"b\"", "\",\"", "\" \""]

def charLits : List String :=
  ["'a'", "'b'", "'z'", "'A'", "'0'", "' '", "','", "'\\n'", "'é'", "'語'", "'😀'", "'\\x00'", "'\\x7f'", "'ß'", "'\\u07ff'", "'\\u0800'"]

def lit : T → M String
  | .nat => do
    let l ← natLit
    if ← chance 40 then return s!"(oq {l})" else return l
  | .int => do
    let l ← natLit
    if ← chance 50 then return s!"(-({l} : Int))" else return s!"({l} : Int)"
  | .bool => pick ["true", "false"]
  | .char => pick charLits
  | .str => pick strLits
  | .ba => do
    let n ← rand 5
    let mut xs := []
    for _ in [0:n] do xs := toString (← rand 256) :: xs
    if ← chance 25 then return s!"(baRep {← rand 300} {← rand 256})"
    return s!"(ByteArray.mk #[{", ".intercalate xs}])"
  | .unit => return "()"
  | .word k => do
    let b := wordBits k
    if k ≥ 5 then
      let v ← pick [0, 1, 2 ^ (b - 1) - 1, 3, 100]
      if ← chance 40 then return s!"(-{v})" else return s!"{v}"
    else pick [toString (← rand 10), toString (2 ^ b - 1), toString (2 ^ (b - 1)), toString (2 ^ (b - 1) - 1), toString (← rand 256)]
  | .arr a => do
    let n ← rand 4
    let mut xs := []
    for _ in [0:n] do xs := (← lit a) :: xs
    return s!"#[{", ".intercalate xs}]"
  | .list a => do
    let n ← rand 4
    let mut xs := []
    for _ in [0:n] do xs := (← lit a) :: xs
    return s!"[{", ".intercalate xs}]"
  | .opt a => do if ← chance 25 then return "none" else return s!"(some {← lit a})"
  | .prod a b => return s!"({← lit a}, {← lit b})"
  | .fn _ b => return s!"(fun _ => {← lit b})"
  | t => return t.dflt

def fillGo (args : Array Tm) : List Char → String → Tm → Tm
  | '$' :: c :: rest, cur, acc =>
    if c.isDigit then fillGo args rest "" (acc ++ (.s cur : Tm) ++ args.getD (c.toNat - 48) .nil)
    else fillGo args rest ((cur.push '$').push c) acc
  | c :: rest, cur, acc => fillGo args rest (cur.push c) acc
  | [], cur, acc => acc ++ (.s cur : Tm)

def fill (t : String) (args : List Tm) : Tm := fillGo args.toArray t.toList "" .nil

def finalOf (want : T) : T → Option (List T)
  | .fn a b =>
    if b == want then some [a] else (finalOf want b).map (a :: ·)
  | _ => none

def curry (args : List T) (r : T) : T := args.foldr .fn r

def partials (f : Fn) (want : T) : Option (List T) :=
  (List.range (f.args.length + 1)).findSome? fun k =>
    if curry (f.args.drop k) f.res == want && (k > 0 || !f.args.isEmpty) then some (f.args.take k) else none

def spend (k : Nat) : M Unit := modify fun g => { g with cost := g.cost + g.mult * k }

def patFor : Nat → T → M (String × List (String × T))
  | 0, t => do
    let v ← fresh "p"
    return (v, [(v, t)])
  | d + 1, t => do
    let var : M (String × List (String × T)) := do
      let v ← fresh "p"
      return (v, [(v, t)])
    match t with
    | .nat => do
      match ← rand 4 with
      | 0 => return (toString (← rand 4), [])
      | 1 =>
        let v ← fresh "p"
        return (s!"({v} + {(← rand 3) + 1})", [(v, .nat)])
      | _ => var
    | .bool => do if ← chance 60 then return (← pick ["true", "false"], []) else var
    | .char => do if d == 2 && (← chance 40) then return (← pick charLits, []) else var
    | .str => do if d == 2 && (← chance 40) then return (← pick strLits, []) else var
    | .word _ => do if d == 2 && (← chance 40) then return (toString (← rand 4), []) else var
    | .opt a => do
      if ← chance 30 then return ("none", [])
      let (p, vs) ← patFor d a
      return (s!"(some {p})", vs)
    | .prod a b => do
      let (p, vs) ← patFor d a
      let (q, ws) ← patFor d b
      return (s!"({p}, {q})", vs ++ ws)
    | .list a => do
      match ← rand 4 with
      | 0 => return ("[]", [])
      | 1 =>
        let (p, vs) ← patFor d a
        return (s!"[{p}]", vs)
      | _ =>
        let (p, vs) ← patFor d a
        let (q, ws) ← patFor d (.list a)
        return (s!"({p} :: {q})", vs ++ ws)
    | .arr a => do
      let n ← rand 3
      let mut ps := []
      let mut vs := []
      for _ in [0:n] do
        let (p, ws) ← patFor d a
        ps := p :: ps
        vs := vs ++ ws
      return (s!"#[{", ".intercalate ps}]", vs)
    | .user k => do
      let c ← pick' ((← get).users.getD k [])
      let mut ps := ""
      let mut vs := []
      for a in c.args do
        let (p, ws) ← patFor d a
        ps := ps ++ " " ++ p
        vs := vs ++ ws
      return (s!"(U{k}.{c.name}{ps})", vs)
    | _ => var
where
  pick' (l : List Ctor) : M Ctor := do return l.getD (← rand l.length) ⟨"c0", []⟩

def typed (t : T) (x : Tm) : Tm := .ty t (.s "(" ++ x ++ .s s!" : {t.render})")

def leaf (a : T) : M String := do
  match a with
  | .user _ => return a.dflt
  | _ => lit a

def genMatch (u t : T) (e : Tm) (body : M Tm) : M Tm := do
  let n ← rand 4
  let mut alts : Tm := .nil
  for _ in [0:n + 1] do
    let (p, vs) ← patFor 3 u
    let b ← inScope do
      for (v, w) in vs do bind1 v w
      body
    alts := alts ++ .s s!" | {p} => " ++ b
  let b ← body
  return .s "match " ++ e ++ .s " with" ++ alts ++ .s " | _ => " ++ .ty t b

mutual
def gen : Nat → T → M Tm
  | 0, t => do
    let vs := (← get).vars.filter (·.2 == t)
    if !vs.isEmpty && (← chance 75) then
      return .ty t (.s (← pick vs).1)
    match t with
    | .bool =>
      let ns := (← get).vars.filter fun v => (v.2 matches .nat | .int | .word _) && v.2 != .word 1
      if ns.isEmpty then return typed t (.s (← lit t))
      let (v, u) ← pick ns
      let l ← pick ["0", "1", "3"]
      return typed t (.s s!"decide (({v} : {u.render}) % 4 {← pick ["=", "≠", "<", "≤"]} {l})")
    | .user k =>
      let cs := (← get).users.getD k []
      let ok := cs.filter fun c => c.args.all fun a => a != .user k && !a.hasFn
      if ok.isEmpty then return typed t (.s t.dflt)
      let c := ok.getD (← rand ok.length) ⟨"c0", []⟩
      let mut e : Tm := .s s!"(U{k}.{c.name}"
      for a in c.args do e := e ++ (.s " " : Tm) ++ typed a (← leaf a)
      return typed t (e ++ .s ")")
    | _ => return typed t (.s (← lit t))
  | d + 1, t => do
    spend 1
    let g ← get
    let vs := g.vars.filter (·.2 == t)
    if !vs.isEmpty && (← chance 22) then return .ty t (.s (← pick vs).1)
    let r ← rand 100
    if r < 38 then
      let ops := g.ops.filter (·.res == t)
      if ops.size > 0 then
        let o := ops[← rand ops.size]!
        let mut as := []
        for a in o.args do as := (← gen d a) :: as
        return typed t (fill o.tmpl as.reverse)
    if r < 50 then
      let c := g.fns.filterMap fun f =>
        if g.mult * f.cost ≤ 4000 then (partials f t).map (f, ·) else none
      if !c.isEmpty then
        let (f, as) := c.getD (← rand c.length) default
        spend f.cost
        let mut e : Tm := .s s!"({f.name}"
        for a in as do e := e ++ .s " " ++ (← gen d a)
        return typed t (e ++ .s ")")
    if r < 56 then
      let c := g.vars.filterMap fun (n, u) => (finalOf t u).map (n, ·)
      if !c.isEmpty then
        let (f, as) := c.getD (← rand c.length) default
        let mut e : Tm := .s s!"({f}"
        for a in as do e := e ++ .s " " ++ (← gen d a)
        return typed t (e ++ .s ")")
    if r < 62 then
      return typed t (.s "if " ++ (← gen d .bool) ++ .s " then " ++ (← gen d t) ++ .s " else " ++ (← gen d t))
    if r < 70 then
      let u ← genTy 2
      let e ← gen d u
      let v ← fresh "x"
      let b ← inScope do
        bind1 v u
        gen d t
      return typed t (.s s!"let {v} : {u.render} := " ++ e ++ .s "; " ++ b)
    if r < 78 then
      let mvars := g.vars.filter fun (_, u) => match u with
        | .user _ | .list _ | .opt _ | .prod .. | .arr _ => true
        | _ => false
      let u ← if !mvars.isEmpty && (← chance 60) then pure (← pick mvars).2 else genTy 2
      return typed t (← genMatch u t (← gen d u) (gen d t))
    if r < 82 then
      let a ← genTy 0
      let v ← fresh "y"
      let u : T := .fn a t
      let f ← inScope do
        bind1 v a
        gen d t
      return typed t (.ty u (.s s!"((fun {v} => " ++ f ++ .s s!") : {u.render})") ++ .s " " ++ (← gen d a))
    if r < 88 then
      let u ← genTy 1
      let c ← pick [T.arr u, T.list u]
      let nm := match c with | .arr _ => "Array" | _ => "List"
      let xs ← gen d c
      let i ← gen d t
      let f ← genFn2 d t u t
      return typed t (.s s!"{nm}.{← pick ["foldl", "foldl"]} " ++ f ++ .s " " ++ i ++ .s " " ++ xs)
    if r < 91 then
      let u ← genTy 1
      let e ← gen d (.prod t u)
      return typed t (.s "Prod.fst " ++ e)
    if r < 94 then
      let e ← gen d (.arr t)
      let i ← gen d .nat
      match ← rand 3 with
      | 0 => return typed t (.s "Array.getD " ++ e ++ .s " " ++ i ++ .s " " ++ (← gen d t))
      | 1 => return typed t (e ++ .s "[" ++ i ++ .s " % 4]!")
      | _ => return typed t (.s "Option.getD " ++ e ++ .s "[" ++ i ++ .s "]? " ++ (← gen d t))
    if r < 96 then
      return typed t (.s "Option.getD " ++ (← gen d (.opt t)) ++ .s " " ++ (← gen d t))
    genCtor d t
  termination_by d => (d, 0)

def genFn2 (d : Nat) (a b r : T) : M Tm := do
  let v ← fresh "y"
  let w ← fresh "y"
  let f ← inScope do
    bind1 v a
    bind1 w b
    withMult 5 (gen d r)
  return .s s!"(fun ({v} : {a.render}) ({w} : {b.render}) => " ++ f ++ .s ")"
  termination_by (d, 1)

def gen1 (d : Nat) (a b : T) : M Tm := do
  let v ← fresh "y"
  let f ← inScope do
    bind1 v a
    withMult 5 (gen d b)
  return .s s!"(fun ({v} : {a.render}) => " ++ f ++ .s ")"
  termination_by (d, 1)

def genArr (d : Nat) (a : T) : M Tm := do
  let t := T.arr a
  match ← rand 18 with
  | 0 | 1 => return typed t (.s "Array.push " ++ (← gen d t) ++ .s " " ++ (← gen d a))
  | 2 => return typed t (.s "Array.set! " ++ (← gen d t) ++ .s " (" ++ (← gen d .nat) ++ .s " % 4) " ++ (← gen d a))
  | 3 => return typed t (.s "Array.modify " ++ (← gen d t) ++ .s " (" ++ (← gen d .nat) ++ .s " % 4) " ++ (← gen1 d a a))
  | 4 => return typed t (.s "Array.pop " ++ (← gen d t))
  | 5 => return typed t (.s "Array.reverse " ++ (← gen d t))
  | 6 =>
    let u ← genTy 1
    return typed t (.s "Array.map " ++ (← gen1 d u a) ++ .s " " ++ (← gen d (.arr u)))
  | 7 => return typed t (.s "Array.filter " ++ (← gen1 d a .bool) ++ .s " " ++ (← gen d t))
  | 8 => return typed t ((← gen d t) ++ .s " ++ " ++ (← gen d t))
  | 9 => return typed t (.s "Array.extract " ++ (← gen d t) ++ .s " (" ++ (← gen d .nat) ++ .s " % 4) (" ++ (← gen d .nat) ++ .s " % 7)")
  | 10 => return typed t (.s "Array.replicate (" ++ (← gen d .nat) ++ .s " % 9) " ++ (← gen d a))
  | 11 => return typed t (.s "Array.insertIdx! " ++ (← gen d t) ++ .s " 0 " ++ (← gen d a))
  | 12 => return typed t (.s "swapAny " ++ (← gen d t) ++ .s " " ++ (← gen d .nat) ++ .s " " ++ (← gen d .nat))
  | 13 => return typed t (.s "Array.ofFn (n := " ++ .s (toString (← rand 7)) ++ .s ") (fun i => " ++ (← gen1 d .nat a) ++ .s " i.val)")
  | 14 => return typed t (.s "List.toArray " ++ (← gen d (.list a)))
  | _ =>
    let n ← rand 6
    let mut es := []
    for _ in [0:n] do es := (← gen d a) :: es
    return typed t (.s "#[" ++ joinTm ", " es ++ .s "]")
  termination_by (d, 2)

def genCtor (d : Nat) (t : T) : M Tm := do
  match t with
  | .prod a b => return typed t (.s "(" ++ (← gen d a) ++ .s ", " ++ (← gen d b) ++ .s ")")
  | .opt a =>
    if ← chance 20 then return typed t (.s "none")
    if ← chance 20 then
      let f ← gen1 d a a
      return typed t (.s "Option.map " ++ f ++ .s " " ++ (← gen d (.opt a)))
    return typed t (.s "some " ++ (← gen d a))
  | .fn a b =>
    let v ← fresh "y"
    let f ← inScope do
      bind1 v a
      gen d b
    return typed t (.s s!"fun {v} => " ++ f)
  | .arr a => genArr d a
  | .list a =>
    match ← rand 9 with
    | 0 => return typed t ((← gen d a) ++ .s " :: " ++ (← gen d t))
    | 1 => return typed t ((← gen d t) ++ .s " ++ " ++ (← gen d t))
    | 2 => return typed t (.s "List.reverse " ++ (← gen d t))
    | 3 =>
      let u ← genTy 1
      return typed t (.s "List.map " ++ (← gen1 d u a) ++ .s " " ++ (← gen d (.list u)))
    | 4 => return typed t (.s "List.filter " ++ (← gen1 d a .bool) ++ .s " " ++ (← gen d t))
    | 5 => return typed t (.s "Array.toList " ++ (← gen d (.arr a)))
    | 6 => return typed t (.s "List.take (" ++ (← gen d .nat) ++ .s " % 5) " ++ (← gen d t))
    | _ =>
      let n ← rand 4
      let mut es := []
      for _ in [0:n] do es := (← gen d a) :: es
      return typed t (.s "[" ++ joinTm ", " es ++ .s "]")
  | .user k =>
    let cs := (← get).users.getD k []
    let c := cs.getD (← rand cs.length) ⟨"c0", []⟩
    let mut e : Tm := .s s!"U{k}.{c.name}"
    for a in c.args do e := e ++ .s " " ++ (← gen d a)
    return typed t e
  | _ =>
    let ops := (← get).ops.filter (·.res == t)
    if ops.size == 0 then return typed t (.s (← lit t))
    let o := ops[← rand ops.size]!
    let mut as := []
    for a in o.args do as := (← gen d a) :: as
    return typed t (fill o.tmpl as.reverse)
  termination_by (d, 3)

end

structure Ctx where
  loop : Bool := false
  io : Bool := false
  ret : Option T := none

def block (x : Tm) : Tm := .s "{ " ++ x ++ .s "pure () }"

def genStmts : Nat → Nat → Ctx → M Tm
  | 0, _, _ => return .nil
  | f + 1, d, c => do
    let mut out : Tm := .nil
    for _ in [0:(← rand 4) + 1] do
      out := out ++ .stmt (← one f d c)
    return out
where
  one (f d : Nat) (c : Ctx) : M Tm := do
    let g ← get
    let r ← rand 100
    let subs (c : Ctx) : M Tm := inScope (genStmts f (d - 1) c)
    if r < 34 && !g.muts.isEmpty then
      let (v, t) ← pick g.muts
      match t with
      | .arr a =>
        match ← rand 5 with
        | 0 => return .s s!"{v} := {v}.push " ++ (← gen d a) ++ .s "; "
        | 1 => return .s s!"{v} := {v}.set! (" ++ (← gen d .nat) ++ .s " % 5) " ++ (← gen d a) ++ .s "; "
        | 2 => return .s s!"{v} := swapAny {v} " ++ (← gen d .nat) ++ .s " " ++ (← gen d .nat) ++ .s "; "
        | 3 => return .s s!"{v} := {v}.pop; "
        | _ => return .s s!"{v} := " ++ (← gen d t) ++ .s "; "
      | .str => return .s s!"{v} := {v} ++ " ++ (← gen d t) ++ .s "; "
      | .ba =>
        if ← chance 60 then return .s s!"{v} := {v}.push " ++ (← gen d (.word 0)) ++ .s "; "
        return .s s!"{v} := " ++ (← gen d t) ++ .s "; "
      | _ => return .s s!"{v} := " ++ (← gen d t) ++ .s "; "
    if r < 50 then
      let t ← genTy 2
      let e ← gen d t
      let v ← fresh "m"
      bind1 v t
      if ← chance 70 then
        modify fun g => { g with muts := (v, t) :: g.muts }
        return .s s!"let mut {v} : {t.render} := " ++ e ++ .s "; "
      return .s s!"let {v} : {t.render} := " ++ e ++ .s "; "
    if r < 62 then
      let e ← gen d .bool
      let a ← subs c
      if ← chance 50 then
        return .s "if " ++ e ++ .s " then " ++ block a ++ .s "; "
      return .s "if " ++ e ++ .s " then " ++ block a ++ .s " else " ++ block (← subs c) ++ .s "; "
    if r < 72 then
      let v ← fresh "i"
      let k ← pick [3, 5, 8]
      let e ← gen d .nat
      let b ← inScope do
        bind1 v .nat
        withMult k (genStmts f (d - 1) { c with loop := true })
      let step ← pick ["", "", ":2"]
      return .s s!"for {v} in [0:(" ++ e ++ .s s!") % {k + 1}{step}] do " ++ block b ++ .s "; "
    if r < 80 then
      let t ← genTy 1
      let v ← fresh "e"
      let e ← gen d (← pick [T.arr t, T.list t])
      let b ← inScope do
        bind1 v t
        withMult 6 (genStmts f (d - 1) { c with loop := true })
      return .s s!"for {v} in " ++ e ++ .s " do " ++ block b ++ .s "; "
    if r < 86 then
      let u ← match g.vars with
        | [] => genTy 2
        | l => do pure (← pick l).2
      let e ← gen d u
      let mut alts : Tm := .nil
      for _ in [0:(← rand 3) + 1] do
        let (p, vs) ← patFor 3 u
        let b ← inScope do
          for (v, w) in vs do bind1 v w
          genStmts f (d - 1) c
        alts := alts ++ .s s!" | {p} => " ++ block b
      return .s "match " ++ e ++ .s " with" ++ alts ++ .s " | _ => " ++ block (← subs c) ++ .s "; "
    if r < 90 && c.loop then
      return .s "if " ++ (← gen d .bool) ++ .s (if ← chance 50 then " then { break }; " else " then { continue }; ")
    if r < 95 then
      if let some t := c.ret then
        return .s "if " ++ (← gen d .bool) ++ .s " then { return " ++ (← gen d t) ++ .s " }; "
    let v ← fresh "w"
    let b ← inScope do
      bind1 v .nat
      withMult 4 (genStmts f (d - 1) { c with loop := true })
    return .s s!"let mut {v} := 4; while {v} > 0 do " ++ block (.s s!"{v} := {v} - 1; " ++ b) ++ .s "; "

def genDo (t : T) (ps : List (String × T)) : M Tm := do
  let mut pre := ""
  for (p, u) in ps do
    if ← chance 60 then
      let v ← fresh "m"
      pre := pre ++ s!"let mut {v} : {u.render} := {p}; "
      bind1 v u
      modify fun g => { g with muts := (v, u) :: g.muts }
  let a ← genStmts 3 2 { ret := some t }
  let b ← genStmts 2 2 { ret := some t }
  return .s s!"(Id.run (do \{ {pre}" ++ a ++ b ++ .s "return " ++ (← gen 2 t) ++ .s s!" }) : {t.render})"

def genParams : M (List (String × T)) := do
  let n ← if ← chance 18 then pure (9 + (← rand 9)) else pure (1 + (← rand 4))
  let mut ps := []
  for _ in [0:n] do
    let t ← genTy 2
    ps := (← fresh "a", t) :: ps
  return ps

def sig (ps : List (String × T)) : String :=
  "".intercalate (ps.map fun (p, t) => s!" ({p} : {t.render})")

def names (ps : List (String × T)) : String := "".intercalate (ps.map fun (p, _) => " " ++ p)

def attr : M String := do
  pick ["@[noinline] ", "@[noinline] ", "@[noinline] ", "@[inline] ", "", "", "", "@[specialize] ", "@[always_inline, inline] "]

def callSelf (f : String) (d : Nat) (ps : List (String × T)) : M Tm := do
  let mut e : Tm := .s f
  for (p, t) in ps do
    e := e ++ .s " " ++ (← if ← chance 40 then pure (Tm.ty t (.s p))
      else do
        let same := ps.filter (·.2 == t)
        if ← chance 50 then pure (Tm.ty t (.s (← pick same).1)) else gen d t)
  return e

def genPressure (t : T) : M Tm := do
  let n := 10 + (← rand 30)
  let w ← pick [T.word 3, T.word 3, T.word 2, T.word 0, T.nat, T.nat, T.int, T.word 1]
  let mut out : Tm := .s "("
  let mut vs := []
  for _ in [0:n] do
    let e ← gen (← rand 3) w
    let v ← fresh "q"
    bind1 v w
    vs := v :: vs
    out := out ++ .s s!"let {v} : {w.render} := " ++ e ++ .s "; "
  let v ← fresh "q"
  let v2 ← fresh "q"
  let mix := vs.foldl (fun (a, i) v => (s!"({a} {#["+", "*", "+", "-"][i % 4]!} {v})", i + 1)) ("1", 0)
  let mix2 := vs.reverse.foldl (fun (a, i) v => (s!"({a} {#["*", "+", "-"][i % 3]!} {v})", i + 1)) ("3", 0)
  bind1 v w
  bind1 v2 w
  return out ++ .s s!"let {v} : {w.render} := {mix.1}; let {v2} : {w.render} := {mix2.1}; " ++ (← gen 3 t) ++ .s s!" : {t.render})"

def genFn : M Tm := do
  modify fun g => { g with mult := 1, cost := 1, vars := [], muts := [] }
  let f ← fresh "f"
  let ps ← genParams
  let t ← genTy 2
  let at_ ← attr
  let bindAll : M Unit := for (p, u) in ps do bind1 p u
  bindAll
  let kind ← rand 100
  let head := s!"def {f}{sig ps} : {t.render} := "
  let mut args := ps.map (·.2)
  let mut out : Tm := .nil
  let mut scale := 1
  if kind < 26 then
    out := .s (at_ ++ head) ++ (← gen 4 t)
  else if kind < 46 then
    out := .s (at_ ++ head) ++ (← genDo t ps)
  else if kind < 60 then
    out := .s (at_ ++ head) ++ (← genPressure t)
  else if kind < 84 then
    let tree := kind ≥ 78
    let tail := kind < 68
    let k := if tree then 5 else 9
    scale := if tree then 30 else 9
    let base ← gen 2 t
    let n ← fresh "n"
    let step ← inScope do
      bind1 n .nat
      if tail then
        let c ← gen 2 .bool
        let e ← gen 2 t
        pure (.s "if " ++ c ++ .s " then " ++ e ++ .s " else " ++ (← callSelf s!"{f}G {n}" 2 ps))
      else
        let r ← fresh "r"
        let s1 ← callSelf s!"{f}G {n}" 1 ps
        let mut pre : Tm := .s s!"let {r} : {t.render} := " ++ s1 ++ .s "; "
        if tree then
          let r2 ← fresh "r"
          pre := pre ++ .s s!"let {r2} : {t.render} := " ++ (← callSelf s!"{f}G {n}" 1 ps) ++ .s "; "
          bind1 r2 t
        bind1 r t
        pure (pre ++ (← gen 3 t))
    let tag ← attr
    let tag := if tag == "@[inline] " || tag.startsWith "@[always" then "" else tag
    out := .s s!"{tag}def {f}G (n : Nat){sig ps} : {t.render} := match n with | 0 => " ++ base ++ .s s!" | {n} + 1 => " ++ step ++
      .s s!"\n{at_}def {f} (n : Nat){sig ps} : {t.render} := {f}G (n % {k}){names ps}"
    args := .nat :: args
  else
    let g ← get
    let k ← rand (g.users.size + 1)
    scale := 10
    if h : k < g.users.size then
      let mut alts : Tm := .nil
      for c in g.users[k] do
        let vs ← c.args.mapM fun a => return (← fresh "p", a)
        let b ← inScope do
          let mut pre : Tm := .nil
          for (v, a) in vs do
            if a == .user k then
              let r ← fresh "r"
              pre := pre ++ .s s!"let {r} : {t.render} := " ++ (← callSelf s!"{f}G {v}" 1 ps) ++ .s "; "
              bind1 r t
          for (v, a) in vs do bind1 v a
          pure (pre ++ (← gen 3 t))
        alts := alts ++ .s s!" | .{c.name}{names vs} => " ++ b
      out := .s s!"def {f}G (u : U{k}){sig ps} : {t.render} := match u with" ++ alts ++
        .s s!"\n{at_}def {f} (u : U{k}){sig ps} : {t.render} := {f}G u{names ps}"
      args := .user k :: args
    else
      let a ← genTy 1
      let base ← gen 2 t
      let x ← fresh "x"
      let xs ← fresh "x"
      let r ← fresh "r"
      let s1 ← inScope do
        bind1 x a
        callSelf s!"{f}G {xs}" 1 ps
      let b ← inScope do
        bind1 x a
        bind1 r t
        gen 3 t
      out := .s s!"def {f}G (l : List {a.render}){sig ps} : {t.render} := match l with | [] => " ++ base ++
        .s s!" | {x} :: {xs} => let {r} : {t.render} := " ++ s1 ++ .s "; " ++ b ++
        .s s!"\n{at_}def {f} (l : List {a.render}){sig ps} : {t.render} := {f}G l{names ps}"
      args := .list a :: args
  modify fun g => { g with fns := ⟨f, args, t, g.cost * scale + 1⟩ :: g.fns }
  return out

def genUser : M Tm := do
  let k := (← get).users.size
  let dense := (← get).dense
  let n := 1 + (← rand 5)
  let mut cs : List Ctor := []
  for i in [0:n] do
    let m ← if ← chance 10 then pure (6 + (← rand 6)) else rand 5
    let m := if i == 0 && dense then m + 3 else m
    let mut as := []
    for _ in [0:m] do
      let a ← if i > 0 && (← chance 30) then pure (T.user k)
        else if i == 0 && dense then pick [.word 0, .word 0, .bool, .word 1, .word 2, .word 3, .word 4, .char]
        else genTy 1
      as := a :: as
    cs := cs ++ [⟨s!"c{i}", as⟩]
  modify fun g => { g with users := g.users.push cs }
  let decl := cs.map fun c => s!" | {c.name}{"".intercalate (c.args.mapIdx fun i a => s!" (x{i} : {a.render})")}"
  let fnFree := !cs.any fun c => c.args.any fun a => a.hasFn || match a with
    | .user j => j != k
    | .arr _ | .list _ | .opt _ | .prod .. => true
    | _ => false
  let der := if fnFree then " deriving BEq, Hashable" else ""
  if fnFree then
    modify fun g => { g with ops := g.ops.push ⟨.bool, [.user k, .user k], "($0 == $1)"⟩ |>.push ⟨.word 3, [.user k], "(hash $0)"⟩ }
  let sh := cs.map fun c =>
    let vs := c.args.mapIdx fun i a => (s!"x{i}", a)
    let body := vs.map fun (v, a) => if a == .user k then s!" ++ U{k}.sh {v}" else s!" ++ Sh.sh {v}"
    s!" | .{c.name}{names vs} => \"({c.name}\"{"".intercalate body} ++ \")\""
  let c0 := cs.headD ⟨"c0", []⟩
  let dv := "".intercalate (c0.args.map fun a => " " ++ a.dflt)
  return .s <| s!"inductive U{k} where{"".intercalate decl}{der}\n" ++
    s!"def U{k}.dv : U{k} := U{k}.c0{dv}\n" ++
    s!"instance : Inhabited U{k} := ⟨U{k}.dv⟩\n" ++
    s!"def U{k}.sh (u : U{k}) : String := match u with{"".intercalate sh}\n" ++
    s!"instance : Sh U{k} := ⟨U{k}.sh⟩"

def paths : List String := ["f0", "f1", "d0/f2", "d0/d1/f3", "d0", "d0/d1", "nope/x", "f4"]

def procs : List String :=
  [ "{ cmd := \"cat\", args := #[\"f0\"] }",
    "{ cmd := \"printf\", args := #[\"a b\\\\nc\"] }",
    "{ cmd := \"false\" }",
    "{ cmd := \"no-such-command-here\" }",
    "{ cmd := \"env\", args := #[\"printenv\", \"DT_X\"], env := #[(\"DT_X\", some \"v 1\")] }",
    "{ cmd := \"printenv\", args := #[\"DT_KEEP\"], env := #[(\"DT_KEEP\", none)] }",
    "{ cmd := \"bash\", args := #[\"-c\", \"echo out; echo err >&2; exit 3\"] }",
    "{ cmd := \"bash\", args := #[\"-c\", \"kill -9 $$\"] }",
    "{ cmd := \"bash\", args := #[\"-c\", \"head -c 200000 /dev/zero | tr '\\\\\\\\0' x\"] }",
    "{ cmd := \"ls\", cwd := some \"d0\" }" ]

def ioOne : M Tm := do
  let p ← pick paths
  let str ← gen 1 .str
  let ba ← gen 1 .ba
  let nat ← gen 1 .nat
  let g ← get
  let say (e : Tm) : Tm := .s "say (Sh.sh (" ++ e ++ .s ")); "
  match ← pick ((List.range 46).filter fun i => ![10, 14, 15, 25, 26, 27].contains i) with
  | 0 | 1 | 2 => return .s s!"IO.FS.writeFile \"{p}\" " ++ str ++ .s "; "
  | 3 | 4 => return .s s!"IO.FS.writeBinFile \"{p}\" " ++ ba ++ .s "; "
  | 5 | 6 => return say (.s s!"← IO.FS.readFile \"{p}\"")
  | 7 | 8 => return say (.s s!"← IO.FS.readBinFile \"{p}\"")
  | 9 => return .s s!"IO.FS.removeFile \"{p}\"; "
  | 11 => return .s s!"IO.FS.createDir \"{p}\"; "
  | 12 | 13 => return .s s!"IO.FS.createDirAll \"{p}\"; "
  | 16 => return say (.s s!"← System.FilePath.pathExists \"{p}\"")
  | 17 => return say (.s s!"← System.FilePath.isDir \"{p}\"")
  | 18 | 19 => return say (.s s!"((← System.FilePath.readDir \"{p}\").map (·.fileName)).qsort (· < ·)")
  | 20 => return say (.s s!"(← System.FilePath.metadata \"{p}\").byteSize.toNat")
  | 21 | 22 =>
    let m ← pick ["write", "append", "readWrite", "writeNew"]
    return .s s!"(do let h ← IO.FS.Handle.mk \"{p}\" .{m}; h.write " ++ ba ++ .s "; h.putStr " ++ str ++ .s "; h.flush); "
  | 23 | 24 =>
    let m ← pick ["read", "readWrite"]
    return .s s!"(do let h ← IO.FS.Handle.mk \"{p}\" .{m}; say (Sh.sh (← h.read (USize.ofNat (" ++ nat ++ .s " % 9 + 1)))); say (Sh.sh (← h.read 100000))); "
  | 28 | 29 | 30 | 31 =>
    let a ← pick procs
    return .s s!"(do (← IO.getStdout).flush; let o ← IO.Process.output {a}; say (Sh.sh (o.exitCode, o.stdout, o.stderr.length))); "
  | 32 =>
    return .s "(do let c ← IO.Process.spawn { cmd := \"cat\", stdin := .piped, stdout := .piped }; let (i, c) ← c.takeStdin; i.putStr " ++ str ++
      .s "; i.flush; let o ← IO.asTask (c.stdout.readToEnd); let _ := i; say (Sh.sh (← IO.ofExcept o.get)); say (Sh.sh (← c.wait))); "
  | 33 => return .s "(do let c ← IO.Process.spawn { cmd := \"sleep\", args := #[\"30\"], stdin := .null, stdout := .null, setsid := true }; IO.sleep 100; c.kill; say (Sh.sh (← c.wait))); "
  | 34 => return say (.s s!"← IO.getEnv \"{← pick ["DT_KEEP", "DT_NONE", "DT_EMPTY"]}\"")
  | 35 => return .s "(do let a ← IO.monoMsNow; IO.sleep 1; let b ← IO.monoMsNow; say (Sh.sh (decide (a < b)))); "
  | 36 => return say (.s s!"(← IO.getRandomBytes (USize.ofNat (" ++ nat ++ .s " % 40))).size")
  | 37 => return .s "throw (IO.userError " ++ str ++ .s "); "
  | 38 => return .s "IO.print " ++ str ++ .s "; "
  | 39 => return .s "IO.eprintln " ++ str ++ .s "; "
  | 40 => return .s "say (Sh.sh (← (← IO.getStdin).getLine)); "
  | 41 | 42 =>
    let t ← genTy 1
    let u ← genTy 1
    let e ← gen 2 t
    let v ← fresh "y"
    let b ← inScope do
      bind1 v t
      gen 2 u
    let how ← pick ["Task.pure <|"]
    return .s s!"(do let k : Task {t.render} := {how} " ++ (if how.endsWith "|" then e else .s "(fun _ => " ++ e ++ .s ")") ++
      .s s!"; let j : Task {u.render} := k.map (fun {v} => " ++ b ++ .s "); say (Sh.sh j.get); say (Sh.sh k.get)); "
  | 43 =>
    let t ← genTy 1
    return .s s!"(do let k ← IO.Promise.new (α := {t.render}); let j := k.result?; k.resolve " ++ (← gen 2 t) ++ .s "; say (Sh.sh j.get)); "
  | 44 =>
    let t ← genTy 1
    return .s s!"(do let k ← IO.asTask (α := {t.render}) (do if " ++ (← gen 1 .bool) ++ .s " then throw (IO.userError \"task\"); return " ++
      (← gen 2 t) ++ .s "); match k.get with | .ok v => say (Sh.sh v) | .error e => say (toString e)); "
  | _ =>
    if g.vars.isEmpty then return .nil
    let (v, _) ← pick g.vars
    return say (.s v)

def ioStmts : Nat → M Tm
  | 0 => return .nil
  | f + 1 => do
    let mut out : Tm := .nil
    for _ in [0:(← rand 5) + 2] do
      let r ← rand 100
      let s : Tm ←
        if r < 45 then do
          let b ← ioOne
          pure (.s "try { " ++ b ++ .s "pure () } catch e => { say (toString e) }; ")
        else if r < 60 then ioOne
        else if r < 70 then do
          let a ← inScope (ioStmts f)
          let b ← inScope (ioStmts f)
          pure (.s "try " ++ block a ++ .s " catch e => { say (toString e); " ++ b ++ .s "pure () }; ")
        else if r < 78 then do
          let a ← inScope (ioStmts f)
          let b ← inScope (ioStmts f)
          pure (.s "try " ++ block a ++ .s " finally " ++ block b ++ .s "; ")
        else if r < 86 then do
          let t ← genTy 2
          let v ← fresh "r"
          let e ← gen 2 t
          let x ← fresh "x"
          let b ← inScope do
            bind1 x t
            gen 2 t
          let y ← fresh "x"
          bind1 y t
          let how ← rand 3
          let upd : Tm := match how with
            | 0 => .s s!"{v}.modify (fun {x} => " ++ b ++ .s "); "
            | 1 => .s s!"let {x} ← {v}.get; {v}.set " ++ b ++ .s "; "
            | _ => .s s!"let {x} ← {v}.swap " ++ e ++ .s s!"; {v}.set " ++ b ++ .s "; "
          pure (.s s!"let {v} : IO.Ref {t.render} ← IO.mkRef " ++ e ++ .s "; " ++ .stmt upd ++ .s s!"let {y} ← {v}.get; ")
        else do
          let g ← get
          let b ← genStmts 2 1 {}
          modify fun h => { h with next := max h.next g.next }
          pure b
      out := out ++ .stmt s
    return out

structure Prog where
  seed : Nat
  io : Bool
  decls : Array Tm
  deriving Inhabited

def genProg (seed : Nat) (ops : Array Op) : Prog := Id.run do
  let io := seed % 5 == 4
  let act : M (Array Tm) := do
    for _ in [0:3] do let _ ← rand 2
    let mut ds := #[]
    for _ in [0:← rand 4] do ds := ds.push (← genUser)
    let small := seed ≥ 1000000
    let nFns ← rand (if small then 2 else if io then 3 else 6)
    for _ in [0:nFns + (if small then 1 else 2)] do ds := ds.push (← genFn)
    modify fun g => { g with mult := 1, cost := 1, vars := [("z", .nat)], muts := [] }
    if io then
      let b ← ioStmts 2
      return ds.push (.s "def run (z : Nat) : IO String := do {\n  let lg ← IO.mkRef \"\"; let say (s : String) : IO Unit := lg.modify (· ++ s ++ \"\\n\"); " ++ b ++ .s "return (← lg.get) }")
    let mut es := []
    for _ in [0:3 + (← rand 4)] do
      let t ← genTy 2
      let e ← gen 3 t
      let v ← fresh "o"
      bind1 v t
      es := .stmt (.s s!"let {v} : {t.render} := " ++ e ++ .s s!"; r := r ++ Sh.sh {v} ++ \"\\n\"; ") :: es
    for f in ((← get).fns.take 4) do
      let mut e : Tm := .s s!"r := r ++ Sh.sh ({f.name}"
      for a in f.args do e := e ++ .s " " ++ (← gen 1 a)
      es := .stmt (e ++ .s ") ++ \"\\n\"; ") :: es
    return ds.push (.s "def run (z : Nat) : IO String := do {\n  let mut r := \"\"; " ++ es.foldr (fun a b => b ++ a) .nil ++ .s "return r }")
  let (ds, _) := act.run { rng := seed.toUInt64 * 0x2545F4914F6CDD1D + 77, ops, dense := seed ≥ 1000000 }
  return { seed, io, decls := ds }

def Prog.render (p : Prog) : String :=
  s!"namespace P{p.seed}\n" ++ "\n".intercalate (p.decls.toList.map Tm.render) ++ s!"\nend P{p.seed}\n"

def prelude : String := "set_option linter.all false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option compiler.extract_closed true

class Sh (α : Type) where sh : α → String
instance : Sh Nat := ⟨toString⟩
instance : Sh Int := ⟨toString⟩
instance : Sh Bool := ⟨toString⟩
instance : Sh Unit := ⟨fun _ => \"()\"⟩
instance : Sh UInt8 := ⟨toString⟩
instance : Sh UInt16 := ⟨toString⟩
instance : Sh UInt32 := ⟨toString⟩
instance : Sh UInt64 := ⟨toString⟩
instance : Sh USize := ⟨toString⟩
instance : Sh Int8 := ⟨toString⟩
instance : Sh Int16 := ⟨toString⟩
instance : Sh Int32 := ⟨toString⟩
instance : Sh Int64 := ⟨toString⟩
instance : Sh ISize := ⟨toString⟩
instance : Sh Char := ⟨fun c => toString c.toNat⟩
instance : Sh String := ⟨fun s => toString s.length ++ \":\" ++ toString s.utf8ByteSize ++ \":\" ++ s⟩
instance : Sh ByteArray := ⟨fun b => b.foldl (fun s x => s ++ \" \" ++ toString x) \"b\"⟩
instance {α : Type} [Sh α] : Sh (Array α) := ⟨fun a => a.foldl (fun s x => s ++ Sh.sh x ++ \";\") \"#[\" ++ \"]\"⟩
instance {α : Type} [Sh α] : Sh (List α) := ⟨fun a => a.foldl (fun s x => s ++ Sh.sh x ++ \";\") \"[\" ++ \"]\"⟩
instance {α : Type} [Sh α] : Sh (Option α) := ⟨fun | none => \"none\" | some x => \"some \" ++ Sh.sh x⟩
instance {α β : Type} [Sh α] [Sh β] : Sh (α × β) := ⟨fun (a, b) => \"(\" ++ Sh.sh a ++ \",\" ++ Sh.sh b ++ \")\"⟩
instance {α β : Type} [Inhabited α] [Sh β] : Sh (α → β) := ⟨fun f => \"fn \" ++ Sh.sh (f default)⟩

@[noinline] def oq (n : Nat) : Nat := n
@[noinline] def baRep (n : Nat) (m : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do b := b.push (UInt8.ofNat (if i % 7 == 3 then m else i))
  return b
def swapAny {α : Type} (a : Array α) (i j : Nat) : Array α :=
  if h : a.size = 0 then a
  else a.swap (i % a.size) (j % a.size) (Nat.mod_lt _ (Nat.pos_of_ne_zero h)) (Nat.mod_lt _ (Nat.pos_of_ne_zero h))
@[noinline] unsafe def bcountFromU (b : ByteArray) (t : UInt8) (i n acc : USize) : USize :=
  if i < n then bcountFromU b t (i + 1) n (if b.uget i lcProof == t then acc + 1 else acc) else acc
@[implemented_by bcountFromU] def bcountFrom (_ : ByteArray) (_ : UInt8) (_ _ acc : USize) : USize := acc
@[noinline] unsafe def bfindU (b : ByteArray) (t : UInt8) (i n : USize) : USize :=
  if i < n then if b.uget i lcProof == t then i else bfindU b t (i + 1) n else n
@[implemented_by bfindU] def bfindFrom (_ : ByteArray) (_ : UInt8) (_ n : USize) : USize := n
def bcount (b : ByteArray) (t : UInt8) : Nat := (bcountFrom b t 0 b.usize 0).toNat
def bfind (b : ByteArray) (t : UInt8) : Nat := (bfindFrom b t 0 b.usize).toNat

def rss : IO Nat := do
  let s ← IO.FS.readFile \"/proc/self/status\"
  for l in s.splitOn \"\\n\" do
    if l.startsWith \"VmRSS:\" then
      return l.foldl (fun n c => if c.isDigit then n * 10 + (c.toNat - 48) else n) 0
  return 0

@[noinline] def drive (io : Bool) (run : Nat → IO String) : IO Unit := do
  let z ← IO.mkRef 0
  if io then
    for _ in [0:3] do
      IO.println (← run (← z.get))
      (← IO.getStdout).flush
    return
  let first ← run (← z.get)
  IO.println first
  let t0 ← IO.monoMsNow
  let mut warm := 0
  let mut reps := 0
  let mut bad := false
  for _ in [0:4000] do
    let s ← run (← z.get)
    if s != first then bad := true
    reps := reps + 1
    let dt := (← IO.monoMsNow) - t0
    if warm == 0 && (dt > 25 || reps ≥ 1000) then warm := (← rss)
    if dt > 100 then break
  if bad then IO.println \"UNSTABLE\"
  IO.eprintln s!\"DTRSS {warm} {← rss} {reps}\"
"

def renderFile (ps : Array (Nat × Bool × String)) : String :=
  let body := ps.foldl (fun s (_, _, x) => s ++ x) prelude
  let arms := ps.foldl (fun s (k, io, _) => s ++ s!"  | \"{k}\" => drive {io} P{k}.run\n") ""
  body ++ "\ndef main (args : List String) : IO UInt32 := do\n  try IO.eprintln \"DTMAIN\" catch _ => pure ()\n  match args.headD \"\" with\n" ++ arms ++ "  | _ => return 99\n  return 7\n"

structure Cfg where
  martel : String
  exporter : String
  work : String
  jobs : Nat := 12
  keep : Bool := false
  batch : Nat := 50
  flags : Array String := #["--auto-hooks"]

def bashBin : IO String := return (← IO.getEnv "BASH_BIN").getD "bash"

def shell (dir script : String) (args : Array String := #[]) : IO IO.Process.Output := do
  IO.Process.output { cmd := ← bashBin, args := #["-c", script, "difftest"] ++ args, cwd := some dir, stdin := .null }

inductive Verdict where
  | same
  | excluded (why : String)
  | invalid (why : String)
  | unsupported (why : String)
  | bad (kind detail : String)
  deriving Inhabited, BEq

def Verdict.render : Verdict → String
  | .same => "same"
  | .excluded w => s!"excluded {w}"
  | .invalid w => s!"invalid {w}"
  | .unsupported w => s!"unsupported {w}"
  | .bad k d => s!"MISMATCH {k} {d}"

def leanStep : String :=
  "ulimit -v 24000000; export LEAN_PATH=$PWD; timeout -k 1 400 lean -j2 B.lean -o B.olean -c B.c >lean.log 2>&1"

def ccStep : String :=
  "timeout -k 1 400 leanc -O0 -DNDEBUG B.c -o stock >cc.log 2>&1"

def martelStep : String :=
  "export LEAN_PATH=$PWD; \"$1\" --module B --entry main -o B.lir >exp.log 2>&1 && ulimit -v 8000000 && timeout -k 1 120 \"$2\" lean-build B.lir -o martel \"${@:3}\" >martel.log 2>&1"

def runStep : String :=
  "for k in \"$@\"; do for b in stock martel; do
  d=r/$b.$k; rm -rf $d; mkdir -p $d/cwd
  ( cd $d/cwd; ulimit -v 12000000; ulimit -c 0; ulimit -f 200000
    env -i PATH=\"$PATH\" LC_ALL=C.UTF-8 LEAN_BACKTRACE=0 LEAN_NUM_THREADS=2 DT_KEEP=kept DT_EMPTY= timeout -k 1 10 ../../../$b $k < <(printf 'line one\\nzwei é\\n\\nlast') >../out 2>../err; echo $? >../rc ) 2>/dev/null
  rm -rf $d/cwd; done; done"

def firstDiff (a b : ByteArray) : String := Id.run do
  let n := min a.size b.size
  let mut i := 0
  while i < n && a[i]! == b[i]! do i := i + 1
  let near (x : ByteArray) : String :=
    let s := x.extract (i - 30) (i + 50)
    String.ofList (s.toList.map fun c => if c ≥ 32 && c < 127 then Char.ofNat c.toNat else '.')
  return s!"at byte {i}: stock «{near a}» martel «{near b}»"

def readRss (s : String) : Option (Nat × Nat × Nat) :=
  (s.splitOn "\n").findSome? fun l => match l.splitOn " " with
    | ["DTRSS", a, b, c] => some (a.toNat!, b.toNat!, c.toNat!)
    | _ => none

def safeText (b : ByteArray) : String := (String.fromUTF8? b).getD (toString b.size)

def distinctLines (ls : List String) : List String :=
  (ls.foldl (fun (acc : List String × Std.HashSet String) l =>
    if l.startsWith "DTRSS" || l.isEmpty || l == "DTMAIN" || acc.2.contains l then acc
    else (l :: acc.1, acc.2.insert l)) ([], {})).1.reverse

def errLines (s : String) : List String × List String :=
  let ls := s.splitOn "\n"
  (distinctLines ls, distinctLines (ls.dropWhile (· != "DTMAIN")))

def judge (dir : String) (k : Nat) (io : Bool) : IO Verdict := do
  let rd (b f : String) := IO.FS.readBinFile s!"{dir}/r/{b}.{k}/{f}"
  let rc (b : String) : IO Nat := return ((safeText (← rd b "rc")).trimAscii.toString.toNat?).getD 999
  let (r1, r2) := (← rc "stock", ← rc "martel")
  let (o1, o2) := (← rd "stock" "out", ← rd "martel" "out")
  let (e1, e2) := (safeText (← rd "stock" "err"), safeText (← rd "martel" "err"))
  if r1 ≥ 124 || (!io && r1 != 7) then return .excluded s!"stock exit {r1} {((e1.replace "\n" " ").take 60).toString}"
  if r1 != r2 then return .bad "exit" s!"stock {r1} martel {r2} {(e2.take 200).toString}"
  if o1 != o2 then return .bad "stdout" (firstDiff o1 o2)
  match readRss e1, readRss e2 with
  | some (a1, b1, _), some (a2, b2, n2) =>
    if b2 > a2 + 768 + 2 * (b1 - a1) then return .bad "leak" s!"martel {a2} to {b2} kB over {n2} runs, stock {a1} to {b1}"
  | _, _ => pure ()
  let (all1, main1) := errLines e1
  let (all2, main2) := errLines e2
  if main1.any (!all2.contains ·) || main2.any (!all1.contains ·) then
    return .bad "stderr" (firstDiff ("\n".intercalate main1).toUTF8 ("\n".intercalate main2).toUTF8)
  return .same

def errorLines (log : String) : List Nat :=
  (log.splitOn "\n").filterMap fun l =>
    if l.startsWith "B.lean:" && l.contains ": error" then ((l.splitOn ":").getD 1 "").toNat? else none

def badPrograms (src log : String) : List Nat := Id.run do
  let errs := errorLines log
  let mut cur := 0
  let mut line := 0
  let mut out := []
  for l in src.splitOn "\n" do
    line := line + 1
    if l.startsWith "namespace P" then cur := (l.drop 11).toString.toNat!
    if errs.contains line && !out.contains cur then out := cur :: out
  return out

def clip (s : String) (n : Nat := 300) : String := ((s.replace "\n" " | ").take n).toString

def runSet (c : Cfg) (dir : String) : Nat → Array (Nat × Bool × String) → IO (Array (Nat × Verdict))
  | 0, ps => return ps.map fun (k, _) => (k, .invalid "retries exhausted")
  | f + 1, ps => do
    if ps.isEmpty then return #[]
    IO.FS.createDirAll dir
    let src := renderFile ps
    IO.FS.writeFile s!"{dir}/B.lean" src
    let l ← shell dir leanStep
    if l.exitCode != 0 then
      let log ← IO.FS.readFile s!"{dir}/lean.log"
      let bad := (badPrograms src log).filter fun k => ps.any (·.1 == k)
      if bad.isEmpty then
        if ps.size == 1 then return ps.map fun (k, _) => (k, .invalid (clip log))
        let h := ps.size / 2
        return (← runSet c dir f (ps.extract 0 h)) ++ (← runSet c dir f (ps.extract h ps.size))
      let msg (k : Nat) : String := if ps.size == 1 || bad.length == 1 then clip log else s!"rejected by lean, seed {k}"
      return (bad.map fun k => (k, Verdict.invalid (msg k))).toArray ++ (← runSet c dir f (ps.filter fun p => !bad.contains p.1))
    let cc ← IO.asTask (shell dir ccStep)
    let m ← shell dir martelStep (#[c.exporter, c.martel] ++ c.flags)
    let cc ← IO.ofExcept cc.get
    if cc.exitCode != 0 then
      return ps.map fun (k, _) => (k, .excluded "stock C build failed")
    if m.exitCode != 0 then
      if ps.size == 1 then
        let log := (← IO.FS.readFile s!"{dir}/exp.log") ++ (← (IO.FS.readFile s!"{dir}/martel.log").catchExceptions fun _ => pure "")
        return ps.map fun (k, _) => (k, if log.contains "error:" || log.contains "cannot encode" then .unsupported (clip log) else .bad "compiler" s!"exit {m.exitCode} {clip log}")
      let h := ps.size / 2
      return (← runSet c dir f (ps.extract 0 h)) ++ (← runSet c dir f (ps.extract h ps.size))
    let _ ← shell dir runStep (ps.map fun p => toString p.1)
    let vs ← ps.mapM fun (k, io, _) => return (k, ← judge dir k io)
    if ps.size > 1 && vs.all (fun v => v.2 matches .excluded _) then
      let h := ps.size / 2
      return (← runSet c dir f (ps.extract 0 h)) ++ (← runSet c dir f (ps.extract h ps.size))
    return vs

def activeOps : Array Op := (allOps.filter fun o => !refused o).toArray

def progOf (seed : Nat) : Nat × Bool × String :=
  let p := genProg seed activeOps
  (seed, p.io, p.render)

def runPool (jobs : Nat) (work : Array (IO Unit)) : IO Unit := do
  let next ← IO.mkRef 0
  let worker : IO Unit := do
    for _ in work do
      let i ← next.modifyGet fun i => (i, i + 1)
      if h : i < work.size then work[i]
  let ts ← (List.range jobs).mapM fun _ => IO.asTask worker .dedicated
  for t in ts do IO.ofExcept t.get

def tally (vs : Array (Nat × Verdict)) : String :=
  let c (f : Verdict → Bool) := (vs.filter fun v => f v.2).size
  s!"programs {vs.size}, same {c (· matches .same)}, mismatch {c (· matches .bad ..)}, excluded {c (· matches .excluded _)}, unsupported {c (· matches .unsupported _)}, invalid {c (· matches .invalid _)}"

def cmdRun (c : Cfg) (lo hi : Nat) : IO UInt32 := do
  let all ← IO.mkRef #[]
  let nb := (hi - lo + c.batch - 1) / c.batch
  let out ← IO.getStdout
  let job (b : Nat) : IO Unit := do
    let a := lo + b * c.batch
    let ps := ((List.range (min c.batch (hi - a))).map fun i => progOf (a + i)).toArray
    let dir := s!"{c.work}/b{a}"
    let vs ← runSet c dir 40 ps
    for (k, v) in vs do
      match v with
      | .same => pure ()
      | v =>
        out.putStr s!"{k} {v.render}\n"
        if v matches .bad .. then IO.FS.writeFile s!"{c.work}/{k}.lean" (renderFile #[progOf k])
    all.modify (· ++ vs)
    unless c.keep || vs.any (·.2 matches .bad ..) do IO.FS.removeDirAll dir
    out.putStr s!"batch {a} done; {tally (← all.get)}\n"
    out.flush
  runPool c.jobs ((Array.range nb).map job)
  let vs ← all.get
  IO.println s!"seeds {lo} to {hi - 1}: {tally vs}"
  return if vs.any (·.2 matches .bad ..) then 1 else 0

def cmdProbe (c : Cfg) : IO UInt32 := do
  let ops := allOps.toArray
  let out ← IO.getStdout
  let missing ← IO.mkRef #[]
  let job (i : Nat) : IO Unit := do
    let some o := ops[i]? | return
    let act : M Tm := do
      let ts ← o.args.mapM fun a => return (← fresh "a", a)
      return .s s!"@[noinline] def f{sig ts} : {o.res.render} := " ++ fill o.tmpl (ts.map fun t => .s t.1) ++
        .s s!"\ndef run (z : Nat) : IO String := do return Sh.sh (f{"".intercalate (ts.map fun t => " (" ++ t.2.dflt ++ ")")})"
    let (t, _) := act.run { rng := 1 }
    let vs ← runSet c s!"{c.work}/p{i}" 3 #[(i, false, s!"namespace P{i}\n{t.render}\nend P{i}\n")]
    for (_, v) in vs do
      unless v == .same do
        out.putStr s!"{opId o}  {v.render}\n"
        missing.modify (·.push i)
    IO.FS.removeDirAll s!"{c.work}/p{i}"
  runPool c.jobs ((Array.range ops.size).map job)
  let m ← missing.get
  let new := (Array.range ops.size).filter fun i => m.contains i && !(ops[i]?.any refused)
  let stale := (Array.range ops.size).filter fun i => !m.contains i && ops[i]?.any refused
  let show_ (a : Array Nat) := ", ".intercalate (a.toList.map fun i => (ops[i]?.map opId).getD "")
  IO.println s!"ops {ops.size}, refused {m.size}, unexpected: {show_ new}, now accepted: {show_ stale}"
  return if new.isEmpty && stale.isEmpty then 0 else 1

def Tm.count : Tm → Nat
  | .cat a b => a.count + b.count
  | .ty _ a | .stmt a => a.count + 1
  | _ => 0

def Tm.replaceAt : Tm → Nat → (Tm → Tm) → Tm
  | .cat a b, i, f =>
    if i < a.count then .cat (a.replaceAt i f) b else .cat a (b.replaceAt (i - a.count) f)
  | .ty t a, i, f => if i == 0 then f (.ty t a) else .ty t (a.replaceAt (i - 1) f)
  | .stmt a, i, f => if i == 0 then f (.stmt a) else .stmt (a.replaceAt (i - 1) f)
  | t, _, _ => t

def Tm.get? : Tm → Nat → Option Tm
  | .cat a b, i => if i < a.count then a.get? i else b.get? (i - a.count)
  | .ty t a, i => if i == 0 then some (.ty t a) else a.get? (i - 1)
  | .stmt a, i => if i == 0 then some (.stmt a) else a.get? (i - 1)
  | _, _ => none

def Tm.subs (t : T) : Tm → List Tm
  | .cat a b => a.subs t ++ b.subs t
  | .ty u a => if u == t then [.ty u a] else a.subs t
  | .stmt a => a.subs t
  | _ => []

def variants (t : Tm) (i : Nat) : List Tm :=
  match t.get? i with
  | some (.stmt _) => [t.replaceAt i fun _ => .nil]
  | some (.ty u a) =>
    let d : Tm := .ty u (.s s!"({u.dflt} : {u.render})")
    let small := if a.render.length ≤ d.render.length then [] else [t.replaceAt i fun _ => d]
    small ++ ((a.subs u).take 4).map fun s => t.replaceAt i fun _ => s
  | _ => []

def Prog.candidates (p : Prog) : Array Prog := Id.run do
  let mut out := #[]
  for i in [0:p.decls.size] do
    if i + 1 < p.decls.size then out := out.push { p with decls := p.decls.eraseIdx! i }
  for i in [0:p.decls.size] do
    let j := p.decls.size - 1 - i
    let d := p.decls[j]!
    for k in [0:d.count] do
      for v in variants d k do out := out.push { p with decls := p.decls.set! j v }
  return out

def kindOf : Verdict → String
  | .bad k _ => k
  | _ => ""

def shrinkGo (c : Cfg) (kind : String) : Nat → Prog → Nat → IO Prog
  | 0, p, _ => return p
  | f + 1, p, start => do
    let cs := p.candidates
    let hit ← IO.mkRef (none : Option Nat)
    let next ← IO.mkRef 0
    let worker (w : Nat) : IO Unit := do
      for _ in cs do
        let i ← next.modifyGet fun i => (i, i + 1)
        if i ≥ cs.size then break
        let j := (i + start) % cs.size
        if let some h := ← hit.get then if h ≤ i then break
        let q := cs[j]!
        let vs ← runSet c s!"{c.work}/s{p.seed}.{w}" 1 #[(p.seed, p.io, q.render)]
        if vs.any fun v => kindOf v.2 == kind then
          hit.modify fun h => some (match h with | some h => min h i | none => i)
          break
    let ts ← (List.range c.jobs).mapM fun w => IO.asTask (worker w) .dedicated
    for t in ts do IO.ofExcept t.get
    match ← hit.get with
    | none => return p
    | some i =>
      let j := (i + start) % cs.size
      let q := cs[j]!
      IO.eprintln s!"shrunk to {q.render.length} bytes"
      IO.FS.writeFile s!"{c.work}/{p.seed}.min.lean" q.render
      shrinkGo c kind f q (if j < p.decls.size then 0 else j)

def cmdShrink (c : Cfg) (seed : Nat) : IO UInt32 := do
  let p := genProg seed activeOps
  let vs ← runSet c s!"{c.work}/s{seed}" 1 #[(seed, p.io, p.render)]
  let kind := kindOf (vs.getD 0 default).2
  if kind.isEmpty then
    IO.println s!"seed {seed}: {((vs.getD 0 default).2).render}"
    return 0
  let q ← shrinkGo c kind 400 p 0
  let vs ← runSet c s!"{c.work}/s{seed}" 1 #[(seed, q.io, q.render)]
  IO.println s!"{((vs.getD 0 default).2).render}\n{q.render}"
  return 1

def readCases (dir : String) : IO (Array String × Array (Nat × Bool × String)) := do
  let fs : Array String := ((← System.FilePath.readDir dir).map fun e => e.path.toString).qsort (fun a b => decide (a < b))
  let mut ps := #[]
  for f in fs do
    let k := ps.size
    ps := ps.push (k, f.endsWith "IO.lean", s!"namespace P{k}\n{← IO.FS.readFile f}\nend P{k}\n")
  return (fs, ps)

def cmdCases (c : Cfg) (dir : String) : IO UInt32 := do
  let (fs, ps) ← readCases dir
  let vs ← runSet c s!"{c.work}/cases" 40 ps
  for (k, v) in vs do IO.println s!"{((fs.getD k "").splitOn "/").getLastD ""}: {v.render}"
  IO.println (tally vs)
  return if vs.all (·.2 == .same) then 0 else 1

def semanticsStep : String :=
  "sem=$1; shift; for k in \"$@\"; do for b in virtual allocated; do
  d=r/$b.$k; rm -rf $d; mkdir -p $d; if [ $b = allocated ]; then m=--allocated; else m=; fi
  ( ulimit -v 12000000; ulimit -c 0
    printf 'line one\\nzwei é\\n\\nlast' | timeout -k 1 120 \"$sem\" B.lir $m $SEMFLAGS --env \"PATH=$PATH\" --env LC_ALL=C.UTF-8 --env LEAN_BACKTRACE=0 --env LEAN_NUM_THREADS=2 --env DT_KEEP=kept --env DT_EMPTY= -- $k >$d/out 2>$d/err; echo ${PIPESTATUS[1]} >$d/rc ) 2>/dev/null
  done; done"

def repeatsTail (long short : ByteArray) (extra : Nat) : Bool := Id.run do
  if long == short then return true
  if extra == 0 || long.size < short.size || (long.size - short.size) % extra != 0 then return false
  let period := (long.size - short.size) / extra
  if period > short.size || long.extract 0 short.size != short then return false
  for i in [short.size:long.size] do
    if long[i]! != long[i - period]! then return false
  return true

def splitRss (err : String) : String × Nat :=
  match (err.splitOn "DTRSS ") with
  | [a, b] => (a, (((b.splitOn "\n").headD "").splitOn " ").getLastD "" |>.toNat!)
  | _ => (err, 0)

def judgeSemantics (dir : String) (k : Nat) (mode : String) : IO Verdict := do
  let rd (b f : String) := IO.FS.readBinFile s!"{dir}/r/{b}.{k}/{f}"
  let rc (b : String) : IO Nat := return ((safeText (← rd b "rc")).trimAscii.toString.toNat?).getD 999
  let (r1, r2) := (← rc "martel", ← rc mode)
  let e2 := safeText (← rd mode "err")
  if r1 == 124 || r1 == 137 then return .excluded s!"compiled program exit {r1}"
  if r2 == 120 then return .unsupported (clip (((e2.splitOn "semantics: ").getLastD "").trimAscii.toString))
  if r2 == 124 || r2 == 137 then return .excluded s!"{mode} run hit the time limit"
  if r1 != r2 then return .bad "exit" s!"martel {r1} {mode} {r2} {(e2.takeEnd 400).toString}"
  let (o1, o2) := (← rd "martel" "out", ← rd mode "out")
  if o1 != o2 then return .bad "stdout" s!"{mode} {firstDiff o1 o2}"
  let (a1, n1) := splitRss (safeText (← rd "martel" "err"))
  let (a2, n2) := splitRss e2
  unless repeatsTail a1.toUTF8 a2.toUTF8 (n1 - n2) do return .bad "stderr" s!"{mode} {firstDiff a1.toUTF8 a2.toUTF8}"
  return .same

def runSemantics (c : Cfg) (sem dir : String) : Nat → Array (Nat × Bool × String) → IO (Array (Nat × Verdict))
  | 0, ps => return ps.map fun (k, _) => (k, .invalid "retries exhausted")
  | f + 1, ps => do
    if ps.isEmpty then return #[]
    IO.FS.createDirAll dir
    IO.FS.writeFile s!"{dir}/B.lean" (renderFile ps)
    let l ← shell dir leanStep
    if l.exitCode != 0 then
      let bad := (badPrograms (renderFile ps) (← IO.FS.readFile s!"{dir}/lean.log")).filter fun k => ps.any (·.1 == k)
      if bad.isEmpty then return ps.map fun (k, _) => (k, .invalid "rejected by lean")
      return (bad.map fun k => (k, Verdict.invalid "rejected by lean")).toArray ++
        (← runSemantics c sem dir f (ps.filter fun p => !bad.contains p.1))
    let m ← shell dir martelStep (#[c.exporter, c.martel] ++ c.flags)
    if m.exitCode != 0 then
      if ps.size == 1 then return ps.map fun (k, _) => (k, .unsupported "does not build with martel")
      let h := ps.size / 2
      return (← runSemantics c sem dir f (ps.extract 0 h)) ++ (← runSemantics c sem dir f (ps.extract h ps.size))
    let ks := ps.map fun p => toString p.1
    let _ ← shell dir (runStep.replace "in stock martel;" "in martel;") ks
    let _ ← shell dir (semanticsStep.replace "$SEMFLAGS" (" ".intercalate c.flags.toList)) (#[sem] ++ ks)
    ps.mapM fun (k, _) => do
      match ← judgeSemantics dir k "virtual" with
      | .same => return (k, ← judgeSemantics dir k "allocated")
      | v => return (k, v)

def cmdSemantics (c : Cfg) (sem : String) (groups : Array (String × Array (Nat × Bool × String))) : IO UInt32 := do
  let all ← IO.mkRef #[]
  let out ← IO.getStdout
  let job (name : String) (ps : Array (Nat × Bool × String)) : IO Unit := do
    let vs ← runSemantics c sem s!"{c.work}/{name}" 40 ps
    for (k, v) in vs do
      unless v == .same do out.putStr s!"{name} {k} {v.render}\n"
    all.modify (· ++ vs)
    unless c.keep || vs.any (·.2 matches .bad ..) do IO.FS.removeDirAll s!"{c.work}/{name}"
    out.flush
  runPool c.jobs (groups.map fun (name, ps) => job name ps)
  let vs ← all.get
  IO.println s!"semantics: {tally vs}"
  return if vs.any (·.2 matches .bad ..) then 1 else 0

def memorySource : String := "@[extern \"syscall\"] opaque Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def blockSize (r : UInt64) : Nat :=
  let part := (r >>> 8).toNat % 1000
  (r >>> 20).toNat % (if part < 700 then 520 else if part < 850 then 2100 else if part < 960 then 9000 else if part < 995 then 70000 else 400000)

def intact (first : UInt8) (b : ByteArray) : Bool := Id.run do
  for i in [0:b.size] do
    if b.get! i != first + i.toUInt8 then return false
  return true

def make (first : UInt8) (n : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.empty
  for i in [0:n] do b := b.push (first + i.toUInt8)
  return b

def churn (steps slots : Nat) (seed : UInt64) : IO Nat := do
  let mut live : Array (UInt8 × ByteArray × List Nat) := Array.replicate slots (0, ByteArray.empty, [])
  let mut s := seed
  let mut wrong := 0
  for _ in [0:steps] do
    s := next s
    let at_ := (s >>> 32).toNat % slots
    let (first, b, l) := live[at_]!
    unless intact first b && l == List.range l.length do wrong := wrong + 1
    live := live.set! at_ (0, ByteArray.empty, [])
    if b.isEmpty then live := live.set! at_ (s.toUInt8, make s.toUInt8 (blockSize s), List.range (blockSize s % 40))
  for (first, b, l) in live do
    unless intact first b && l == List.range l.length do wrong := wrong + 1
  return wrong

def privateKb : IO Nat := do
  let _ ← Posix.syscall6 7 0 0 100 0 0 0
  let some line := ((← IO.FS.readFile \"/proc/self/smaps_rollup\").splitOn \"\\n\").find? (·.startsWith \"Private_Dirty\") | return 0
  return (line.toList.filter Char.isDigit).foldl (fun n c => 10 * n + (c.toNat - 48)) 0

def givesBack (threads : Nat) : IO UInt32 := do
  let start ← privateKb
  let mut tasks := #[]
  for t in [0:threads] do tasks := tasks.push (← IO.asTask (churn 4000 200 (t + 2).toUInt64))
  let mut wrong ← churn 100000 1000 1
  for t in tasks do
    match t.get with
    | .ok n => wrong := wrong + n
    | .error _ => wrong := wrong + 1
  let now ← privateKb
  if wrong != 0 then IO.eprintln s!\"{wrong} blocks changed\"
  if now > start + 1000 then IO.eprintln s!\"{start} KB at the start, {now} KB after all was freed\"
  return if wrong == 0 && now ≤ start + 1000 then 0 else 1

def grow (n : Nat) : IO Nat := do
  let mut xs : List Nat := []
  for i in [0:n] do xs := i :: xs
  return xs.length

def growBytes (n : Nat) : IO Nat := do
  let mut kept : Array ByteArray := #[]
  for i in [0:n] do kept := kept.push (ByteArray.mk (Array.replicate 100000 i.toUInt8))
  return kept.size

def growThreads (n : Nat) : IO Nat := do
  let mut ts : Array (Task (Except IO.Error Unit)) := #[]
  for _ in [0:n] do ts := ts.push (← IO.asTask (IO.sleep 2000))
  return ts.size

def main (args : List String) : IO UInt32 := do
  match args.headD \"\" with
  | \"small\" => IO.println (← grow 10000000)
  | \"large\" => IO.println (← growBytes 1000)
  | \"back\" => return ← givesBack 0
  | \"backthreads\" => return ← givesBack 3
  | \"thread\" => IO.println (← growThreads 200)
  | _ => IO.println (← grow 1000)
  return 0
"

def memoryStep : String :=
  "for k in none back backthreads small large thread; do (ulimit -v 60000; ulimit -c 0; timeout -k 1 20 ./martel $k >$k.out 2>$k.err; echo $? >$k.rc); done"

def cmdMemory (c : Cfg) : IO UInt32 := do
  let dir := s!"{c.work}/memory"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/B.lean" memorySource
  let l ← shell dir leanStep
  let m ← shell dir martelStep (#[c.exporter, c.martel] ++ c.flags)
  if l.exitCode != 0 || m.exitCode != 0 then
    IO.println s!"memory: build failed, lean {l.exitCode} martel {m.exitCode}"
    return 1
  let _ ← shell dir memoryStep
  let mut bad := 0
  for (k, rc, err) in [("none", "0", ""), ("back", "0", ""), ("backthreads", "0", ""), ("small", "1", "INTERNAL PANIC: out of memory\n"),
      ("large", "1", "INTERNAL PANIC: out of memory\n"), ("thread", "1", "INTERNAL PANIC: out of memory\n")] do
    let gotRc := (← IO.FS.readFile s!"{dir}/{k}.rc").trimAscii.toString
    let gotErr ← IO.FS.readFile s!"{dir}/{k}.err"
    let ok := gotRc == rc && gotErr == err
    unless ok do bad := bad + 1
    IO.println s!"memory {k}: {if ok then "ok" else "MISMATCH"} exit {gotRc} stderr «{clip gotErr}»"
  return if bad == 0 then 0 else 1

def cmdRecheck (c : Cfg) : IO UInt32 := do
  let all ← IO.mkRef #[]
  let out ← IO.getStdout
  let dirs := (← System.FilePath.readDir c.work).filter fun e => e.fileName.startsWith "b"
  let job (dir : String) : IO Unit := do
    unless ← System.FilePath.pathExists s!"{dir}/r" do return
    let ks := (← System.FilePath.readDir s!"{dir}/r").filterMap fun e =>
      if e.fileName.startsWith "stock." then (e.fileName.drop 6).toString.toNat? else none
    let src ← IO.FS.readFile s!"{dir}/B.lean"
    let ks := ks.filter fun k => src.contains s!"\nnamespace P{k}\n"
    let m ← shell dir martelStep (#[c.exporter, c.martel] ++ c.flags)
    let vs ← if m.exitCode != 0 then pure (ks.map fun k => (k, Verdict.bad "compiler" s!"exit {m.exitCode}")) else do
      let _ ← shell dir (runStep.replace "in stock martel;" "in martel;") (ks.map toString)
      ks.mapM fun k => return (k, ← judge dir k (progOf k).2.1)
    for (k, v) in vs do
      unless v matches .same do out.putStr s!"{k} {v.render}\n"
    all.modify (· ++ vs)
    out.flush
  runPool c.jobs (dirs.map fun e => job e.path.toString)
  let vs ← all.get
  IO.println s!"recheck: {tally vs}"
  return if vs.any (·.2 matches .bad ..) then 1 else 0

def parse (c : Cfg) : List String → Except String (Cfg × List String)
  | "--martel" :: p :: r => parse { c with martel := p } r
  | "--export" :: p :: r => parse { c with exporter := p } r
  | "--work" :: p :: r => parse { c with work := p } r
  | "--jobs" :: n :: r => parse { c with jobs := n.toNat! } r
  | "--batch" :: n :: r => parse { c with batch := n.toNat! } r
  | "--keep" :: r => parse { c with keep := true } r
  | "--no-opt" :: r => parse { c with flags := c.flags.push "--no-opt" } r
  | "--no-avx512" :: r => parse { c with flags := c.flags.push "--no-avx512" } r
  | a :: r =>
    if a.startsWith "--" then .error s!"unknown flag {a}"
    else (parse c r).map fun (c, l) => (c, a :: l)
  | [] => .ok (c, [])

end DiffTest

def main (args : List String) : IO UInt32 := do
  let bin := "packages/martel/.lake/build/bin"
  let cwd ← IO.currentDir
  match DiffTest.parse { martel := s!"{cwd}/{bin}/martel", exporter := s!"{cwd}/{bin}/martel-ir-export", work := s!"{cwd}/build/difftest" } args with
  | .error e =>
    IO.eprintln e
    return 2
  | .ok (c, rest) =>
    IO.FS.createDirAll c.work
    match rest with
    | ["run", lo, hi] => DiffTest.cmdRun c lo.toNat! hi.toNat!
    | ["ops"] =>
      for o in DiffTest.activeOps do IO.println (DiffTest.opId o)
      return 0
    | ["show", k] =>
      IO.print (DiffTest.renderFile #[DiffTest.progOf k.toNat!])
      return 0
    | ["shrink", k] => DiffTest.cmdShrink c k.toNat!
    | ["probe"] => DiffTest.cmdProbe c
    | ["recheck"] => DiffTest.cmdRecheck c
    | ["semantics", sem, lo, hi] =>
      let (lo, hi) := (lo.toNat!, hi.toNat!)
      let batch (b : Nat) := let a := lo + b * c.batch; (s!"sem{a}", ((List.range (min c.batch (hi - a))).map fun i => DiffTest.progOf (a + i)).toArray)
      DiffTest.cmdSemantics c sem ((Array.range ((hi - lo + c.batch - 1) / c.batch)).map batch)
    | ["semantics", sem, d] => return ← DiffTest.cmdSemantics c sem #[("semcases", (← DiffTest.readCases d).2)]
    | ["memory"] => DiffTest.cmdMemory c
    | ["cases", d] => DiffTest.cmdCases c d
    | _ =>
      IO.eprintln "usage: DiffTest [--martel P] [--export P] [--work D] [--jobs N] [--batch N] [--no-opt] [--no-avx512] [--keep] run LO HI | recheck | ops | show SEED | shrink SEED | probe | memory | cases DIR | semantics BIN (LO HI | DIR)"
      return 2
