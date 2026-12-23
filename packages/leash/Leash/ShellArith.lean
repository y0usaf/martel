import Leash.ArithRules
import Leash.ShellAst

namespace Leash.ShellArith

open Leash.ShellAst Leash.ArithRules

abbrev Num := {v : Int // InRange v}

instance : OfNat Num 0 := ⟨⟨0, by decide⟩⟩

def lookupVar (k : String) : List (String × String) → Option String
  | [] => none
  | (k', v') :: rest => if k == k' then some v' else lookupVar k rest

def setVarAssoc (k v : String) : List (String × String) → List (String × String)
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k == k' then (k, v) :: rest
    else (k', v') :: setVarAssoc k v rest

def digitValue (base : UInt64) (c : Char) : Option UInt64 :=
  let n := c.toNat
  if n ≥ 48 && n ≤ 57 then some (n - 48).toUInt64
  else if n ≥ 97 && n ≤ 122 then some (n - 87).toUInt64
  else if n ≥ 65 && n ≤ 90 then some (if base ≤ 36 then n - 55 else n - 29).toUInt64
  else if c == '@' then some 62
  else if c == '_' then some 63
  else none

def digitsIn (base : UInt64) : UInt64 → List Char → Except String UInt64
  | acc, [] => .ok acc
  | acc, c :: rest =>
    match digitValue base c with
    | some d => if d < base then digitsIn base (acc * base + d) rest else .error "value too great for base"
    | none => .error "invalid number"

def decimalIn : UInt64 → List Char → Option UInt64
  | acc, [] => some acc
  | acc, c :: rest =>
    let n := c.toNat
    if n ≥ 48 && n ≤ 57 then decimalIn (acc * 10 + (n - 48).toUInt64) rest else none

def toU64 (n : Int) : UInt64 :=
  if n ≥ 0 then n.toNat.toUInt64
  else (0 : UInt64) - (-n).toNat.toUInt64

def fromU64 (u : UInt64) : Int :=
  if u.toNat < (1 <<< 63) then Int.ofNat u.toNat
  else Int.ofNat u.toNat - Int.ofNat (1 <<< 64)

theorem fromU64_range (u : UInt64) : InRange (fromU64 u) := by
  have h := u.toNat_lt
  have e63 : (1 : Nat) <<< 63 = 9223372036854775808 := by decide
  have e64 : (1 : Nat) <<< 64 = 18446744073709551616 := by decide
  unfold fromU64 InRange
  rw [e63, e64]
  split <;> simp only [Int.ofNat_eq_natCast] <;> omega

def numOf (u : UInt64) : Num :=
  if h : u.toNat < 4611686018427387904 then ⟨Int.ofNat u.toNat, by unfold InRange; simp only [Int.ofNat_eq_natCast]; omega⟩
  else ⟨fromU64 u, fromU64_range u⟩

def wrap64 (n : Int) : Int :=
  if -1073741824 ≤ n ∧ n ≤ 1073741823 then n
  else fromU64 (toU64 n)

theorem wrap64_wraps (n : Int) : Wraps n (wrap64 n) := by
  have e63 : (1 : Nat) <<< 63 = 9223372036854775808 := by decide
  have e64 : (1 : Nat) <<< 64 = 18446744073709551616 := by decide
  unfold wrap64
  split
  · exact ⟨⟨by omega, by omega⟩, rfl⟩
  · refine ⟨fromU64_range _, ?_⟩
    unfold fromU64 toU64
    rw [e63, e64]
    split <;> split <;>
      simp_all only [Int.ofNat_eq_natCast, UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.toUInt64_eq, UInt64.toNat_ofNat] <;>
      omega

@[inline] def wrap (n : Int) : {v : Num // Wraps n v.1} := ⟨⟨wrap64 n, (wrap64_wraps n).range⟩, wrap64_wraps n⟩

def basedLit (whole : List Char) : Except String UInt64 :=
  match whole.span (· != '#') with
  | (ds, '#' :: digits) =>
    match digitsIn 10 0 ds with
    | .error e => .error e
    | .ok base =>
      if base < 2 || base > 64 then .error "invalid arithmetic base"
      else if digits.isEmpty || digits.contains '#' then .error "invalid integer constant"
      else digitsIn base 0 digits
  | _ => digitsIn 10 0 whole

def parseLit (cs : List Char) : Except String Num :=
  let r : Except String UInt64 := match cs with
    | ['0'] => .ok 0
    | '0' :: 'x' :: ds | '0' :: 'X' :: ds => digitsIn 16 0 ds
    | '0' :: ds => digitsIn 8 0 ds
    | _ => match decimalIn 0 cs with
      | some u => .ok u
      | none => basedLit cs
  match r with
  | .ok u => .ok (numOf u)
  | .error e => .error s!"{String.ofList cs}: {e}"

def plainDecimal : List Char → Option Num
  | '-' :: c :: rest => if c == '0' then none else (decimalIn 0 (c :: rest)).map (fun u => numOf (0 - u))
  | ['0'] => some 0
  | c :: rest => if c == '0' then none else (decimalIn 0 (c :: rest)).map numOf
  | [] => some 0

def bnot (a : Num) : Num := ⟨-(a.1 + 1), by have h := a.2; unfold InRange at *; omega⟩
def band (a b : Num) : Num := numOf (toU64 a &&& toU64 b)
def bor (a b : Num) : Num := numOf (toU64 a ||| toU64 b)
def bxor (a b : Num) : Num := numOf (toU64 a ^^^ toU64 b)
def shiftCount (b : Int) : Nat := (toU64 b &&& 63).toNat
def bshl (a b : Num) : Num := numOf (toU64 a <<< (toU64 b &&& 63))
def bshr (a b : Num) : Num :=
  ⟨if a.1 ≥ 0 then Int.ofNat (a.1.toNat >>> shiftCount b)
    else -(Int.ofNat ((-a.1 - 1).toNat >>> shiftCount b) + 1), by
    have h := a.2
    have shrinks (n k : Nat) : n >>> k ≤ n := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
    have h1 := shrinks a.1.toNat (shiftCount b)
    have h2 := shrinks (-a.1 - 1).toNat (shiftCount b)
    generalize a.1.toNat >>> shiftCount b = x at *
    generalize (-a.1 - 1).toNat >>> shiftCount b = y at *
    unfold InRange at *
    simp only [Int.ofNat_eq_natCast]
    split <;> omega⟩

def quot (a b : Int) : Int :=
  let q := Int.ofNat (a.natAbs / b.natAbs)
  if decide (a < 0) == decide (b < 0) then q else -q

def rem (a b : Int) : Int :=
  let r := Int.ofNat (a.natAbs % b.natAbs)
  if a < 0 then -r else r

theorem quot_eq_tdiv (a b : Int) : quot a b = a.tdiv b := by
  unfold quot
  rcases Int.lt_or_le a 0 with ha | ha <;> rcases Int.lt_or_le b 0 with hb | hb
  · rw [decide_eq_true ha, decide_eq_true hb]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
    obtain rfl : a = -(m : Int) := by omega
    obtain rfl : b = -(n : Int) := by omega
    simp [Int.neg_tdiv, Int.tdiv_neg]
  · rw [decide_eq_true ha, decide_eq_false (Int.not_lt.mpr hb)]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -a by omega)
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    obtain rfl : a = -(m : Int) := by omega
    simp [Int.neg_tdiv]
  · rw [decide_eq_false (Int.not_lt.mpr ha), decide_eq_true hb]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -b by omega)
    obtain rfl : b = -(n : Int) := by omega
    simp [Int.tdiv_neg]
  · rw [decide_eq_false (Int.not_lt.mpr ha), decide_eq_false (Int.not_lt.mpr hb)]
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    simp

theorem ofNat_mod_eq_tmod (m n : Nat) : Int.ofNat (m % n) = (m : Int).tmod n := rfl

theorem rem_eq_tmod (a b : Int) : rem a b = a.tmod b := by
  unfold rem
  have hb : a.tmod b = a.tmod (b.natAbs : Int) := by
    rcases Int.natAbs_eq b with h | h
    · rw [← h]
    · rw [h, Int.tmod_neg, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hb, ofNat_mod_eq_tmod]
  split
  · next ha =>
    have h : a = -(a.natAbs : Int) := by omega
    rw [← Int.neg_tmod, ← h]
  · next ha =>
    have h : (a.natAbs : Int) = a := by omega
    rw [h]

def adiv (a b : Num) (hb : b.1 ≠ 0) : {v : Num // Gives .div a b v} :=
  ⟨(wrap (quot a b)).1, _, _, quot_eq_tdiv a b ▸ divides_some hb, (wrap (quot a b)).2⟩

def amod (a b : Num) (hb : b.1 ≠ 0) : {v : Num // Gives .mod a b v} :=
  have h : Gives .mod a b (rem a b) := ⟨_, rem_eq_tmod a b ▸ divides_some hb⟩
  ⟨⟨rem a b, answer_in_range a.2 h⟩, h⟩

def powLoop : Nat → UInt64 → Nat → UInt64 → UInt64
  | 0, _, _, acc => acc
  | f + 1, base, e, acc =>
    if e == 0 then acc
    else powLoop f (base * base) (e / 2) (if e % 2 == 1 then acc * base else acc)

def apow (a b : Num) : Num := numOf (powLoop 64 (toU64 a) b.1.toNat 1)

def boolInt (b : Bool) : Num := if b then ⟨1, by decide⟩ else 0

inductive Tok where
  | num (v : Num)
  | bad (e : String)
  | ident (s : String)
  | elem (name sub : String)
  | plus | minus | star | slash | mod | starstar
  | plusplus | minusminus
  | eq | plusEq | minusEq | starEq | slashEq | modEq
  | shlEq | shrEq | ampEq | caretEq | pipeEq
  | lt | le | gt | ge | eqEq | neq
  | shl | shr
  | amp | caret | pipe
  | andAnd | orOr
  | bang | tilde
  | question | colon | comma
  | lparen | rparen

def isLitChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '#' || c == '@'

def takeSubscript : Nat → List Char → List Char → Option (List Char × List Char)
  | _, _, [] => none
  | d, acc, '[' :: rest => takeSubscript (d + 1) ('[' :: acc) rest
  | 0, acc, ']' :: rest => some (acc.reverse, rest)
  | d + 1, acc, ']' :: rest => takeSubscript d (']' :: acc) rest
  | d, acc, c :: rest => takeSubscript d (c :: acc) rest

def endsInName : List Tok → Bool
  | .ident _ :: _ | .elem _ _ :: _ => true
  | _ => false

def startsName : List Char → Bool
  | [] => false
  | c :: rest => if c == ' ' || c == '\t' || c == '\n' then startsName rest else isIdentStart c

def lexArithFuel : Nat → List Char → List Tok → List Tok
  | 0, _, acc => (.bad "arithmetic expression too long" :: acc).reverse
  | _ + 1, [], acc => acc.reverse
  | f + 1, c :: rest, acc =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      lexArithFuel f rest acc
    else if c.isDigit then
      let (ds, tl) := (c :: rest).span isLitChar
      match parseLit ds with
      | .ok v => lexArithFuel f tl (.num v :: acc)
      | .error e => (.bad e :: acc).reverse
    else if isIdentStart c then
      let (cs, tl) := (c :: rest).span isIdentChar
      match tl with
      | '[' :: more =>
        match takeSubscript 0 [] more with
        | some (sub, tl2) => lexArithFuel f tl2 (.elem (String.ofList cs) (String.ofList sub) :: acc)
        | none => (.bad s!"{String.ofList cs}[{String.ofList more}: bad array subscript" :: acc).reverse
      | _ => lexArithFuel f tl (.ident (String.ofList cs) :: acc)
    else
      match c, rest with
      | '<', '<' :: '=' :: tl => lexArithFuel f tl (.shlEq :: acc)
      | '>', '>' :: '=' :: tl => lexArithFuel f tl (.shrEq :: acc)
      | '+', '+' :: tl =>
        if endsInName acc || startsName tl then lexArithFuel f tl (.plusplus :: acc)
        else lexArithFuel f ('+' :: tl) (.plus :: acc)
      | '-', '-' :: tl =>
        if endsInName acc || startsName tl then lexArithFuel f tl (.minusminus :: acc)
        else lexArithFuel f ('-' :: tl) (.minus :: acc)
      | '*', '*' :: tl => lexArithFuel f tl (.starstar :: acc)
      | '+', '=' :: tl => lexArithFuel f tl (.plusEq :: acc)
      | '-', '=' :: tl => lexArithFuel f tl (.minusEq :: acc)
      | '*', '=' :: tl => lexArithFuel f tl (.starEq :: acc)
      | '/', '=' :: tl => lexArithFuel f tl (.slashEq :: acc)
      | '%', '=' :: tl => lexArithFuel f tl (.modEq :: acc)
      | '&', '=' :: tl => lexArithFuel f tl (.ampEq :: acc)
      | '^', '=' :: tl => lexArithFuel f tl (.caretEq :: acc)
      | '|', '=' :: tl => lexArithFuel f tl (.pipeEq :: acc)
      | '&', '&' :: tl => lexArithFuel f tl (.andAnd :: acc)
      | '|', '|' :: tl => lexArithFuel f tl (.orOr :: acc)
      | '<', '<' :: tl => lexArithFuel f tl (.shl :: acc)
      | '>', '>' :: tl => lexArithFuel f tl (.shr :: acc)
      | '<', '=' :: tl => lexArithFuel f tl (.le :: acc)
      | '>', '=' :: tl => lexArithFuel f tl (.ge :: acc)
      | '=', '=' :: tl => lexArithFuel f tl (.eqEq :: acc)
      | '!', '=' :: tl => lexArithFuel f tl (.neq :: acc)
      | '+', tl => lexArithFuel f tl (.plus :: acc)
      | '-', tl => lexArithFuel f tl (.minus :: acc)
      | '*', tl => lexArithFuel f tl (.star :: acc)
      | '/', tl => lexArithFuel f tl (.slash :: acc)
      | '%', tl => lexArithFuel f tl (.mod :: acc)
      | '=', tl => lexArithFuel f tl (.eq :: acc)
      | '<', tl => lexArithFuel f tl (.lt :: acc)
      | '>', tl => lexArithFuel f tl (.gt :: acc)
      | '&', tl => lexArithFuel f tl (.amp :: acc)
      | '^', tl => lexArithFuel f tl (.caret :: acc)
      | '|', tl => lexArithFuel f tl (.pipe :: acc)
      | '!', tl => lexArithFuel f tl (.bang :: acc)
      | '~', tl => lexArithFuel f tl (.tilde :: acc)
      | '?', tl => lexArithFuel f tl (.question :: acc)
      | ':', tl => lexArithFuel f tl (.colon :: acc)
      | ',', tl => lexArithFuel f tl (.comma :: acc)
      | '(', tl => lexArithFuel f tl (.lparen :: acc)
      | ')', tl => lexArithFuel f tl (.rparen :: acc)
      | _, _ => (.bad s!"unexpected character '{c}' in arithmetic expression" :: acc).reverse

def tagged (e : String) : Bool :=
  match e.toList with
  | c :: _ => c.toNat ≥ 1 && c.toNat ≤ 4
  | [] => false

def tagSubscript (e : String) : String :=
  if tagged e then e else "\x02" ++ e

abbrev AState := List (String × String)
abbrev Fail := AState × String
abbrev Res := Except Fail (Num × AState × List Tok)

structure Ctx where
  scalar : String → Except String String := fun _ => .ok ""
  isAssoc : String → Bool := fun _ => false
  place : String → Int → Except String String := fun _ i => .ok (toString i)
  item : String → String → String := fun _ _ => ""
  isReadonly : String → Bool := fun _ => false
  nested : String → AState → Except Fail (Num × AState) := fun _ vs => .error (vs, "expression recursion level exceeded")

def isAssignOp : Tok → Bool
  | .eq | .plusEq | .minusEq | .starEq | .slashEq | .modEq
  | .shlEq | .shrEq | .ampEq | .caretEq | .pipeEq => true
  | _ => false

inductive BinOp where
  | rule (op : Op)
  | other (f : Num → Num → Num)

def BinOp.Answers : BinOp → Num → Num → Except String Num → Prop
  | .rule op, a, b, .ok v => Gives op a b v
  | .rule op, _, b, .error e => Refuses op b ∧ e = "division by zero"
  | .other f, a, b, out => out = .ok (f a b)

def assignAt : Tok → Option BinOp
  | .eq => some (.other fun _ b => b)
  | .plusEq => some (.rule .add)
  | .minusEq => some (.rule .sub)
  | .starEq => some (.rule .mul)
  | .slashEq => some (.rule .div)
  | .modEq => some (.rule .mod)
  | .shlEq => some (.other bshl)
  | .shrEq => some (.other bshr)
  | .ampEq => some (.other band)
  | .caretEq => some (.other bxor)
  | .pipeEq => some (.other bor)
  | _ => none

theorem isAssignOp_eq (t : Tok) : isAssignOp t = (assignAt t).isSome := by cases t <;> rfl

def applyAssignOp (op : Tok) (cur rhs : Num) :
    {out : Except String Num // ∀ o, assignAt op = some o → o.Answers cur rhs out} :=
  ⟨match op with
    | .eq => .ok rhs
    | .plusEq => .ok (wrap (cur + rhs)).1
    | .minusEq => .ok (wrap (cur - rhs)).1
    | .starEq => .ok (wrap (cur * rhs)).1
    | .slashEq => if h : rhs.1 = 0 then .error "division by zero" else .ok (adiv cur rhs h).1
    | .modEq => if h : rhs.1 = 0 then .error "division by zero" else .ok (amod cur rhs h).1
    | .shlEq => .ok (bshl cur rhs)
    | .shrEq => .ok (bshr cur rhs)
    | .ampEq => .ok (band cur rhs)
    | .caretEq => .ok (bxor cur rhs)
    | .pipeEq => .ok (bor cur rhs)
    | _ => .error "invalid assignment operator",
  by
    cases op <;> rintro _ ⟨⟩ <;> dsimp only
    case plusEq | minusEq | starEq => exact (wrap _).2
    case slashEq =>
      split
      · exact ⟨‹_›, rfl⟩
      · exact (adiv ..).2
    case modEq =>
      split
      · exact ⟨‹_›, rfl⟩
      · exact (amod ..).2
    all_goals rfl⟩

def namesHidden (name v : String) : Except Fail (Num × AState) → Except Fail (Num × AState)
  | .error (vs, e) =>
    if ((v.splitOn "$(").length > 1 && e.endsWith "unexpected character '$'")
        || e.endsWith "unexpected character '`' in arithmetic expression" then
      let tag := if tagged e then (e.take 1).toString else ""
      .error (vs, s!"{tag}{name}: Leash won't run a command hidden in its value")
    else .error (vs, e)
  | ok => ok

def valueInt (cx : Ctx) (vars : AState) (name v : String) : Except Fail (Num × AState) :=
  match plainDecimal v.toList with
  | some n => .ok (n, vars)
  | none => namesHidden name v (cx.nested v vars)

def getVarInt (cx : Ctx) (vars : AState) (name : String) : Except Fail (Num × AState) :=
  match lookupVar name vars with
  | some v => valueInt cx vars name v
  | none =>
    match cx.scalar name with
    | .ok v => valueInt cx vars name v
    | .error e => .error (vars, e)

def elemKey (name key : String) : String := name ++ "[" ++ key ++ "]"

def bareNames : List Char → List Char
  | '$' :: c :: rest => if isIdentStart c then c :: bareNames rest else '$' :: bareNames (c :: rest)
  | c :: rest => c :: bareNames rest
  | [] => []

def elemRef (cx : Ctx) (vars : AState) (name sub : String) : Except Fail (String × String × AState) :=
  if cx.isAssoc name then .ok (elemKey name sub, sub, vars)
  else match cx.nested (if sub.contains '$' then String.ofList (bareNames sub.toList) else sub) vars with
    | .error (vs, e) => .error (vs, tagSubscript e)
    | .ok (i, vs) =>
      match cx.place name i with
      | .ok key => .ok (elemKey name key, key, vs)
      | .error e => .error (vs, e)

@[noinline] def elemText (cx : Ctx) (vars : AState) (name full key : String) : String :=
  match lookupVar full vars with
  | some v => v
  | none =>
    match if key == "0" then lookupVar name vars else none with
    | some v => v
    | none => cx.item name key

theorem elemText_own (cx : Ctx) (vars : AState) (name full key v : String) (h : lookupVar full vars = some v) :
    elemText cx vars name full key = v := by
  simp [elemText, h]

def getElemInt (cx : Ctx) (vars : AState) (name full key : String) : Except Fail (Num × AState) :=
  valueInt cx vars full (elemText cx vars name full key)

def putVarInt (vars : AState) (name : String) (v : Num) : AState :=
  setVarAssoc name (toString v.1) vars

def store (cx : Ctx) (vars : AState) (name full : String) (v : Num) : Except Fail AState :=
  if cx.isReadonly name then .error (vars, name ++ ": readonly variable") else .ok (putVarInt vars full v)

def bumpVar (cx : Ctx) (vars : AState) (name : String) (d : Int) (pre : Bool) :
    Except Fail (Num × AState) := do
  let (cur, vs) ← getVarInt cx vars name
  let nv := (wrap (cur + d)).1
  .ok (if pre then nv else cur, ← store cx vs name name nv)

def bumpElem (cx : Ctx) (vars : AState) (name sub : String) (d : Int) (pre : Bool) :
    Except Fail (Num × AState) := do
  let (full, key, vars1) ← elemRef cx vars name sub
  let (cur, vs) ← getElemInt cx vars1 name full key
  let nv := (wrap (cur + d)).1
  .ok (if pre then nv else cur, ← store cx vs name full nv)

def isTarget : Tok → Bool
  | .ident _ | .elem _ _ => true
  | _ => false

def target (cx : Ctx) (vars : AState) (op : Tok) : Tok → Except Fail (Option String × Num × AState)
  | .ident name =>
    match op with
    | .eq => .ok (some name, 0, vars)
    | _ => do
      let (cur, vs) ← getVarInt cx vars name
      .ok (some name, cur, vs)
  | .elem name sub =>
    match op with
    | .eq => .ok (none, 0, vars)
    | _ => do
      let (full, key, vars1) ← elemRef cx vars name sub
      let (cur, vs) ← getElemInt cx vars1 name full key
      .ok (some full, cur, vs)
  | _ => .error (vars, "invalid assignment target")

def storeAt (cx : Ctx) (vars : AState) (place : Option String) (v : Num) : Tok → Except Fail AState
  | .ident name => store cx vars name name v
  | .elem name sub =>
    match place with
    | some full => store cx vars name full v
    | none => do
      let (full, _, vs) ← elemRef cx vars name sub
      store cx vs name full v
  | _ => .error (vars, "invalid assignment target")

def notVariable : String := "attempted assignment to non-variable"

@[inline] def glance (cx : Ctx) (doEval : Bool) (vars : AState) : List Tok → Except Fail AState
  | .bad e :: _ | .ident _ :: .bad e :: _ | .elem _ _ :: .bad e :: _ => .error (vars, e)
  | .ident _ :: .eq :: _ | .elem _ _ :: .eq :: _ => .ok vars
  | .eq :: _ | .plusEq :: _ | .minusEq :: _ | .starEq :: _ | .slashEq :: _ | .modEq :: _
  | .shlEq :: _ | .shrEq :: _ | .ampEq :: _ | .caretEq :: _ | .pipeEq :: _ => .error (vars, notVariable)
  | .ident name :: _ => if doEval then (getVarInt cx vars name).map (·.2) else .ok vars
  | .elem name sub :: _ =>
    if doEval then do
      let (full, key, vars1) ← elemRef cx vars name sub
      (getElemInt cx vars1 name full key).map (·.2)
    else .ok vars
  | _ => .ok vars

def ends (cx : Ctx) (doEval : Bool) (v : Num) (vars : AState) (rest : List Tok) : Res :=
  match glance cx doEval vars rest with
  | .ok vs => .ok (v, vs, rest)
  | .error e => .error e

def leaf (cx : Ctx) (doEval : Bool) (vars : AState) : List Tok → Res
  | .num v :: tl => ends cx doEval v vars tl
  | .bad e :: _ | .plusplus :: .bad e :: _ | .minusminus :: .bad e :: _
  | .ident _ :: .bad e :: _ | .elem _ _ :: .bad e :: _
  | .plusplus :: .ident _ :: .bad e :: _ | .plusplus :: .elem _ _ :: .bad e :: _
  | .minusminus :: .ident _ :: .bad e :: _ | .minusminus :: .elem _ _ :: .bad e :: _ => .error (vars, e)
  | .plusplus :: .ident name :: tl => bumped tl (bumpVar cx vars name 1 true)
  | .plusplus :: .elem name sub :: tl => bumped tl (bumpElem cx vars name sub 1 true)
  | .minusminus :: .ident name :: tl => bumped tl (bumpVar cx vars name (-1) true)
  | .minusminus :: .elem name sub :: tl => bumped tl (bumpElem cx vars name sub (-1) true)
  | .ident _ :: .eq :: _ | .elem _ _ :: .eq :: _ => .error (vars, notVariable)
  | .ident name :: .plusplus :: tl => pick tl (bumpVar cx vars name 1 false)
  | .elem name sub :: .plusplus :: tl => pick tl (bumpElem cx vars name sub 1 false)
  | .ident name :: .minusminus :: tl => pick tl (bumpVar cx vars name (-1) false)
  | .elem name sub :: .minusminus :: tl => pick tl (bumpElem cx vars name sub (-1) false)
  | .ident name :: tl => pick tl (getVarInt cx vars name)
  | .elem name sub :: tl => pick tl do
    let (full, key, vars1) ← elemRef cx vars name sub
    getElemInt cx vars1 name full key
  | [] => .error (vars, "unexpected end of arithmetic expression")
  | _ => .error (vars, "unexpected token in arithmetic expression")
where
  @[macro_inline] pick (tl : List Tok) (r : Except Fail (Num × AState)) : Res :=
    if doEval then do
      let (v, vs) ← r
      ends cx doEval v vs tl
    else ends cx doEval 0 vars tl
  bumped (tl : List Tok) (r : Except Fail (Num × AState)) : Res :=
    match tl with
    | .plusplus :: _ | .minusminus :: _ =>
      if doEval then do
        let (_, vs) ← r
        .error (vs, "assignment requires lvalue")
      else .error (vars, "assignment requires lvalue")
    | _ => pick tl r

inductive Level where
  | comma | assign | cond | or | and | bitOr | bitXor | bitAnd | eq | rel | shift | add | mul | pow | unary | primary

def Level.tighter : Level → Level
  | .comma => .assign
  | .assign => .cond
  | .cond => .or
  | .or => .and
  | .and => .bitOr
  | .bitOr => .bitXor
  | .bitXor => .bitAnd
  | .bitAnd => .eq
  | .eq => .rel
  | .rel => .shift
  | .shift => .add
  | .add => .mul
  | .mul => .pow
  | .pow => .unary
  | .unary | .primary => .primary

def Level.leftToRight : Level → Bool
  | .assign | .cond | .pow | .unary | .primary => false
  | _ => true

def opAt : Level → Tok → Option BinOp
  | .comma, .comma => some (.other fun _ b => b)
  | .or, .orOr => some (.other fun a b => boolInt (a.1 != 0 || b.1 != 0))
  | .and, .andAnd => some (.other fun a b => boolInt (a.1 != 0 && b.1 != 0))
  | .bitOr, .pipe => some (.other bor)
  | .bitXor, .caret => some (.other bxor)
  | .bitAnd, .amp => some (.other band)
  | .eq, .eqEq => some (.other fun a b => boolInt (a.1 == b.1))
  | .eq, .neq => some (.other fun a b => boolInt (a.1 != b.1))
  | .rel, .lt => some (.other fun a b => boolInt (a.1 < b.1))
  | .rel, .le => some (.other fun a b => boolInt (a.1 ≤ b.1))
  | .rel, .gt => some (.other fun a b => boolInt (a.1 > b.1))
  | .rel, .ge => some (.other fun a b => boolInt (a.1 ≥ b.1))
  | .shift, .shl => some (.other bshl)
  | .shift, .shr => some (.other bshr)
  | .add, .plus => some (.rule .add)
  | .add, .minus => some (.rule .sub)
  | .mul, .star => some (.rule .mul)
  | .mul, .slash => some (.rule .div)
  | .mul, .mod => some (.rule .mod)
  | _, _ => none

def signAt : Tok → Option BinOp
  | .plus => some (.rule .add)
  | .minus => some (.rule .sub)
  | .bang => some (.other fun _ a => boolInt (a.1 == 0))
  | .tilde => some (.other fun _ a => bnot a)
  | _ => none

def rightRuns : Tok → Bool → Num → Bool
  | .orOr, doEval, l => doEval && l.1 == 0
  | .andAnd, doEval, l => doEval && l.1 != 0
  | _, doEval, _ => doEval

def assigns : List Tok → Bool
  | t :: op :: _ => isTarget t && isAssignOp op
  | _ => false

def heads (p : Tok → Bool) : List Tok → Bool
  | t :: _ => p t
  | [] => false

def isPower : Tok → Bool
  | .starstar => true
  | _ => false

def isQuestion : Tok → Bool
  | .question => true
  | _ => false

def isColon : Tok → Bool
  | .colon => true
  | _ => false

def isOpen : Tok → Bool
  | .lparen => true
  | _ => false

def isClose : Tok → Bool
  | .rparen => true
  | _ => false

def tooComplex : String := "arithmetic expression too complex"

inductive Place where
  | whole (level : Level)
  | after (level : Level) (left : Num)

inductive Follows (cx : Ctx) (cut : Prop) : Nat → Place → Bool → AState → List Tok → Res → Prop where
  | tooLong {p d vs ts} : cut → Follows cx cut 0 p d vs ts (.error (vs, tooComplex))
  | first {n L d vs ts l vs1 rest out} : L.leftToRight = true →
      Follows cx cut n (.whole L.tighter) d vs ts (.ok (l, vs1, rest)) →
      Follows cx cut n (.after L l) d vs1 rest out → Follows cx cut (n + 1) (.whole L) d vs ts out
  | firstFails {n L d vs ts e} : L.leftToRight = true →
      Follows cx cut n (.whole L.tighter) d vs ts (.error e) → Follows cx cut (n + 1) (.whole L) d vs ts (.error e)
  | done {n L d vs ts l} : heads (fun t => (opAt L t).isSome) ts = false → Follows cx cut (n + 1) (.after L l) d vs ts (.ok (l, vs, ts))
  | step {n L d vs t tl op l r v vs2 tl2 out} : opAt L t = some op →
      Follows cx cut n (.whole L.tighter) (rightRuns t d l) vs tl (.ok (r, vs2, tl2)) →
      (d = true → op.Answers l r (.ok v)) →
      Follows cx cut n (.after L v) d vs2 tl2 out → Follows cx cut (n + 1) (.after L l) d vs (t :: tl) out
  | stepFails {n L d vs t tl op l e} : opAt L t = some op →
      Follows cx cut n (.whole L.tighter) (rightRuns t d l) vs tl (.error e) → Follows cx cut (n + 1) (.after L l) d vs (t :: tl) (.error e)
  | stepRefused {n L vs t tl op l r vs2 tl2 e} : opAt L t = some op →
      Follows cx cut n (.whole L.tighter) (rightRuns t true l) vs tl (.ok (r, vs2, tl2)) →
      op.Answers l r (.error e) → Follows cx cut (n + 1) (.after L l) true vs (t :: tl) (.error (vs2, e))
  | assign {n vs t op o tl place cur vs0 r vs1 rest v vs2} : isTarget t = true → assignAt op = some o →
      target cx vs op t = .ok (place, cur, vs0) →
      Follows cx cut n (.whole .assign) true vs0 tl (.ok (r, vs1, rest)) → o.Answers cur r (.ok v) →
      storeAt cx vs1 place v t = .ok vs2 →
      Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (.ok (v, vs2, rest))
  | assignSkipped {n vs t op tl r vs1 rest} : assigns (t :: op :: tl) = true →
      Follows cx cut n (.whole .assign) false vs tl (.ok (r, vs1, rest)) →
      Follows cx cut (n + 1) (.whole .assign) false vs (t :: op :: tl) (.ok (0, vs1, rest))
  | assignSkippedFails {n vs t op tl e} : assigns (t :: op :: tl) = true →
      Follows cx cut n (.whole .assign) false vs tl (.error e) → Follows cx cut (n + 1) (.whole .assign) false vs (t :: op :: tl) (.error e)
  | targetFails {n vs t op tl e} : assigns (t :: op :: tl) = true → target cx vs op t = .error e →
      Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (.error e)
  | assignFails {n vs t op tl place cur vs0 e} : assigns (t :: op :: tl) = true →
      target cx vs op t = .ok (place, cur, vs0) → Follows cx cut n (.whole .assign) true vs0 tl (.error e) →
      Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (.error e)
  | assignRefused {n vs t op o tl place cur vs0 r vs1 rest e} : isTarget t = true → assignAt op = some o →
      target cx vs op t = .ok (place, cur, vs0) →
      Follows cx cut n (.whole .assign) true vs0 tl (.ok (r, vs1, rest)) → o.Answers cur r (.error e) →
      Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (.error (vs1, e))
  | storeFails {n vs t op o tl place cur vs0 r vs1 rest v e} : isTarget t = true → assignAt op = some o →
      target cx vs op t = .ok (place, cur, vs0) →
      Follows cx cut n (.whole .assign) true vs0 tl (.ok (r, vs1, rest)) → o.Answers cur r (.ok v) →
      storeAt cx vs1 place v t = .error e →
      Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (.error e)
  | noAssign {n d vs ts out} : assigns ts = false → Follows cx cut n (.whole .cond) d vs ts out → Follows cx cut (n + 1) (.whole .assign) d vs ts out
  | noCond {n d vs ts c vs1 rest} : Follows cx cut n (.whole .or) d vs ts (.ok (c, vs1, rest)) → heads isQuestion rest = false →
      Follows cx cut (n + 1) (.whole .cond) d vs ts (.ok (c, vs1, rest))
  | cond {n d vs ts c vs1 tl a vs2 tl2 b vs3 rest} : Follows cx cut n (.whole .or) d vs ts (.ok (c, vs1, .question :: tl)) →
      Follows cx cut n (.whole .comma) (d && c.1 != 0) vs1 tl (.ok (a, vs2, .colon :: tl2)) →
      Follows cx cut n (.whole .cond) (d && c.1 == 0) vs2 tl2 (.ok (b, vs3, rest)) →
      Follows cx cut (n + 1) (.whole .cond) d vs ts (.ok (if c.1 != 0 then a else b, vs3, rest))
  | condFails {n d vs ts e} : Follows cx cut n (.whole .or) d vs ts (.error e) → Follows cx cut (n + 1) (.whole .cond) d vs ts (.error e)
  | thenFails {n d vs ts c vs1 tl e} : Follows cx cut n (.whole .or) d vs ts (.ok (c, vs1, .question :: tl)) →
      Follows cx cut n (.whole .comma) (d && c.1 != 0) vs1 tl (.error e) → Follows cx cut (n + 1) (.whole .cond) d vs ts (.error e)
  | noColon {n d vs ts c vs1 tl a vs2 rest} : Follows cx cut n (.whole .or) d vs ts (.ok (c, vs1, .question :: tl)) →
      Follows cx cut n (.whole .comma) (d && c.1 != 0) vs1 tl (.ok (a, vs2, rest)) → heads isColon rest = false →
      Follows cx cut (n + 1) (.whole .cond) d vs ts (.error (vs2, "expected ':' in ternary expression"))
  | elseFails {n d vs ts c vs1 tl a vs2 tl2 e} : Follows cx cut n (.whole .or) d vs ts (.ok (c, vs1, .question :: tl)) →
      Follows cx cut n (.whole .comma) (d && c.1 != 0) vs1 tl (.ok (a, vs2, .colon :: tl2)) →
      Follows cx cut n (.whole .cond) (d && c.1 == 0) vs2 tl2 (.error e) → Follows cx cut (n + 1) (.whole .cond) d vs ts (.error e)
  | noPower {n d vs ts l vs1 rest} : Follows cx cut n (.whole .unary) d vs ts (.ok (l, vs1, rest)) → heads isPower rest = false →
      Follows cx cut (n + 1) (.whole .pow) d vs ts (.ok (l, vs1, rest))
  | power {n d vs ts l vs1 tl r vs2 rest v} : Follows cx cut n (.whole .unary) d vs ts (.ok (l, vs1, .starstar :: tl)) →
      Follows cx cut n (.whole .pow) d vs1 tl (.ok (r, vs2, rest)) → (d = true → 0 ≤ r.1 ∧ v = apow l r) →
      Follows cx cut (n + 1) (.whole .pow) d vs ts (.ok (v, vs2, rest))
  | baseFails {n d vs ts e} : Follows cx cut n (.whole .unary) d vs ts (.error e) → Follows cx cut (n + 1) (.whole .pow) d vs ts (.error e)
  | exponentFails {n d vs ts l vs1 tl e} : Follows cx cut n (.whole .unary) d vs ts (.ok (l, vs1, .starstar :: tl)) →
      Follows cx cut n (.whole .pow) d vs1 tl (.error e) → Follows cx cut (n + 1) (.whole .pow) d vs ts (.error e)
  | exponentNegative {n vs ts l vs1 tl r vs2 rest} : Follows cx cut n (.whole .unary) true vs ts (.ok (l, vs1, .starstar :: tl)) →
      Follows cx cut n (.whole .pow) true vs1 tl (.ok (r, vs2, rest)) → r.1 < 0 →
      Follows cx cut (n + 1) (.whole .pow) true vs ts (.error (vs2, "exponent less than 0"))
  | sign {n d vs t op tl a v vs1 rest} : signAt t = some op →
      Follows cx cut n (.whole .unary) d vs tl (.ok (a, vs1, rest)) → op.Answers 0 a (.ok v) →
      Follows cx cut (n + 1) (.whole .unary) d vs (t :: tl) (.ok (v, vs1, rest))
  | signFails {n d vs t op tl e} : signAt t = some op → Follows cx cut n (.whole .unary) d vs tl (.error e) →
      Follows cx cut (n + 1) (.whole .unary) d vs (t :: tl) (.error e)
  | noSign {n d vs ts out} : heads (fun t => (signAt t).isSome) ts = false → Follows cx cut n (.whole .primary) d vs ts out →
      Follows cx cut (n + 1) (.whole .unary) d vs ts out
  | group {n d vs tl v vs1 rest} : Follows cx cut n (.whole .comma) d vs tl (.ok (v, vs1, .rparen :: rest)) →
      Follows cx cut (n + 1) (.whole .primary) d vs (.lparen :: tl) (ends cx d v vs1 rest)
  | groupFails {n d vs tl e} : Follows cx cut n (.whole .comma) d vs tl (.error e) →
      Follows cx cut (n + 1) (.whole .primary) d vs (.lparen :: tl) (.error e)
  | groupOpen {n d vs tl v vs1 rest} : Follows cx cut n (.whole .comma) d vs tl (.ok (v, vs1, rest)) → heads isClose rest = false →
      Follows cx cut (n + 1) (.whole .primary) d vs (.lparen :: tl) (.error (vs1, "unmatched '(' in arithmetic expression"))
  | leaf {n d vs ts out} : heads isOpen ts = false → leaf cx d vs ts = out → Follows cx cut (n + 1) (.whole .primary) d vs ts out

abbrev Follows.Of (cx : Ctx) (n : Nat) (p : Place) (d : Bool) (vs : AState) (ts : List Tok) := {out : Res // Follows cx True n p d vs ts out}

@[inline] def onward (left : Res) (k : Num × AState × List Tok → Res) : Res :=
  match left with
  | .ok (_, _, []) | .error _ => left
  | .ok p => k p

theorem Follows.firstOn {cx : Ctx} {cut : Prop} {n : Nat} {L : Level} {d : Bool} {vs : AState} {ts : List Tok} {left : Res}
    {k : Num × AState × List Tok → Res} (hL : L.leftToRight = true) (h : Follows cx cut n (.whole L.tighter) d vs ts left)
    (hk : ∀ l vs1 rest, Follows cx cut n (.after L l) d vs1 rest (k (l, vs1, rest))) :
    Follows cx cut (n + 1) (.whole L) d vs ts (onward left k) := by
  match left, h with
  | .error _, h => exact .firstFails hL h
  | .ok (l, vs1, t :: rest), h => exact .first hL h (hk l vs1 (t :: rest))
  | .ok (l, vs1, []), h =>
    cases n with
    | zero => cases h
    | succ => exact .first hL h (.done rfl)

theorem Follows.stepThen {cx : Ctx} {cut : Prop} {n : Nat} {L : Level} {d : Bool} {vs : AState} {t : Tok} {tl : List Tok} {l : Num} {right : Res}
    {k : Num × AState × List Tok → Res} {op : BinOp} (hop : opAt L t = some op)
    (h : Follows cx cut n (.whole L.tighter) (rightRuns t d l) vs tl right)
    (hk : ∀ r vs2 tl2, (∃ v, (d = true → op.Answers l r (.ok v)) ∧ Follows cx cut n (.after L v) d vs2 tl2 (k (r, vs2, tl2))) ∨
      (d = true ∧ ∃ e, op.Answers l r (.error e) ∧ k (r, vs2, tl2) = .error (vs2, e))) :
    Follows cx cut (n + 1) (.after L l) d vs (t :: tl) (right >>= k) := by
  match right, h with
  | .error _, h => exact .stepFails hop h
  | .ok (r, vs2, tl2), h =>
    rcases hk r vs2 tl2 with ⟨v, hv, ht⟩ | ⟨rfl, e, he, hr⟩
    · exact .step hop h hv ht
    · show Follows _ _ _ _ _ _ _ (k (r, vs2, tl2))
      rw [hr]
      exact .stepRefused hop h he

theorem Follows.signThen {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {t : Tok} {tl : List Tok} {right : Res}
    {f : Num → Num} {op : BinOp} (hop : signAt t = some op) (h : Follows cx cut n (.whole .unary) d vs tl right)
    (hf : ∀ a, op.Answers 0 a (.ok (f a))) :
    Follows cx cut (n + 1) (.whole .unary) d vs (t :: tl) (right >>= fun p => .ok (f p.1, p.2.1, p.2.2)) := by
  match right, h with
  | .error _, h => exact .signFails hop h
  | .ok (a, vs1, rest), h => exact .sign hop h (hf a)

theorem plus_keeps (a : Num) : Gives .add (0 : Num) a a :=
  ⟨a.2, by show a.1 % _ = (0 + a.1) % _; rw [Int.zero_add]⟩

theorem minus_from_zero (a : Num) : Gives .sub (0 : Num) a (wrap (-a)).1 := by
  show Wraps (0 - a.1) _
  rw [Int.zero_sub]
  exact (wrap _).2

theorem Follows.assignThen {cx : Ctx} {cut : Prop} {n : Nat} {vs : AState} {t op : Tok} {tl : List Tok} {right : AState → Res}
    {compute : Num → Num → Except String Num} (h : assigns (t :: op :: tl) = true)
    (hr : ∀ vs0, Follows cx cut n (.whole .assign) true vs0 tl (right vs0))
    (hs : ∀ cur r o, assignAt op = some o → o.Answers cur r (compute cur r)) :
    Follows cx cut (n + 1) (.whole .assign) true vs (t :: op :: tl) (do
      let (place, cur, vs0) ← target cx vs op t
      let (r, vs1, rest) ← right vs0
      match compute cur r with
      | .error e => .error (vs1, e)
      | .ok v =>
        let vs2 ← storeAt cx vs1 place v t
        .ok (v, vs2, rest)) := by
  have h' := h
  rw [assigns, isAssignOp_eq, Bool.and_eq_true, Option.isSome_iff_exists] at h'
  obtain ⟨ht, o, ho⟩ := h'
  rcases e : target cx vs op t with _ | ⟨place, cur, vs0⟩
  · exact .targetFails h e
  · have hr := hr vs0
    simp only [bind, Except.bind]
    revert hr
    rcases right vs0 with _ | ⟨r, vs1, rest⟩ <;> intro hr
    · exact .assignFails h e hr
    · have hs := hs cur r o ho
      simp only
      revert hs
      rcases compute cur r with _ | v <;> intro hs
      · exact .assignRefused ht ho e hr hs
      · simp only
        rcases es : storeAt cx vs1 place v t with _ | vs2
        · exact .storeFails ht ho e hr hs es
        · exact .assign ht ho e hr hs es

theorem Follows.skipThen {cx : Ctx} {cut : Prop} {n : Nat} {vs : AState} {t op : Tok} {tl : List Tok} {right : Res}
    (h : assigns (t :: op :: tl) = true) (hr : Follows cx cut n (.whole .assign) false vs tl right) :
    Follows cx cut (n + 1) (.whole .assign) false vs (t :: op :: tl) (do
      let (_, vs1, rest) ← right
      .ok (0, vs1, rest)) := by
  match right, hr with
  | .error _, hr => exact .assignSkippedFails h hr
  | .ok _, hr => exact .assignSkipped h hr

theorem heads_false {p : Tok → Bool} {ts : List Tok} (h : ∀ t tl, ts = t :: tl → p t = false) : heads p ts = false := by
  cases ts with
  | nil => rfl
  | cons t tl => exact h t tl rfl

macro "no_head" : tactic =>
  `(tactic| (refine heads_false fun t tl e => ?_; cases t <;> first | rfl | (exfalso; solve_by_elim)))

theorem Follows.condThen {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {ts : List Tok} {c : Res} {a b : Num → AState → List Tok → Res}
    (hc : Follows cx cut n (.whole .or) d vs ts c)
    (ha : ∀ c vs1 tl, Follows cx cut n (.whole .comma) (d && c.1 != 0) vs1 tl (a c vs1 tl))
    (hb : ∀ c vs2 tl, Follows cx cut n (.whole .cond) (d && c.1 == 0) vs2 tl (b c vs2 tl)) :
    Follows cx cut (n + 1) (.whole .cond) d vs ts (do
      let (c, vs1, rest) ← c
      match rest with
      | .question :: tl =>
        let (tv, vs2, rest2) ← a c vs1 tl
        match rest2 with
        | .colon :: tl2 =>
          let (fv, vs3, rest3) ← b c vs2 tl2
          .ok (if c.1 != 0 then tv else fv, vs3, rest3)
        | _ => .error (vs2, "expected ':' in ternary expression")
      | _ => .ok (c, vs1, rest)) := by
  match c, hc with
  | .error _, hc => exact .condFails hc
  | .ok (c, vs1, rest), hc =>
    simp only [bind, Except.bind]
    split
    · next tl =>
      have ha := ha c vs1 tl
      revert ha
      rcases a c vs1 tl with _ | ⟨tv, vs2, rest2⟩ <;> intro ha
      · exact .thenFails hc ha
      · simp only
        split
        · next tl2 =>
          have hb := hb c vs2 tl2
          revert hb
          rcases b c vs2 tl2 with _ | ⟨fv, vs3, rest3⟩ <;> intro hb
          · exact .elseFails hc ha hb
          · exact .cond hc ha hb
        · exact .noColon hc ha (by no_head)
    · exact .noCond hc (by no_head)

theorem Follows.powerThen {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {ts : List Tok} {left : Res} {right : AState → List Tok → Res}
    (hl : Follows cx cut n (.whole .unary) d vs ts left) (hr : ∀ vs1 tl, Follows cx cut n (.whole .pow) d vs1 tl (right vs1 tl)) :
    Follows cx cut (n + 1) (.whole .pow) d vs ts (do
      let (l, vs1, rest) ← left
      match rest with
      | .starstar :: tl =>
        let (r, vs2, rest2) ← right vs1 tl
        if !d then .ok (0, vs2, rest2)
        else if r.1 < 0 then .error (vs2, "exponent less than 0")
        else .ok (apow l r, vs2, rest2)
      | _ => .ok (l, vs1, rest)) := by
  match left, hl with
  | .error _, hl => exact .baseFails hl
  | .ok (l, vs1, rest), hl =>
    simp only [bind, Except.bind]
    split
    · next tl =>
      have hr := hr vs1 tl
      revert hr
      rcases right vs1 tl with _ | ⟨r, vs2, rest2⟩ <;> intro hr
      · exact .exponentFails hl hr
      · cases d with
        | false => exact .power hl hr (by simp)
        | true =>
          by_cases hn : r.1 < 0
          · simpa [hn] using .exponentNegative hl hr hn
          · simpa [hn] using .power hl hr fun _ => ⟨Int.not_lt.mp hn, rfl⟩
    · exact .noPower hl (by no_head)

theorem Follows.plusThen {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {tl : List Tok} {right : Res}
    (h : Follows cx cut n (.whole .unary) d vs tl right) : Follows cx cut (n + 1) (.whole .unary) d vs (.plus :: tl) right := by
  match right, h with
  | .error _, h => exact .signFails rfl h
  | .ok (a, _, _), h => exact .sign rfl h (plus_keeps a)

theorem Follows.groupThen {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {tl : List Tok} {inner : Res}
    (h : Follows cx cut n (.whole .comma) d vs tl inner) :
    Follows cx cut (n + 1) (.whole .primary) d vs (.lparen :: tl) (do
      let (v, vs1, rest) ← inner
      match rest with
      | .rparen :: tl2 => ends cx d v vs1 tl2
      | _ => .error (vs1, "unmatched '(' in arithmetic expression")) := by
  match inner, h with
  | .error _, h => exact .groupFails h
  | .ok (v, vs1, rest), h =>
    simp only [bind, Except.bind]
    split
    · exact .group h
    · exact .groupOpen h (by no_head)

theorem Follows.divides {cx : Ctx} {cut : Prop} {n : Nat} {d : Bool} {vs : AState} {ts : List Tok} {l r : Num} {op : Op}
    {after : Num → Res} (f : (h : r.1 ≠ 0) → {v : Num // Gives op l r v})
    (hz : r.1 = 0 → Refuses op r) (ht : ∀ v, Follows cx cut n (.after .mul v) d vs ts (after v)) :
    (∃ v, (d = true → (BinOp.rule op).Answers l r (.ok v)) ∧ Follows cx cut n (.after .mul v) d vs ts
      (if d then if h : r.1 = 0 then .error (vs, "division by zero") else after (f h).1 else after 0)) ∨
    (d = true ∧ ∃ e, (BinOp.rule op).Answers l r (.error e) ∧
      (if d then if h : r.1 = 0 then .error (vs, "division by zero") else after (f h).1 else after 0) = .error (vs, e)) := by
  cases d with
  | false => exact .inl ⟨0, by simp, ht 0⟩
  | true =>
    by_cases h : r.1 = 0
    · exact .inr ⟨rfl, _, ⟨hz h, rfl⟩, by simp [h]⟩
    · exact .inl ⟨(f h).1, fun _ => (f h).2, by simpa [h] using ht _⟩

mutual
def pCommaF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .comma) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pAssignF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pCommaT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pAssignF cx f doEval vars ts).2 fun l vs1 rest => (pCommaT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pCommaT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .comma l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .comma :: tl => do
      let (rhs, vs2, tl2) ← (pAssignF cx f doEval vs tl).1
      (pCommaT cx f doEval rhs vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pAssignF cx f doEval vs _).2 fun r _ _ => .inl ⟨r, fun _ => rfl, (pCommaT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pAssignF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .assign) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, t :: op :: tl =>
    if h : (isTarget t && isAssignOp op) = true then
      match doEval with
      | true =>
        ⟨do
          let (place, cur, vars0) ← target cx vars op t
          let (rhs, vars1, rest) ← (pAssignF cx f true vars0 tl).1
          match (applyAssignOp op cur rhs).1 with
          | .error e => .error (vars1, e)
          | .ok nv =>
            let vars2 ← storeAt cx vars1 place nv t
            .ok (nv, vars2, rest),
        .assignThen h (fun vs0 => (pAssignF cx f true vs0 tl).2) fun cur r => (applyAssignOp op cur r).2⟩
      | false =>
        ⟨do
          let (_, vars1, rest) ← (pAssignF cx f false vars tl).1
          .ok (0, vars1, rest),
        .skipThen h (pAssignF cx f false vars tl).2⟩
    else ⟨(pTernaryF cx f doEval vars (t :: op :: tl)).1, .noAssign (Bool.eq_false_iff.mpr h) (pTernaryF cx f doEval vars _).2⟩
  | f + 1, doEval, vars, [t] => ⟨(pTernaryF cx f doEval vars [t]).1, .noAssign rfl (pTernaryF cx f doEval vars [t]).2⟩
  | f + 1, doEval, vars, [] => ⟨(pTernaryF cx f doEval vars []).1, .noAssign rfl (pTernaryF cx f doEval vars []).2⟩
termination_by structural n => n

def pTernaryF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .cond) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨do
      let (c, vars1, rest) ← (pOrF cx f doEval vars ts).1
      match rest with
      | .question :: tl =>
        let (tv, vars2, rest2) ← (pCommaF cx f (doEval && c.1 != 0) vars1 tl).1
        match rest2 with
        | .colon :: tl2 =>
          let (fv, vars3, rest3) ← (pTernaryF cx f (doEval && c.1 == 0) vars2 tl2).1
          .ok (if c.1 != 0 then tv else fv, vars3, rest3)
        | _ => .error (vars2, "expected ':' in ternary expression")
      | _ => .ok (c, vars1, rest),
    .condThen (pOrF cx f doEval vars ts).2 (fun c vs1 tl => (pCommaF cx f (doEval && c.1 != 0) vs1 tl).2)
      fun c vs2 tl => (pTernaryF cx f (doEval && c.1 == 0) vs2 tl).2⟩
termination_by structural n => n

def pOrF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .or) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pAndF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pOrT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pAndF cx f doEval vars ts).2 fun l vs1 rest => (pOrT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pOrT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .or l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .orOr :: tl => do
      let (rhs, vs2, tl2) ← (pAndF cx f (doEval && lhs.1 == 0) vs tl).1
      (pOrT cx f doEval (boolInt (lhs.1 != 0 || rhs.1 != 0)) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pAndF cx f (doEval && lhs.1 == 0) vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 != 0 || r.1 != 0), fun _ => rfl, (pOrT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pAndF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .and) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pBitOrF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pAndT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pBitOrF cx f doEval vars ts).2 fun l vs1 rest => (pAndT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pAndT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .and l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .andAnd :: tl => do
      let (rhs, vs2, tl2) ← (pBitOrF cx f (doEval && lhs.1 != 0) vs tl).1
      (pAndT cx f doEval (boolInt (lhs.1 != 0 && rhs.1 != 0)) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pBitOrF cx f (doEval && lhs.1 != 0) vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 != 0 && r.1 != 0), fun _ => rfl, (pAndT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pBitOrF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .bitOr) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pBitXorF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pBitOrT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pBitXorF cx f doEval vars ts).2 fun l vs1 rest => (pBitOrT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pBitOrT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .bitOr l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .pipe :: tl => do
      let (rhs, vs2, tl2) ← (pBitXorF cx f doEval vs tl).1
      (pBitOrT cx f doEval (bor lhs rhs) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pBitXorF cx f doEval vs _).2 fun r _ _ => .inl ⟨bor lhs r, fun _ => rfl, (pBitOrT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pBitXorF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .bitXor) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pBitAndF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pBitXorT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pBitAndF cx f doEval vars ts).2 fun l vs1 rest => (pBitXorT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pBitXorT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .bitXor l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .caret :: tl => do
      let (rhs, vs2, tl2) ← (pBitAndF cx f doEval vs tl).1
      (pBitXorT cx f doEval (bxor lhs rhs) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pBitAndF cx f doEval vs _).2 fun r _ _ => .inl ⟨bxor lhs r, fun _ => rfl, (pBitXorT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pBitAndF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .bitAnd) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pEqF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pBitAndT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pEqF cx f doEval vars ts).2 fun l vs1 rest => (pBitAndT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pBitAndT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .bitAnd l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .amp :: tl => do
      let (rhs, vs2, tl2) ← (pEqF cx f doEval vs tl).1
      (pBitAndT cx f doEval (band lhs rhs) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pEqF cx f doEval vs _).2 fun r _ _ => .inl ⟨band lhs r, fun _ => rfl, (pBitAndT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pEqF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .eq) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pRelF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pEqT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pRelF cx f doEval vars ts).2 fun l vs1 rest => (pEqT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pEqT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .eq l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .eqEq :: tl => do
      let (rhs, vs2, tl2) ← (pRelF cx f doEval vs tl).1
      (pEqT cx f doEval (boolInt (lhs.1 == rhs.1)) vs2 tl2).1
    | .neq :: tl => do
      let (rhs, vs2, tl2) ← (pRelF cx f doEval vs tl).1
      (pEqT cx f doEval (boolInt (lhs.1 != rhs.1)) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pRelF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 == r.1), fun _ => rfl, (pEqT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pRelF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 != r.1), fun _ => rfl, (pEqT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pRelF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .rel) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pShiftF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pRelT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pShiftF cx f doEval vars ts).2 fun l vs1 rest => (pRelT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pRelT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .rel l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .lt :: tl => do
      let (rhs, vs2, tl2) ← (pShiftF cx f doEval vs tl).1
      (pRelT cx f doEval (boolInt (lhs.1 < rhs.1)) vs2 tl2).1
    | .le :: tl => do
      let (rhs, vs2, tl2) ← (pShiftF cx f doEval vs tl).1
      (pRelT cx f doEval (boolInt (lhs.1 ≤ rhs.1)) vs2 tl2).1
    | .gt :: tl => do
      let (rhs, vs2, tl2) ← (pShiftF cx f doEval vs tl).1
      (pRelT cx f doEval (boolInt (lhs.1 > rhs.1)) vs2 tl2).1
    | .ge :: tl => do
      let (rhs, vs2, tl2) ← (pShiftF cx f doEval vs tl).1
      (pRelT cx f doEval (boolInt (lhs.1 ≥ rhs.1)) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pShiftF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 < r.1), fun _ => rfl, (pRelT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pShiftF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 ≤ r.1), fun _ => rfl, (pRelT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pShiftF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 > r.1), fun _ => rfl, (pRelT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pShiftF cx f doEval vs _).2 fun r _ _ => .inl ⟨boolInt (lhs.1 ≥ r.1), fun _ => rfl, (pRelT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pShiftF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .shift) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pAddF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pShiftT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pAddF cx f doEval vars ts).2 fun l vs1 rest => (pShiftT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pShiftT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .shift l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .shl :: tl => do
      let (rhs, vs2, tl2) ← (pAddF cx f doEval vs tl).1
      (pShiftT cx f doEval (bshl lhs rhs) vs2 tl2).1
    | .shr :: tl => do
      let (rhs, vs2, tl2) ← (pAddF cx f doEval vs tl).1
      (pShiftT cx f doEval (bshr lhs rhs) vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pAddF cx f doEval vs _).2 fun r _ _ => .inl ⟨bshl lhs r, fun _ => rfl, (pShiftT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pAddF cx f doEval vs _).2 fun r _ _ => .inl ⟨bshr lhs r, fun _ => rfl, (pShiftT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pAddF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .add) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pMulF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pAddT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pMulF cx f doEval vars ts).2 fun l vs1 rest => (pAddT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pAddT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .add l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .plus :: tl => do
      let (rhs, vs2, tl2) ← (pMulF cx f doEval vs tl).1
      (pAddT cx f doEval (wrap (lhs + rhs)).1 vs2 tl2).1
    | .minus :: tl => do
      let (rhs, vs2, tl2) ← (pMulF cx f doEval vs tl).1
      (pAddT cx f doEval (wrap (lhs - rhs)).1 vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pMulF cx f doEval vs _).2 fun _ _ _ => .inl ⟨_, fun _ => (wrap _).2, (pAddT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pMulF cx f doEval vs _).2 fun _ _ _ => .inl ⟨_, fun _ => (wrap _).2, (pAddT cx f doEval _ _ _).2⟩
      · exact .done (by no_head)⟩
termination_by structural n => n

def pMulF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .mul) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨onward (pPowF cx f doEval vars ts).1 fun (lhs, vars1, rest) => (pMulT cx f doEval lhs vars1 rest).1,
    .firstOn rfl (pPowF cx f doEval vars ts).2 fun l vs1 rest => (pMulT cx f doEval l vs1 rest).2⟩
termination_by structural n => n

def pMulT (cx : Ctx) : (n : Nat) → (d : Bool) → (l : Num) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.after .mul l) d vs ts
  | 0, _, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, lhs, vs, toks =>
    ⟨match toks with
    | .star :: tl => do
      let (rhs, vs2, tl2) ← (pPowF cx f doEval vs tl).1
      (pMulT cx f doEval (wrap (lhs * rhs)).1 vs2 tl2).1
    | .slash :: tl => do
      let (rhs, vs2, tl2) ← (pPowF cx f doEval vs tl).1
      if doEval then
        if h : rhs.1 = 0 then .error (vs2, "division by zero")
        else (pMulT cx f doEval (adiv lhs rhs h).1 vs2 tl2).1
      else (pMulT cx f doEval 0 vs2 tl2).1
    | .mod :: tl => do
      let (rhs, vs2, tl2) ← (pPowF cx f doEval vs tl).1
      if doEval then
        if h : rhs.1 = 0 then .error (vs2, "division by zero")
        else (pMulT cx f doEval (amod lhs rhs h).1 vs2 tl2).1
      else (pMulT cx f doEval 0 vs2 tl2).1
    | _ => .ok (lhs, vs, toks),
    by
      split
      · exact .stepThen rfl (pPowF cx f doEval vs _).2 fun _ _ _ => .inl ⟨_, fun _ => (wrap _).2, (pMulT cx f doEval _ _ _).2⟩
      · exact .stepThen rfl (pPowF cx f doEval vs _).2 fun r vs2 tl2 =>
          Follows.divides (op := .div) (after := fun v => (pMulT cx f doEval v vs2 tl2).1) (adiv lhs r) (fun h => h)
            fun v => (pMulT cx f doEval v vs2 tl2).2
      · exact .stepThen rfl (pPowF cx f doEval vs _).2 fun r vs2 tl2 =>
          Follows.divides (op := .mod) (after := fun v => (pMulT cx f doEval v vs2 tl2).1) (amod lhs r) (fun h => h)
            fun v => (pMulT cx f doEval v vs2 tl2).2
      · exact .done (by no_head)⟩
termination_by structural n => n

def pPowF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .pow) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨do
      let (lhs, vars1, rest) ← (pUnaryF cx f doEval vars ts).1
      match rest with
      | .starstar :: tl =>
        let (rhs, vars2, rest2) ← (pPowF cx f doEval vars1 tl).1
        if !doEval then .ok (0, vars2, rest2)
        else if rhs.1 < 0 then .error (vars2, "exponent less than 0")
        else .ok (apow lhs rhs, vars2, rest2)
      | _ => .ok (lhs, vars1, rest),
    .powerThen (pUnaryF cx f doEval vars ts).2 fun vs1 tl => (pPowF cx f doEval vs1 tl).2⟩
termination_by structural n => n

def pUnaryF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .unary) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨match ts with
    | .plus :: tl => (pUnaryF cx f doEval vars tl).1
    | .minus :: tl => do
      let (v, vs, rest) ← (pUnaryF cx f doEval vars tl).1
      .ok ((wrap (-v)).1, vs, rest)
    | .bang :: tl => do
      let (v, vs, rest) ← (pUnaryF cx f doEval vars tl).1
      .ok (boolInt (v.1 == 0), vs, rest)
    | .tilde :: tl => do
      let (v, vs, rest) ← (pUnaryF cx f doEval vars tl).1
      .ok (bnot v, vs, rest)
    | _ => (pPrimaryF cx f doEval vars ts).1,
    by
      split
      · exact .plusThen (pUnaryF cx f doEval vars _).2
      · exact .signThen (f := fun v => (wrap (-v.1)).1) rfl (pUnaryF cx f doEval vars _).2 minus_from_zero
      · exact .signThen (f := fun v => boolInt (v.1 == 0)) rfl (pUnaryF cx f doEval vars _).2 fun _ => rfl
      · exact .signThen (f := bnot) rfl (pUnaryF cx f doEval vars _).2 fun _ => rfl
      · exact .noSign (by no_head) (pPrimaryF cx f doEval vars ts).2⟩
termination_by structural n => n

def pPrimaryF (cx : Ctx) : (n : Nat) → (d : Bool) → (vs : AState) → (ts : List Tok) → Follows.Of cx n (.whole .primary) d vs ts
  | 0, _, _, _ => ⟨_, .tooLong trivial⟩
  | f + 1, doEval, vars, ts =>
    ⟨match ts with
    | .lparen :: tl => do
      let (v, vs, rest) ← (pCommaF cx f doEval vars tl).1
      match rest with
      | .rparen :: tl2 => ends cx doEval v vs tl2
      | _ => .error (vs, "unmatched '(' in arithmetic expression")
    | _ => leaf cx doEval vars ts,
    by
      split
      · exact .groupThen (pCommaF cx f doEval vars _).2
      · exact .leaf (by no_head) rfl⟩
termination_by structural n => n
end

def arithFuel (ts : List Tok) : Nat := 32 * ts.length + 64

def Level.rank : Level → Nat
  | .comma => 16 | .assign => 15 | .cond => 14 | .or => 13 | .and => 12 | .bitOr => 11 | .bitXor => 10 | .bitAnd => 9
  | .eq => 8 | .rel => 7 | .shift => 6 | .add => 5 | .mul => 4 | .pow => 3 | .unary => 2 | .primary => 1

def Place.rank : Place → Nat
  | .whole L => L.rank
  | .after _ _ => 1

def Place.reads : Place → Nat
  | .whole _ => 1
  | .after _ _ => 0

theorem Level.rank_le (L : Level) : 1 ≤ L.rank ∧ L.rank ≤ 16 := by cases L <;> decide

theorem Level.tighter_rank {L : Level} (h : L.leftToRight = true) : L.tighter.rank < L.rank := by
  cases L <;> first | decide | cases h

theorem ends_rest {cx : Ctx} {d : Bool} {v w : Num} {vs vs1 : AState} {ts rest : List Tok}
    (h : ends cx d v vs ts = .ok (w, vs1, rest)) : rest = ts := by
  unfold ends at h
  split at h <;> cases h
  rfl

theorem pick_rest {cx : Ctx} {d : Bool} {w : Num} {vs vs1 : AState} {ts rest : List Tok} {r : Except Fail (Num × AState)}
    (h : leaf.pick cx d vs ts r = .ok (w, vs1, rest)) : rest = ts := by
  unfold leaf.pick at h
  split at h
  · rcases r with _ | ⟨_, _⟩
    · cases h
    · exact ends_rest h
  · exact ends_rest h

theorem bumped_rest {cx : Ctx} {d : Bool} {w : Num} {vs vs1 : AState} {ts rest : List Tok} {r : Except Fail (Num × AState)}
    (h : leaf.bumped cx d vs ts r = .ok (w, vs1, rest)) : rest = ts := by
  unfold leaf.bumped at h
  split at h
  · split at h
    · rcases r with _ | ⟨_, _⟩ <;> cases h
    · cases h
  · split at h
    · rcases r with _ | ⟨_, _⟩ <;> cases h
    · cases h
  · exact pick_rest h

theorem leaf_reads {cx : Ctx} {d : Bool} {vs vs1 : AState} {ts rest : List Tok} {v : Num}
    (h : leaf cx d vs ts = .ok (v, vs1, rest)) : rest.length + 1 ≤ ts.length := by
  unfold leaf at h
  split at h <;> first
    | cases h; done
    | (have e := ends_rest h; subst e; simp)
    | (have e := pick_rest h; subst e; simp only [List.length_cons]; omega)
    | (have e := bumped_rest h; subst e; simp only [List.length_cons]; omega)

theorem Follows.reads {cx : Ctx} {cut : Prop} {n : Nat} {p : Place} {d : Bool} {vs : AState} {ts : List Tok} {out : Res}
    (h : Follows cx cut n p d vs ts out) : ∀ {v vs1 rest}, out = .ok (v, vs1, rest) → rest.length + p.reads ≤ ts.length := by
  induction h with
  | first _ _ _ ih1 ih2 =>
    intro _ _ _ e
    have := ih1 rfl
    have := ih2 e
    simp only [Place.reads] at *
    omega
  | step _ _ _ _ ih1 ih2 =>
    intro _ _ _ e
    have := ih1 rfl
    have := ih2 e
    simp only [Place.reads, List.length_cons] at *
    omega
  | cond _ _ _ ih1 ih2 ih3 =>
    intro _ _ _ e
    cases e
    have := ih1 rfl
    have := ih2 rfl
    have := ih3 rfl
    simp only [Place.reads, List.length_cons] at *
    omega
  | power _ _ _ ih1 ih2 =>
    intro _ _ _ e
    cases e
    have := ih1 rfl
    have := ih2 rfl
    simp only [Place.reads, List.length_cons] at *
    omega
  | group _ ih =>
    intro _ _ _ e
    obtain rfl := ends_rest e
    have := ih rfl
    simp only [Place.reads, List.length_cons] at *
    omega
  | leaf _ he =>
    intro _ _ _ e
    exact leaf_reads (he.trans e)
  | done => intro _ _ _ e; cases e; exact Nat.le_refl _
  | noAssign _ _ ih | noSign _ _ ih => exact ih
  | noCond _ _ ih | noPower _ _ ih => exact ih
  | assign _ _ _ _ _ _ ih | assignSkipped _ _ ih | sign _ _ _ ih =>
    intro _ _ _ e
    cases e
    have := ih rfl
    simp only [Place.reads, List.length_cons] at *
    omega
  | _ => intro _ _ _ e; cases e

macro "in_budget" : tactic =>
  `(tactic| (simp only [Place.rank, Place.reads, Level.rank, List.length_cons] at *; omega))

theorem Follows.never_cut {cx : Ctx} {cut : Prop} {n : Nat} {p : Place} {d : Bool} {vs : AState} {ts : List Tok} {out : Res}
    (h : Follows cx cut n p d vs ts out) : 32 * ts.length + p.rank ≤ n → Follows cx False n p d vs ts out := by
  induction h with
  | @tooLong p =>
    intro hn
    cases p with
    | whole L => have := L.rank_le; in_budget
    | after => in_budget
  | first hL h1 _ ih1 ih2 =>
    intro hn
    have := Level.tighter_rank hL
    have := h1.reads rfl
    exact .first hL (ih1 (by in_budget)) (ih2 (by in_budget))
  | firstFails hL _ ih =>
    intro hn
    have := Level.tighter_rank hL
    exact .firstFails hL (ih (by in_budget))
  | done hn => intro; exact .done hn
  | @step _ L _ _ _ _ _ _ _ _ _ _ _ hop h1 hv _ ih1 ih2 =>
    intro hn
    have := L.tighter.rank_le
    have := h1.reads rfl
    exact .step hop (ih1 (by in_budget)) hv (ih2 (by in_budget))
  | @stepFails _ L _ _ _ _ _ _ _ hop _ ih =>
    intro hn
    have := L.tighter.rank_le
    exact .stepFails hop (ih (by in_budget))
  | @stepRefused _ L _ _ _ _ _ _ _ _ _ hop _ he ih =>
    intro hn
    have := L.tighter.rank_le
    exact .stepRefused hop (ih (by in_budget)) he
  | assign ht ho hg _ hv hp ih => intro hn; exact .assign ht ho hg (ih (by in_budget)) hv hp
  | storeFails ht ho hg _ hv hp ih => intro hn; exact .storeFails ht ho hg (ih (by in_budget)) hv hp
  | assignRefused ht ho hg _ he ih => intro hn; exact .assignRefused ht ho hg (ih (by in_budget)) he
  | assignSkipped ha _ ih => intro hn; exact .assignSkipped ha (ih (by in_budget))
  | assignSkippedFails ha _ ih => intro hn; exact .assignSkippedFails ha (ih (by in_budget))
  | targetFails ha hg => intro; exact .targetFails ha hg
  | assignFails ha hg _ ih => intro hn; exact .assignFails ha hg (ih (by in_budget))
  | noAssign ha _ ih => intro hn; exact .noAssign ha (ih (by in_budget))
  | noCond _ hr ih => intro hn; exact .noCond (ih (by in_budget)) hr
  | cond h1 h2 _ ih1 ih2 ih3 =>
    intro hn
    have := h1.reads rfl
    have := h2.reads rfl
    exact .cond (ih1 (by in_budget)) (ih2 (by in_budget)) (ih3 (by in_budget))
  | condFails _ ih => intro hn; exact .condFails (ih (by in_budget))
  | thenFails h1 _ ih1 ih2 =>
    intro hn
    have := h1.reads rfl
    exact .thenFails (ih1 (by in_budget)) (ih2 (by in_budget))
  | noColon h1 _ hr ih1 ih2 =>
    intro hn
    have := h1.reads rfl
    exact .noColon (ih1 (by in_budget)) (ih2 (by in_budget)) hr
  | elseFails h1 h2 _ ih1 ih2 ih3 =>
    intro hn
    have := h1.reads rfl
    have := h2.reads rfl
    exact .elseFails (ih1 (by in_budget)) (ih2 (by in_budget)) (ih3 (by in_budget))
  | noPower _ hr ih => intro hn; exact .noPower (ih (by in_budget)) hr
  | power h1 _ hv ih1 ih2 =>
    intro hn
    have := h1.reads rfl
    exact .power (ih1 (by in_budget)) (ih2 (by in_budget)) hv
  | baseFails _ ih => intro hn; exact .baseFails (ih (by in_budget))
  | exponentFails h1 _ ih1 ih2 =>
    intro hn
    have := h1.reads rfl
    exact .exponentFails (ih1 (by in_budget)) (ih2 (by in_budget))
  | exponentNegative h1 _ hr ih1 ih2 =>
    intro hn
    have := h1.reads rfl
    exact .exponentNegative (ih1 (by in_budget)) (ih2 (by in_budget)) hr
  | sign hop _ hv ih => intro hn; exact .sign hop (ih (by in_budget)) hv
  | signFails hop _ ih => intro hn; exact .signFails hop (ih (by in_budget))
  | noSign hr _ ih => intro hn; exact .noSign hr (ih (by in_budget))
  | group _ ih => intro hn; exact .group (ih (by in_budget))
  | groupFails _ ih => intro hn; exact .groupFails (ih (by in_budget))
  | groupOpen _ hr ih => intro hn; exact .groupOpen (ih (by in_budget)) hr
  | leaf hr he => intro; exact .leaf hr he

def Means (cx : Ctx) (doEval : Bool) (vars : AState) (ts : List Tok) (out : Res) : Prop :=
  ∃ n, Follows cx False n (.whole .comma) doEval vars ts out

def pCommaIn (cx : Ctx) (doEval : Bool) (vars : AState) (ts : List Tok) : {out : Res // Means cx doEval vars ts out} :=
  let r := pCommaF cx (arithFuel ts) doEval vars ts
  ⟨r.1, _, r.2.never_cut (by simp only [arithFuel, Place.rank, Level.rank]; omega)⟩

def pComma (doEval : Bool) (vars : AState) (ts : List Tok) : Res :=
  (pCommaIn {} doEval vars ts).1

theorem pCommaF_zero (cx : Ctx) (d : Bool) (vars : AState) (ts : List Tok) :
    (pCommaF cx 0 d vars ts).1 = .error (vars, tooComplex) := rfl

local notation "#" n:max => Tok.num ⟨n, by decide⟩

theorem pComma_mul_over_add :
    pComma true [] [#1, .plus, #2, .star, #3] = .ok (⟨7, by decide⟩, [], []) := rfl

theorem pComma_parens :
    pComma true [] [.lparen, #1, .plus, #2, .rparen, .star, #3] = .ok (⟨9, by decide⟩, [], []) := rfl

theorem pComma_and_short_circuit :
    pComma true [] [#0, .andAnd, .lparen, .ident "x", .eq, #5, .rparen] = .ok (⟨0, by decide⟩, [], []) := rfl

theorem pComma_or_short_circuit :
    pComma true [] [#1, .orOr, .lparen, .ident "x", .eq, #5, .rparen] = .ok (⟨1, by decide⟩, [], []) := rfl

def arithExitCode (v : Int) : Int :=
  if v == 0 then 1 else 0

theorem arithExitCode_zero : arithExitCode 0 = 1 := rfl

theorem arithExitCode_nonzero (v : Int) (h : v ≠ 0) : arithExitCode v = 0 := by
  unfold arithExitCode
  have hb : (v == 0) = false := beq_eq_false_iff_ne.mpr h
  simp [hb]

theorem pComma_div_zero :
    pComma true [] [#1, .slash, #0] = .error ([], "division by zero") := rfl

theorem pComma_div_zero_unevaluated :
    pComma true [] [#0, .andAnd, .lparen, #1, .slash, #0, .rparen] = .ok (⟨0, by decide⟩, [], []) := rfl

theorem pComma_div_truncates :
    pComma true [] [.minus, #7, .slash, #3] = .ok (⟨-2, by decide⟩, [], []) := rfl

theorem pComma_mod_truncates :
    pComma true [] [.minus, #7, .mod, #3] = .ok (⟨-1, by decide⟩, [], []) := rfl

theorem pComma_add_wraps :
    pComma true [] [#9223372036854775807, .plus, #1] = .ok (⟨-9223372036854775808, by decide⟩, [], []) := rfl

theorem pComma_min_div_minus_one :
    pComma true [] [#(-9223372036854775808), .slash, .minus, #1]
      = .ok (⟨-9223372036854775808, by decide⟩, [], []) := rfl

theorem pComma_min_mod_minus_one :
    pComma true [] [#(-9223372036854775808), .mod, .minus, #1] = .ok (⟨0, by decide⟩, [], []) := rfl

theorem pComma_unary_minus_before_power :
    pComma true [] [.minus, #5, .starstar, #2] = .ok (⟨25, by decide⟩, [], []) := rfl

def lexArith (raw : String) : List Tok :=
  let cs := raw.toList
  lexArithFuel (2 * cs.length + 1) cs []

inductive Evaluates (cx : Ctx) : Nat → String → AState → Except Fail (Num × AState) → Prop where
  | tooDeep {raw vars} : Evaluates cx 0 raw vars (.error (vars, "expression recursion level exceeded"))
  | empty {n raw vars} : lexArith raw = [] → Evaluates cx (n + 1) raw vars (.ok (0, vars))
  | value {n raw vars ts inner v after} : lexArith raw = ts → ts ≠ [] → (∀ raw vs, Evaluates cx n raw vs (inner raw vs)) →
      Means { cx with nested := inner } true vars ts (.ok (v, after, [])) →
      Evaluates cx (n + 1) raw vars (.ok (v, after))
  | leftOver {n raw vars ts inner v after t rest} : lexArith raw = ts → ts ≠ [] → (∀ raw vs, Evaluates cx n raw vs (inner raw vs)) →
      Means { cx with nested := inner } true vars ts (.ok (v, after, t :: rest)) →
      Evaluates cx (n + 1) raw vars (.error (after, "unexpected trailing token in arithmetic expression"))
  | fails {n raw vars ts inner e} : lexArith raw = ts → ts ≠ [] → (∀ raw vs, Evaluates cx n raw vs (inner raw vs)) →
      Means { cx with nested := inner } true vars ts (.error e) → Evaluates cx (n + 1) raw vars (.error e)

@[inline] def evalWith (cx : Ctx) (n : Nat) (inner : (raw : String) → (vs : AState) → {out : Except Fail (Num × AState) // Evaluates cx n raw vs out})
    (raw : String) (vars : AState) : {out : Except Fail (Num × AState) // Evaluates cx (n + 1) raw vars out} :=
  match hl : lexArith raw with
  | [] => ⟨.ok (0, vars), .empty hl⟩
  | t :: ts =>
    match pCommaIn { cx with nested := fun raw vs => (inner raw vs).1 } true vars (t :: ts) with
    | ⟨.error e, h⟩ => ⟨.error e, .fails hl (by simp) (fun raw vs => (inner raw vs).2) h⟩
    | ⟨.ok (v, after, []), h⟩ => ⟨.ok (v, after), .value hl (by simp) (fun raw vs => (inner raw vs).2) h⟩
    | ⟨.ok (_, after, _ :: _), h⟩ =>
      ⟨.error (after, "unexpected trailing token in arithmetic expression"), .leftOver hl (by simp) (fun raw vs => (inner raw vs).2) h⟩

def evalArithAt (cx : Ctx) : (n : Nat) → (raw : String) → (vars : AState) → {out : Except Fail (Num × AState) // Evaluates cx n raw vars out}
  | 0, _, _ => ⟨_, .tooDeep⟩
  | n + 1, raw, vars => evalWith cx n (evalArithAt cx n) raw vars

def evalArithIn (cx : Ctx) (raw : String) (vars : AState) : Except Fail (Int × AState) :=
  match (evalWith cx 1023 (evalArithAt cx 1023) raw vars).1 with
  | .ok (v, after) => .ok (v.1, after)
  | .error e => .error e

theorem evalArithIn_follows (cx : Ctx) (raw : String) (vars : AState) :
    ∃ out, Evaluates cx 1024 raw vars out ∧ evalArithIn cx raw vars = out.map fun p => (p.1.1, p.2) := by
  refine ⟨_, (evalWith cx 1023 (evalArithAt cx 1023) raw vars).2, ?_⟩
  unfold evalArithIn
  rcases (evalWith cx 1023 (evalArithAt cx 1023) raw vars).1 with _ | ⟨_, _⟩ <;> rfl

def evalArith (raw : String) (vars : List (String × String)) : Except Fail (Int × List (String × String)) :=
  evalArithIn {} raw vars

end Leash.ShellArith
