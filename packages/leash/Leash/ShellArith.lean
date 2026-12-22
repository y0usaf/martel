import Leash.ShellAst

namespace Leash.ShellArith

open Leash.ShellAst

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

def wrap64 (n : Int) : Int :=
  if -1073741824 ≤ n ∧ n ≤ 1073741823 then n
  else fromU64 (toU64 n)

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

def parseLit (cs : List Char) : Except String Int :=
  let r : Except String UInt64 := match cs with
    | ['0'] => .ok 0
    | '0' :: 'x' :: ds | '0' :: 'X' :: ds => digitsIn 16 0 ds
    | '0' :: ds => digitsIn 8 0 ds
    | _ => match decimalIn 0 cs with
      | some u => .ok u
      | none => basedLit cs
  match r with
  | .ok u => .ok (fromU64 u)
  | .error e => .error s!"{String.ofList cs}: {e}"

def plainDecimal : List Char → Option Int
  | '-' :: c :: rest => if c == '0' then none else (decimalIn 0 (c :: rest)).map (fun u => fromU64 (0 - u))
  | ['0'] => some 0
  | c :: rest => if c == '0' then none else (decimalIn 0 (c :: rest)).map fromU64
  | [] => some 0

def parseIntLit (s : String) : Int :=
  match s.trimAscii.toString.toList with
  | '-' :: ds => match parseLit ds with | .ok v => wrap64 (-v) | .error _ => 0
  | '+' :: ds => (parseLit ds).toOption.getD 0
  | [] => 0
  | cs => (parseLit cs).toOption.getD 0

def bnot (a : Int) : Int := -(a + 1)
def band (a b : Int) : Int := fromU64 (toU64 a &&& toU64 b)
def bor (a b : Int) : Int := fromU64 (toU64 a ||| toU64 b)
def bxor (a b : Int) : Int := fromU64 (toU64 a ^^^ toU64 b)
def shiftCount (b : Int) : Nat := (toU64 b &&& 63).toNat
def bshl (a b : Int) : Int := fromU64 (toU64 a <<< (toU64 b &&& 63))
def bshr (a b : Int) : Int :=
  if a ≥ 0 then Int.ofNat (a.toNat >>> shiftCount b)
  else -(Int.ofNat ((-a - 1).toNat >>> shiftCount b) + 1)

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

def adiv (a b : Int) : Int := wrap64 (quot a b)
def amod (a b : Int) : Int := rem a b

def powLoop : Nat → UInt64 → Nat → UInt64 → UInt64
  | 0, _, _, acc => acc
  | f + 1, base, e, acc =>
    if e == 0 then acc
    else powLoop f (base * base) (e / 2) (if e % 2 == 1 then acc * base else acc)

def apow (a b : Int) : Int := fromU64 (powLoop 64 (toU64 a) b.toNat 1)

def boolInt (b : Bool) : Int := if b then 1 else 0

inductive AExpr where
  | num (v : Int)
  | var (name : String)
  | add (a b : AExpr)
  | sub (a b : AExpr)
  | mul (a b : AExpr)

def evalAExpr (env : List (String × String)) : AExpr → Int
  | .num v => v
  | .var name => parseIntLit ((lookupVar name env).getD "0")
  | .add a b => evalAExpr env a + evalAExpr env b
  | .sub a b => evalAExpr env a - evalAExpr env b
  | .mul a b => evalAExpr env a * evalAExpr env b

theorem arithEval_const (env : List (String × String)) (v : Int) :
    evalAExpr env (.num v) = v := rfl

theorem arithEval_add (env : List (String × String)) (a b : AExpr) :
    evalAExpr env (.add a b) = evalAExpr env a + evalAExpr env b := rfl

theorem arithEval_mul (env : List (String × String)) (a b : AExpr) :
    evalAExpr env (.mul a b) = evalAExpr env a * evalAExpr env b := rfl

theorem arithEval_sub (env : List (String × String)) (a b : AExpr) :
    evalAExpr env (.sub a b) = evalAExpr env a - evalAExpr env b := rfl

theorem arithEval_add_comm (env : List (String × String)) (a b : AExpr) :
    evalAExpr env (.add a b) = evalAExpr env (.add b a) := by
  simp [evalAExpr, Int.add_comm]

theorem arithEval_mul_comm (env : List (String × String)) (a b : AExpr) :
    evalAExpr env (.mul a b) = evalAExpr env (.mul b a) := by
  simp [evalAExpr, Int.mul_comm]

inductive Tok where
  | num (v : Int)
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

def lexArithFuel : Nat → List Char → List Tok → Except String (List Tok)
  | 0, _, _ => .error "arithmetic expression too long"
  | _ + 1, [], acc => .ok acc.reverse
  | f + 1, c :: rest, acc =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      lexArithFuel f rest acc
    else if c.isDigit then
      let (ds, tl) := (c :: rest).span isLitChar
      match parseLit ds with
      | .ok v => lexArithFuel f tl (.num v :: acc)
      | .error e => .error e
    else if isIdentStart c then
      let (cs, tl) := (c :: rest).span isIdentChar
      match tl with
      | '[' :: more =>
        match takeSubscript 0 [] more with
        | some (sub, tl2) => lexArithFuel f tl2 (.elem (String.ofList cs) (String.ofList sub) :: acc)
        | none => .error s!"{String.ofList cs}[{String.ofList more}: bad array subscript"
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
      | '$', tl =>
        match tl with
        | d :: tl' =>
          if isIdentStart d then
            let (cs, tl2) := (d :: tl').span isIdentChar
            lexArithFuel f tl2 (.ident (String.ofList cs) :: acc)
          else
            .error s!"unexpected character '$'"
        | [] => .error "unexpected character '$'"
      | _, _ => .error s!"unexpected character '{c}' in arithmetic expression"

def tagged (e : String) : Bool :=
  match e.toList with
  | c :: _ => c.toNat ≥ 1 && c.toNat ≤ 4
  | [] => false

def tagSubscript (e : String) : String :=
  if tagged e then e else "\x02" ++ e

abbrev AState := List (String × String)
abbrev Res := Except String (Int × AState × List Tok)

structure Ctx where
  scalar : String → Except String String := fun _ => .ok ""
  isAssoc : String → Bool := fun _ => false
  place : String → Int → Except String String := fun _ i => .ok (toString i)
  item : String → String → String := fun _ _ => ""
  nested : String → AState → Except String (Int × AState) := fun _ _ => .error "expression recursion level exceeded"

def isAssignOp : Tok → Bool
  | .eq | .plusEq | .minusEq | .starEq | .slashEq | .modEq
  | .shlEq | .shrEq | .ampEq | .caretEq | .pipeEq => true
  | _ => false

def applyAssignOp (op : Tok) (cur rhs : Int) : Except String Int :=
  match op with
  | .eq => .ok rhs
  | .plusEq => .ok (wrap64 (cur + rhs))
  | .minusEq => .ok (wrap64 (cur - rhs))
  | .starEq => .ok (wrap64 (cur * rhs))
  | .slashEq => if rhs == 0 then .error "division by zero" else .ok (adiv cur rhs)
  | .modEq => if rhs == 0 then .error "division by zero" else .ok (amod cur rhs)
  | .shlEq => .ok (bshl cur rhs)
  | .shrEq => .ok (bshr cur rhs)
  | .ampEq => .ok (band cur rhs)
  | .caretEq => .ok (bxor cur rhs)
  | .pipeEq => .ok (bor cur rhs)
  | _ => .error "invalid assignment operator"

def valueInt (cx : Ctx) (vars : AState) (v : String) : Except String (Int × AState) :=
  match plainDecimal v.toList with
  | some n => .ok (n, vars)
  | none => cx.nested v vars

def getVarInt (cx : Ctx) (vars : AState) (name : String) : Except String (Int × AState) :=
  match lookupVar name vars with
  | some v => valueInt cx vars v
  | none =>
    match cx.scalar name with
    | .ok v => valueInt cx vars v
    | .error e => .error e

def elemKey (name key : String) : String := name ++ "[" ++ key ++ "]"

def elemRef (cx : Ctx) (vars : AState) (name sub : String) : Except String (String × String × AState) :=
  if cx.isAssoc name then .ok (elemKey name sub, sub, vars)
  else do
    let (i, vars1) ← (cx.nested sub vars).mapError tagSubscript
    let key ← cx.place name i
    .ok (elemKey name key, key, vars1)

def getElemInt (cx : Ctx) (vars : AState) (name full key : String) : Except String (Int × AState) :=
  valueInt cx vars ((lookupVar full vars).getD (cx.item name key))

def putVarInt (vars : AState) (name : String) (v : Int) : AState :=
  setVarAssoc name (toString v) vars

def bumpVar (cx : Ctx) (vars : AState) (name : String) (d : Int) (pre : Bool) :
    Except String (Int × AState) := do
  let (cur, vs) ← getVarInt cx vars name
  let nv := wrap64 (cur + d)
  .ok (if pre then nv else cur, putVarInt vs name nv)

def bumpElem (cx : Ctx) (vars : AState) (name sub : String) (d : Int) (pre : Bool) :
    Except String (Int × AState) := do
  let (full, key, vars1) ← elemRef cx vars name sub
  let (cur, vs) ← getElemInt cx vars1 name full key
  let nv := wrap64 (cur + d)
  .ok (if pre then nv else cur, putVarInt vs full nv)

mutual
def pCommaF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (v, vars1, rest) ← pAssignF cx f doEval vars ts
    pCommaT cx f doEval v vars1 rest

def pCommaT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, v, vs, toks =>
    match toks with
    | .comma :: tl => do
      let (v2, vs2, tl2) ← pAssignF cx f doEval vs tl
      pCommaT cx f doEval v2 vs2 tl2
    | _ => .ok (v, vs, toks)

def pAssignF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .ident name :: op :: tl =>
      if isAssignOp op then do
        if doEval then
          let (cur, vars0) ← match op with
            | .eq => .ok (0, vars)
            | _ => getVarInt cx vars name
          let (rhs, vars1, rest) ← pAssignF cx f doEval vars0 tl
          let nv ← applyAssignOp op cur rhs
          .ok (nv, putVarInt vars1 name nv, rest)
        else
          let (_, vars1, rest) ← pAssignF cx f doEval vars tl
          .ok (0, vars1, rest)
      else
        pTernaryF cx f doEval vars ts
    | .elem name sub :: op :: tl =>
      if isAssignOp op then do
        if doEval then
          let (full, key, varsK) ← elemRef cx vars name sub
          let (cur, vars0) ← match op with
            | .eq => .ok (0, varsK)
            | _ => getElemInt cx varsK name full key
          let (rhs, vars1, rest) ← pAssignF cx f doEval vars0 tl
          let nv ← applyAssignOp op cur rhs
          .ok (nv, putVarInt vars1 full nv, rest)
        else
          let (_, vars1, rest) ← pAssignF cx f doEval vars tl
          .ok (0, vars1, rest)
      else
        pTernaryF cx f doEval vars ts
    | _ => pTernaryF cx f doEval vars ts

def pTernaryF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (c, vars1, rest) ← pOrF cx f doEval vars ts
    match rest with
    | .question :: tl =>
      let (tv, vars2, rest2) ← pCommaF cx f (doEval && c != 0) vars1 tl
      match rest2 with
      | .colon :: tl2 =>
        let (fv, vars3, rest3) ← pTernaryF cx f (doEval && c == 0) vars2 tl2
        .ok (if c != 0 then tv else fv, vars3, rest3)
      | _ => .error "expected ':' in ternary expression"
    | _ => .ok (c, vars1, rest)

def pOrF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pAndF cx f doEval vars ts
    pOrT cx f doEval lhs vars1 rest

def pOrT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .orOr :: tl => do
      let (rhs, vs2, tl2) ← pAndF cx f (doEval && lhs == 0) vs tl
      pOrT cx f doEval (boolInt (lhs != 0 || rhs != 0)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pAndF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitOrF cx f doEval vars ts
    pAndT cx f doEval lhs vars1 rest

def pAndT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .andAnd :: tl => do
      let (rhs, vs2, tl2) ← pBitOrF cx f (doEval && lhs != 0) vs tl
      pAndT cx f doEval (boolInt (lhs != 0 && rhs != 0)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitOrF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitXorF cx f doEval vars ts
    pBitOrT cx f doEval lhs vars1 rest

def pBitOrT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .pipe :: tl => do
      let (rhs, vs2, tl2) ← pBitXorF cx f doEval vs tl
      pBitOrT cx f doEval (bor lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitXorF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitAndF cx f doEval vars ts
    pBitXorT cx f doEval lhs vars1 rest

def pBitXorT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .caret :: tl => do
      let (rhs, vs2, tl2) ← pBitAndF cx f doEval vs tl
      pBitXorT cx f doEval (bxor lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitAndF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pEqF cx f doEval vars ts
    pBitAndT cx f doEval lhs vars1 rest

def pBitAndT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .amp :: tl => do
      let (rhs, vs2, tl2) ← pEqF cx f doEval vs tl
      pBitAndT cx f doEval (band lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pEqF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pRelF cx f doEval vars ts
    pEqT cx f doEval lhs vars1 rest

def pEqT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .eqEq :: tl => do
      let (rhs, vs2, tl2) ← pRelF cx f doEval vs tl
      pEqT cx f doEval (boolInt (lhs == rhs)) vs2 tl2
    | .neq :: tl => do
      let (rhs, vs2, tl2) ← pRelF cx f doEval vs tl
      pEqT cx f doEval (boolInt (lhs != rhs)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pRelF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pShiftF cx f doEval vars ts
    pRelT cx f doEval lhs vars1 rest

def pRelT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .lt :: tl => do
      let (rhs, vs2, tl2) ← pShiftF cx f doEval vs tl
      pRelT cx f doEval (boolInt (lhs < rhs)) vs2 tl2
    | .le :: tl => do
      let (rhs, vs2, tl2) ← pShiftF cx f doEval vs tl
      pRelT cx f doEval (boolInt (lhs ≤ rhs)) vs2 tl2
    | .gt :: tl => do
      let (rhs, vs2, tl2) ← pShiftF cx f doEval vs tl
      pRelT cx f doEval (boolInt (lhs > rhs)) vs2 tl2
    | .ge :: tl => do
      let (rhs, vs2, tl2) ← pShiftF cx f doEval vs tl
      pRelT cx f doEval (boolInt (lhs ≥ rhs)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pShiftF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pAddF cx f doEval vars ts
    pShiftT cx f doEval lhs vars1 rest

def pShiftT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .shl :: tl => do
      let (rhs, vs2, tl2) ← pAddF cx f doEval vs tl
      pShiftT cx f doEval (bshl lhs rhs) vs2 tl2
    | .shr :: tl => do
      let (rhs, vs2, tl2) ← pAddF cx f doEval vs tl
      pShiftT cx f doEval (bshr lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pAddF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pMulF cx f doEval vars ts
    pAddT cx f doEval lhs vars1 rest

def pAddT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .plus :: tl => do
      let (rhs, vs2, tl2) ← pMulF cx f doEval vs tl
      pAddT cx f doEval (wrap64 (lhs + rhs)) vs2 tl2
    | .minus :: tl => do
      let (rhs, vs2, tl2) ← pMulF cx f doEval vs tl
      pAddT cx f doEval (wrap64 (lhs - rhs)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pMulF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pPowF cx f doEval vars ts
    pMulT cx f doEval lhs vars1 rest

def pMulT (cx : Ctx) : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .star :: tl => do
      let (rhs, vs2, tl2) ← pPowF cx f doEval vs tl
      pMulT cx f doEval (wrap64 (lhs * rhs)) vs2 tl2
    | .slash :: tl => do
      let (rhs, vs2, tl2) ← pPowF cx f doEval vs tl
      if doEval then
        if rhs == 0 then .error "division by zero"
        else pMulT cx f doEval (adiv lhs rhs) vs2 tl2
      else pMulT cx f doEval 0 vs2 tl2
    | .mod :: tl => do
      let (rhs, vs2, tl2) ← pPowF cx f doEval vs tl
      if doEval then
        if rhs == 0 then .error "division by zero"
        else pMulT cx f doEval (amod lhs rhs) vs2 tl2
      else pMulT cx f doEval 0 vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pPowF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pUnaryF cx f doEval vars ts
    match rest with
    | .starstar :: tl =>
      let (rhs, vars2, rest2) ← pPowF cx f doEval vars1 tl
      if !doEval then .ok (0, vars2, rest2)
      else if rhs < 0 then .error "exponent less than 0"
      else .ok (apow lhs rhs, vars2, rest2)
    | _ => .ok (lhs, vars1, rest)

def pUnaryF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .plus :: tl => pUnaryF cx f doEval vars tl
    | .minus :: tl => do
      let (v, vs, rest) ← pUnaryF cx f doEval vars tl
      .ok (wrap64 (-v), vs, rest)
    | .bang :: tl => do
      let (v, vs, rest) ← pUnaryF cx f doEval vars tl
      .ok (boolInt (v == 0), vs, rest)
    | .tilde :: tl => do
      let (v, vs, rest) ← pUnaryF cx f doEval vars tl
      .ok (bnot v, vs, rest)
    | .plusplus :: .ident name :: tl =>
      if doEval then do
        let (v, vs) ← bumpVar cx vars name 1 true
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .plusplus :: .elem name sub :: tl =>
      if doEval then do
        let (v, vs) ← bumpElem cx vars name sub 1 true
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .minusminus :: .ident name :: tl =>
      if doEval then do
        let (v, vs) ← bumpVar cx vars name (-1) true
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .minusminus :: .elem name sub :: tl =>
      if doEval then do
        let (v, vs) ← bumpElem cx vars name sub (-1) true
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | _ => pPrimaryF cx f doEval vars ts

def pPrimaryF (cx : Ctx) : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .num v :: tl => .ok (v, vars, tl)
    | .ident name :: .plusplus :: tl =>
      if doEval then do
        let (v, vs) ← bumpVar cx vars name 1 false
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .elem name sub :: .plusplus :: tl =>
      if doEval then do
        let (v, vs) ← bumpElem cx vars name sub 1 false
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .ident name :: .minusminus :: tl =>
      if doEval then do
        let (v, vs) ← bumpVar cx vars name (-1) false
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .elem name sub :: .minusminus :: tl =>
      if doEval then do
        let (v, vs) ← bumpElem cx vars name sub (-1) false
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .ident name :: tl =>
      if doEval then do
        let (v, vs) ← getVarInt cx vars name
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .elem name sub :: tl =>
      if doEval then do
        let (full, key, vars1) ← elemRef cx vars name sub
        let (v, vs) ← getElemInt cx vars1 name full key
        .ok (v, vs, tl)
      else .ok (0, vars, tl)
    | .lparen :: tl => do
      let (v, vs, rest) ← pCommaF cx f doEval vars tl
      match rest with
      | .rparen :: tl2 => .ok (v, vs, tl2)
      | _ => .error "unmatched '(' in arithmetic expression"
    | [] => .error "unexpected end of arithmetic expression"
    | _ => .error "unexpected token in arithmetic expression"
end

def arithFuel (ts : List Tok) : Nat := 32 * ts.length + 64

def pCommaIn (cx : Ctx) (doEval : Bool) (vars : AState) (ts : List Tok) : Res :=
  pCommaF cx (arithFuel ts) doEval vars ts

def pComma (doEval : Bool) (vars : AState) (ts : List Tok) : Res :=
  pCommaIn {} doEval vars ts

theorem pCommaF_zero (cx : Ctx) (d : Bool) (vars : AState) (ts : List Tok) :
    pCommaF cx 0 d vars ts = .error "arithmetic expression too complex" := rfl

theorem pComma_mul_over_add :
    pComma true [] [.num 1, .plus, .num 2, .star, .num 3] = .ok (7, [], []) := rfl

theorem pComma_parens :
    pComma true [] [.lparen, .num 1, .plus, .num 2, .rparen, .star, .num 3] = .ok (9, [], []) := rfl

theorem pComma_and_short_circuit :
    pComma true [] [.num 0, .andAnd, .lparen, .ident "x", .eq, .num 5, .rparen] = .ok (0, [], []) := rfl

theorem pComma_or_short_circuit :
    pComma true [] [.num 1, .orOr, .lparen, .ident "x", .eq, .num 5, .rparen] = .ok (1, [], []) := rfl

def arithExitCode (v : Int) : Int :=
  if v == 0 then 1 else 0

theorem arithExitCode_zero : arithExitCode 0 = 1 := rfl

theorem arithExitCode_nonzero (v : Int) (h : v ≠ 0) : arithExitCode v = 0 := by
  unfold arithExitCode
  have hb : (v == 0) = false := beq_eq_false_iff_ne.mpr h
  simp [hb]

theorem pComma_div_zero :
    pComma true [] [.num 1, .slash, .num 0] = .error "division by zero" := rfl

theorem pComma_div_zero_unevaluated :
    pComma true [] [.num 0, .andAnd, .lparen, .num 1, .slash, .num 0, .rparen] = .ok (0, [], []) := rfl

theorem pComma_div_truncates :
    pComma true [] [.minus, .num 7, .slash, .num 3] = .ok (-2, [], []) := rfl

theorem pComma_mod_truncates :
    pComma true [] [.minus, .num 7, .mod, .num 3] = .ok (-1, [], []) := rfl

theorem pComma_add_wraps :
    pComma true [] [.num 9223372036854775807, .plus, .num 1] = .ok (-9223372036854775808, [], []) := rfl

theorem pComma_min_div_minus_one :
    pComma true [] [.num (-9223372036854775808), .slash, .minus, .num 1]
      = .ok (-9223372036854775808, [], []) := rfl

theorem pComma_min_mod_minus_one :
    pComma true [] [.num (-9223372036854775808), .mod, .minus, .num 1] = .ok (0, [], []) := rfl

theorem pComma_unary_minus_before_power :
    pComma true [] [.minus, .num 5, .starstar, .num 2] = .ok (25, [], []) := rfl

theorem fromU64_range (u : UInt64) :
    -9223372036854775808 ≤ fromU64 u ∧ fromU64 u ≤ 9223372036854775807 := by
  have h := u.toNat_lt
  have e63 : (1 : Nat) <<< 63 = 9223372036854775808 := by decide
  have e64 : (1 : Nat) <<< 64 = 18446744073709551616 := by decide
  unfold fromU64
  rw [e63, e64]
  split <;> simp only [Int.ofNat_eq_natCast] <;> omega

theorem wrap64_range (n : Int) :
    -9223372036854775808 ≤ wrap64 n ∧ wrap64 n ≤ 9223372036854775807 := by
  unfold wrap64
  split
  · omega
  · exact fromU64_range _

theorem wrap64_of_range (n : Int) (h1 : -9223372036854775808 ≤ n) (h2 : n ≤ 9223372036854775807) :
    wrap64 n = n := by
  have e63 : (1 : Nat) <<< 63 = 9223372036854775808 := by decide
  have e64 : (1 : Nat) <<< 64 = 18446744073709551616 := by decide
  unfold wrap64
  split
  · rfl
  · unfold fromU64 toU64
    rw [e63, e64]
    split <;> split <;>
      simp_all only [Int.ofNat_eq_natCast, UInt64.toNat_sub, UInt64.toNat_ofNat', Nat.toUInt64_eq, UInt64.toNat_ofNat] <;>
      omega

def evalArithAt : Nat → Ctx → String → AState → Except String (Int × AState)
  | 0, _, _, _ => .error "expression recursion level exceeded"
  | n + 1, cx, raw, vars =>
    let cs := raw.toList
    match lexArithFuel (2 * cs.length + 1) cs [] with
    | .error e => .error e
    | .ok [] => .ok (0, vars)
    | .ok ts =>
      match pCommaIn { cx with nested := evalArithAt n cx } true vars ts with
      | .error e => .error e
      | .ok (v, vars', []) => .ok (v, vars')
      | .ok (_, _, _ :: _) => .error "unexpected trailing token in arithmetic expression"

def evalArithIn (cx : Ctx) (raw : String) (vars : AState) : Except String (Int × AState) :=
  evalArithAt 1024 cx raw vars

def evalArith (raw : String) (vars : List (String × String)) : Except String (Int × List (String × String)) :=
  evalArithIn {} raw vars

end Leash.ShellArith
