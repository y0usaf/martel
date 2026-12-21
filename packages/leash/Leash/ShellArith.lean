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

def parseIntLit (s : String) : Int :=
  let t := s.trimAscii.toString
  if t.isEmpty then 0
  else
    let (neg, rest) :=
      if t.startsWith "-" then (true, String.ofList (t.toList.drop 1))
      else if t.startsWith "+" then (false, String.ofList (t.toList.drop 1))
      else (false, t)
    let val : Nat :=
      if rest.startsWith "0x" || rest.startsWith "0X" then
        (rest.toList.drop 2).foldl (fun acc c =>
          let d :=
            if c.isDigit then c.toNat - '0'.toNat
            else if c.toNat ≥ 'a'.toNat && c.toNat ≤ 'f'.toNat then c.toNat - 'a'.toNat + 10
            else if c.toNat ≥ 'A'.toNat && c.toNat ≤ 'F'.toNat then c.toNat - 'A'.toNat + 10
            else 0
          acc * 16 + d) 0
      else if rest.startsWith "0" && rest.length > 1 &&
          (rest.toList.drop 1).all (fun c => c.toNat ≥ '0'.toNat && c.toNat ≤ '7'.toNat) then
        (rest.toList.drop 1).foldl (fun acc c => acc * 8 + (c.toNat - '0'.toNat)) 0
      else
        match rest.toNat? with
        | some n => n
        | none => 0
    if neg then -(Int.ofNat val) else Int.ofNat val

def toU64 (n : Int) : UInt64 :=
  if n ≥ 0 then n.toNat.toUInt64
  else (0 : UInt64) - (-n).toNat.toUInt64

def fromU64 (u : UInt64) : Int :=
  if u.toNat < (1 <<< 63) then Int.ofNat u.toNat
  else Int.ofNat u.toNat - Int.ofNat (1 <<< 64)

def bnot (a : Int) : Int := -(a + 1)
def band (a b : Int) : Int := fromU64 (toU64 a &&& toU64 b)
def bor (a b : Int) : Int := fromU64 (toU64 a ||| toU64 b)
def bxor (a b : Int) : Int := fromU64 (toU64 a ^^^ toU64 b)
def bshl (a b : Int) : Int :=
  if b < 0 then 0
  else fromU64 (toU64 a <<< (min b.toNat 63).toUInt64)
def bshr (a b : Int) : Int :=
  if b < 0 then a
  else
    let s := min b.toNat 63
    if a ≥ 0 then Int.ofNat (a.toNat >>> s)
    else -(Int.ofNat ((-a - 1).toNat >>> s) + 1)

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
  | plus | minus | star | slash | mod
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

def lexArithFuel : Nat → List Char → List Tok → Except String (List Tok)
  | 0, _, _ => .error "arithmetic expression too long"
  | _ + 1, [], acc => .ok acc.reverse
  | f + 1, c :: rest, acc =>
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      lexArithFuel f rest acc
    else if c.isDigit then
      let (ds, tl) := (c :: rest).span (fun x => x.isAlphanum || x == '_')
      let s := String.ofList ds
      lexArithFuel f tl (.num (parseIntLit s) :: acc)
    else if isIdentStart c then
      let (cs, tl) := (c :: rest).span isIdentChar
      lexArithFuel f tl (.ident (String.ofList cs) :: acc)
    else
      match c, rest with
      | '<', '<' :: '=' :: tl => lexArithFuel f tl (.shlEq :: acc)
      | '>', '>' :: '=' :: tl => lexArithFuel f tl (.shrEq :: acc)
      | '+', '+' :: tl => lexArithFuel f tl (.plusplus :: acc)
      | '-', '-' :: tl => lexArithFuel f tl (.minusminus :: acc)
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

abbrev AState := List (String × String)
abbrev Res := Except String (Int × AState × List Tok)

def isAssignOp : Tok → Bool
  | .eq | .plusEq | .minusEq | .starEq | .slashEq | .modEq
  | .shlEq | .shrEq | .ampEq | .caretEq | .pipeEq => true
  | _ => false

def applyAssignOp (op : Tok) (cur rhs : Int) : Except String Int :=
  match op with
  | .eq => .ok rhs
  | .plusEq => .ok (cur + rhs)
  | .minusEq => .ok (cur - rhs)
  | .starEq => .ok (cur * rhs)
  | .slashEq => if rhs == 0 then .error "division by zero" else .ok (cur / rhs)
  | .modEq => if rhs == 0 then .error "division by zero" else .ok (cur % rhs)
  | .shlEq => .ok (bshl cur rhs)
  | .shrEq => .ok (bshr cur rhs)
  | .ampEq => .ok (band cur rhs)
  | .caretEq => .ok (bxor cur rhs)
  | .pipeEq => .ok (bor cur rhs)
  | _ => .error "invalid assignment operator"

def getVarInt (vars : AState) (name : String) : Int :=
  parseIntLit ((lookupVar name vars).getD "0")

def putVarInt (vars : AState) (name : String) (v : Int) : AState :=
  setVarAssoc name (toString v) vars

mutual
def pCommaF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (v, vars1, rest) ← pAssignF f doEval vars ts
    pCommaT f doEval v vars1 rest

def pCommaT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, v, vs, toks =>
    match toks with
    | .comma :: tl => do
      let (v2, vs2, tl2) ← pAssignF f doEval vs tl
      pCommaT f doEval v2 vs2 tl2
    | _ => .ok (v, vs, toks)

def pAssignF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .ident name :: op :: tl =>
      if isAssignOp op then do
        let (rhs, vars1, rest) ← pAssignF f doEval vars tl
        if doEval then
          let cur := getVarInt vars1 name
          let nv ← applyAssignOp op cur rhs
          .ok (nv, putVarInt vars1 name nv, rest)
        else
          .ok (0, vars1, rest)
      else
        pTernaryF f doEval vars ts
    | _ => pTernaryF f doEval vars ts

def pTernaryF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (c, vars1, rest) ← pOrF f doEval vars ts
    match rest with
    | .question :: tl =>
      let (tv, vars2, rest2) ← pCommaF f (doEval && c != 0) vars1 tl
      match rest2 with
      | .colon :: tl2 =>
        let (fv, vars3, rest3) ← pTernaryF f (doEval && c == 0) vars2 tl2
        .ok (if c != 0 then tv else fv, vars3, rest3)
      | _ => .error "expected ':' in ternary expression"
    | _ => .ok (c, vars1, rest)

def pOrF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pAndF f doEval vars ts
    pOrT f doEval lhs vars1 rest

def pOrT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .orOr :: tl => do
      let (rhs, vs2, tl2) ← pAndF f (doEval && lhs == 0) vs tl
      pOrT f doEval (boolInt (lhs != 0 || rhs != 0)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pAndF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitOrF f doEval vars ts
    pAndT f doEval lhs vars1 rest

def pAndT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .andAnd :: tl => do
      let (rhs, vs2, tl2) ← pBitOrF f (doEval && lhs != 0) vs tl
      pAndT f doEval (boolInt (lhs != 0 && rhs != 0)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitOrF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitXorF f doEval vars ts
    pBitOrT f doEval lhs vars1 rest

def pBitOrT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .pipe :: tl => do
      let (rhs, vs2, tl2) ← pBitXorF f doEval vs tl
      pBitOrT f doEval (bor lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitXorF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pBitAndF f doEval vars ts
    pBitXorT f doEval lhs vars1 rest

def pBitXorT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .caret :: tl => do
      let (rhs, vs2, tl2) ← pBitAndF f doEval vs tl
      pBitXorT f doEval (bxor lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pBitAndF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pEqF f doEval vars ts
    pBitAndT f doEval lhs vars1 rest

def pBitAndT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .amp :: tl => do
      let (rhs, vs2, tl2) ← pEqF f doEval vs tl
      pBitAndT f doEval (band lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pEqF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pRelF f doEval vars ts
    pEqT f doEval lhs vars1 rest

def pEqT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .eqEq :: tl => do
      let (rhs, vs2, tl2) ← pRelF f doEval vs tl
      pEqT f doEval (boolInt (lhs == rhs)) vs2 tl2
    | .neq :: tl => do
      let (rhs, vs2, tl2) ← pRelF f doEval vs tl
      pEqT f doEval (boolInt (lhs != rhs)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pRelF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pShiftF f doEval vars ts
    pRelT f doEval lhs vars1 rest

def pRelT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .lt :: tl => do
      let (rhs, vs2, tl2) ← pShiftF f doEval vs tl
      pRelT f doEval (boolInt (lhs < rhs)) vs2 tl2
    | .le :: tl => do
      let (rhs, vs2, tl2) ← pShiftF f doEval vs tl
      pRelT f doEval (boolInt (lhs ≤ rhs)) vs2 tl2
    | .gt :: tl => do
      let (rhs, vs2, tl2) ← pShiftF f doEval vs tl
      pRelT f doEval (boolInt (lhs > rhs)) vs2 tl2
    | .ge :: tl => do
      let (rhs, vs2, tl2) ← pShiftF f doEval vs tl
      pRelT f doEval (boolInt (lhs ≥ rhs)) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pShiftF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pAddF f doEval vars ts
    pShiftT f doEval lhs vars1 rest

def pShiftT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .shl :: tl => do
      let (rhs, vs2, tl2) ← pAddF f doEval vs tl
      pShiftT f doEval (bshl lhs rhs) vs2 tl2
    | .shr :: tl => do
      let (rhs, vs2, tl2) ← pAddF f doEval vs tl
      pShiftT f doEval (bshr lhs rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pAddF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pMulF f doEval vars ts
    pAddT f doEval lhs vars1 rest

def pAddT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .plus :: tl => do
      let (rhs, vs2, tl2) ← pMulF f doEval vs tl
      pAddT f doEval (lhs + rhs) vs2 tl2
    | .minus :: tl => do
      let (rhs, vs2, tl2) ← pMulF f doEval vs tl
      pAddT f doEval (lhs - rhs) vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pMulF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts => do
    let (lhs, vars1, rest) ← pUnaryF f doEval vars ts
    pMulT f doEval lhs vars1 rest

def pMulT : Nat → Bool → Int → AState → List Tok → Res
  | 0, _, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, lhs, vs, toks =>
    match toks with
    | .star :: tl => do
      let (rhs, vs2, tl2) ← pUnaryF f doEval vs tl
      pMulT f doEval (lhs * rhs) vs2 tl2
    | .slash :: tl => do
      let (rhs, vs2, tl2) ← pUnaryF f doEval vs tl
      if doEval then
        if rhs == 0 then .error "division by zero"
        else pMulT f doEval (lhs / rhs) vs2 tl2
      else pMulT f doEval 0 vs2 tl2
    | .mod :: tl => do
      let (rhs, vs2, tl2) ← pUnaryF f doEval vs tl
      if doEval then
        if rhs == 0 then .error "division by zero"
        else pMulT f doEval (lhs % rhs) vs2 tl2
      else pMulT f doEval 0 vs2 tl2
    | _ => .ok (lhs, vs, toks)

def pUnaryF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .plus :: tl => pUnaryF f doEval vars tl
    | .minus :: tl => do
      let (v, vs, rest) ← pUnaryF f doEval vars tl
      .ok (-v, vs, rest)
    | .bang :: tl => do
      let (v, vs, rest) ← pUnaryF f doEval vars tl
      .ok (boolInt (v == 0), vs, rest)
    | .tilde :: tl => do
      let (v, vs, rest) ← pUnaryF f doEval vars tl
      .ok (bnot v, vs, rest)
    | .plusplus :: .ident name :: tl =>
      if doEval then
        let nv := getVarInt vars name + 1
        .ok (nv, putVarInt vars name nv, tl)
      else .ok (0, vars, tl)
    | .minusminus :: .ident name :: tl =>
      if doEval then
        let nv := getVarInt vars name - 1
        .ok (nv, putVarInt vars name nv, tl)
      else .ok (0, vars, tl)
    | _ => pPrimaryF f doEval vars ts

def pPrimaryF : Nat → Bool → AState → List Tok → Res
  | 0, _, _, _ => .error "arithmetic expression too complex"
  | f + 1, doEval, vars, ts =>
    match ts with
    | .num v :: tl => .ok (v, vars, tl)
    | .ident name :: .plusplus :: tl =>
      if doEval then
        let cur := getVarInt vars name
        .ok (cur, putVarInt vars name (cur + 1), tl)
      else .ok (0, vars, tl)
    | .ident name :: .minusminus :: tl =>
      if doEval then
        let cur := getVarInt vars name
        .ok (cur, putVarInt vars name (cur - 1), tl)
      else .ok (0, vars, tl)
    | .ident name :: tl =>
      .ok (if doEval then getVarInt vars name else 0, vars, tl)
    | .lparen :: tl => do
      let (v, vs, rest) ← pCommaF f doEval vars tl
      match rest with
      | .rparen :: tl2 => .ok (v, vs, tl2)
      | _ => .error "unmatched '(' in arithmetic expression"
    | [] => .error "unexpected end of arithmetic expression"
    | _ => .error "unexpected token in arithmetic expression"
end

def arithFuel (ts : List Tok) : Nat := 32 * ts.length + 64

def pComma (doEval : Bool) (vars : AState) (ts : List Tok) : Res :=
  pCommaF (arithFuel ts) doEval vars ts

theorem pCommaF_zero (d : Bool) (vars : AState) (ts : List Tok) :
    pCommaF 0 d vars ts = .error "arithmetic expression too complex" := rfl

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

def evalArith (raw : String) (vars : List (String × String)) : Except String (Int × List (String × String)) :=
  let t := raw.trimAscii.toString
  if t.isEmpty then .ok (0, vars)
  else
    let cs := t.toList
    match lexArithFuel (cs.length + 1) cs [] with
    | .error e => .error e
    | .ok [] => .ok (0, vars)
    | .ok ts =>
      match pComma true vars ts with
      | .error e => .error e
      | .ok (v, vars', []) => .ok (v, vars')
      | .ok (_, _, _ :: _) => .error "unexpected trailing token in arithmetic expression"

end Leash.ShellArith
