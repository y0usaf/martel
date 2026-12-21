import Lean.Expr
import Lean.Util.ReplaceExpr

namespace MartelKernel

open Lean

def replaceOff (f : Expr → Nat → Option Expr) (e : Expr) (off : Nat) : Expr :=
  match f e off with
  | some r => r
  | none =>
    match e with
    | .forallE _ d b _ => e.updateForallE! (replaceOff f d off) (replaceOff f b (off + 1))
    | .lam _ d b _ => e.updateLambdaE! (replaceOff f d off) (replaceOff f b (off + 1))
    | .letE _ t v b _ =>
      e.updateLetE! (replaceOff f t off) (replaceOff f v off) (replaceOff f b (off + 1))
    | .mdata _ b => e.updateMData! (replaceOff f b off)
    | .app g a => e.updateApp! (replaceOff f g off) (replaceOff f a off)
    | .proj _ _ b => e.updateProj! (replaceOff f b off)
    | _ => e

def range (e : Expr) : Nat := e.looseBVarRange

def liftCore (e : Expr) (s d : Nat) : Expr :=
  if d == 0 || s ≥ range e then e
  else
    replaceOff (fun m off =>
      if s + off ≥ range m then some m
      else
        match m with
        | .bvar i => if i ≥ s + off then some (.bvar (i + d)) else none
        | _ => none) e 0

def lowerCore (e : Expr) (s d : Nat) : Expr :=
  if d == 0 || s < d || s ≥ range e then e
  else
    replaceOff (fun m off =>
      if s + off ≥ range m then some m
      else
        match m with
        | .bvar i => if i ≥ s + off then some (.bvar (i - d)) else none
        | _ => none) e 0

def instCore (subst : Array Expr) (b0 n : Nat) (rev : Bool) (e : Expr) : Expr :=
  if n == 0 || range e == 0 then e
  else
    replaceOff (fun m off =>
      if off ≥ range m then some m
      else
        match m with
        | .bvar i =>
          if i < off then none
          else if i < off + n then
            let k := i - off
            let v := if rev then subst[b0 + (n - 1 - k)]! else subst[b0 + k]!
            some (liftCore v 0 off)
          else some (.bvar (i - n))
        | _ => none) e 0

@[export lean_expr_instantiate]
def instantiate (e : Expr) (subst : Array Expr) : Expr :=
  instCore subst 0 subst.size false e

@[export lean_expr_instantiate1]
def instantiate1 (e : Expr) (v : Expr) : Expr :=
  instCore #[v] 0 1 false e

@[export lean_expr_instantiate_rev]
def instantiateRev (e : Expr) (subst : Array Expr) : Expr :=
  instCore subst 0 subst.size true e

def checkRange (b en : Nat) (subst : Array Expr) : Bool :=
  b ≤ en && en ≤ subst.size

@[export lean_expr_instantiate_range]
def instantiateRange (e : Expr) (b en : Nat) (subst : Array Expr) : Expr :=
  if checkRange b en subst then instCore subst b (en - b) false e
  else panic! "invalid instantiateRange args"

@[export lean_expr_instantiate_rev_range]
def instantiateRevRange (e : Expr) (b en : Nat) (subst : Array Expr) : Expr :=
  if checkRange b en subst then instCore subst b (en - b) true e
  else panic! "invalid instantiateRevRange args"

@[export lean_expr_lift_loose_bvars]
def liftLooseBVars (e : Expr) (s d : Nat) : Expr := liftCore e s d

@[export lean_expr_lower_loose_bvars]
def lowerLooseBVars (e : Expr) (s d : Nat) : Expr := lowerCore e s d

def hasLooseBVarCore (e : Expr) (i : Nat) : Bool :=
  if i ≥ range e then false
  else
    match e with
    | .bvar j => j == i
    | .app f a => hasLooseBVarCore f i || hasLooseBVarCore a i
    | .lam _ d b _ => hasLooseBVarCore d i || hasLooseBVarCore b (i + 1)
    | .forallE _ d b _ => hasLooseBVarCore d i || hasLooseBVarCore b (i + 1)
    | .letE _ t v b _ => hasLooseBVarCore t i || hasLooseBVarCore v i || hasLooseBVarCore b (i + 1)
    | .mdata _ b => hasLooseBVarCore b i
    | .proj _ _ b => hasLooseBVarCore b i
    | _ => false

@[export lean_expr_has_loose_bvar]
def hasLooseBVar (e : Expr) (i : Nat) : Bool := hasLooseBVarCore e i

def matchVar (x m : Expr) : Bool :=
  match x, m with
  | .fvar a, .fvar b => a == b
  | .mvar a, .mvar b => a == b
  | _, _ => false

def findLast (xs : Array Expr) (m : Expr) : Nat → Option Nat
  | 0 => none
  | i + 1 => if matchVar xs[i]! m then some i else findLast xs m i

def abstractCore (xs : Array Expr) (n : Nat) (e : Expr) : Expr :=
  if !e.hasFVar && !e.hasMVar then e
  else
    replaceOff (fun m off =>
      if !m.hasFVar && !m.hasMVar then some m
      else
        match m with
        | .fvar _ | .mvar _ =>
          match findLast xs m n with
          | some i => some (.bvar (off + n - i - 1))
          | none => none
        | _ => none) e 0

@[export lean_expr_abstract]
def abstract (e : Expr) (xs : Array Expr) : Expr := abstractCore xs xs.size e

@[export lean_expr_abstract_range]
def abstractRange (e : Expr) (n : Nat) (xs : Array Expr) : Expr :=
  abstractCore xs (min n xs.size) e

def findCore (p : Expr → Bool) (e : Expr) : Option Expr :=
  if p e then some e
  else
    match e with
    | .forallE _ d b _ | .lam _ d b _ =>
      match findCore p d with
      | some r => some r
      | none => findCore p b
    | .letE _ t v b _ =>
      match findCore p t with
      | some r => some r
      | none =>
        match findCore p v with
        | some r => some r
        | none => findCore p b
    | .mdata _ b | .proj _ _ b => findCore p b
    | .app f a =>
      match findCore p f with
      | some r => some r
      | none => findCore p a
    | _ => none

@[export lean_find_expr]
def find? (p : (Expr → Bool)) (e : Expr) : Option Expr := findCore p e

@[export lean_replace_expr]
def replace (f? : (Expr → Option Expr)) (e : Expr) : Expr := e.replaceNoCache f?

def levelEqCore (a b : Level) : Bool :=
  match a, b with
  | .zero, .zero => true
  | .param n1, .param n2 => a.hash == b.hash && n1 == n2
  | .mvar m1, .mvar m2 => a.hash == b.hash && m1 == m2
  | .succ x, .succ y => a.hash == b.hash && a.depth == b.depth && levelEqCore x y
  | .max x1 x2, .max y1 y2 =>
    a.hash == b.hash && a.depth == b.depth && levelEqCore x1 y1 && levelEqCore x2 y2
  | .imax x1 x2, .imax y1 y2 =>
    a.hash == b.hash && a.depth == b.depth && levelEqCore x1 y1 && levelEqCore x2 y2
  | _, _ => false

@[export lean_level_eq]
def levelEq (a b : Level) : Bool := levelEqCore a b

def levelsEq : List Level → List Level → Bool
  | [], [] => true
  | x :: xs, y :: ys => levelEqCore x y && levelsEq xs ys
  | _, _ => false

def exprEqCore (bi : Bool) (a b : Expr) : Bool :=
  if a.hash != b.hash then false
  else
    match a, b with
    | .bvar i, .bvar j => i == j
    | .lit l1, .lit l2 => l1 == l2
    | .mvar m1, .mvar m2 => m1 == m2
    | .fvar f1, .fvar f2 => f1 == f2
    | .sort u, .sort v => levelEqCore u v
    | .mdata m1 e1, .mdata m2 e2 => exprEqCore bi e1 e2 && m1.entries == m2.entries
    | .proj n1 i1 e1, .proj n2 i2 e2 => exprEqCore bi e1 e2 && n1 == n2 && i1 == i2
    | .const n1 l1, .const n2 l2 => n1 == n2 && levelsEq l1 l2
    | .app f1 a1, .app f2 a2 => exprEqCore bi a1 a2 && exprEqCore bi f1 f2
    | .lam n1 d1 b1 i1, .lam n2 d2 b2 i2 =>
      exprEqCore bi d1 d2 && exprEqCore bi b1 b2 && (!bi || n1 == n2) && (!bi || i1 == i2)
    | .forallE n1 d1 b1 i1, .forallE n2 d2 b2 i2 =>
      exprEqCore bi d1 d2 && exprEqCore bi b1 b2 && (!bi || n1 == n2) && (!bi || i1 == i2)
    | .letE n1 t1 v1 b1 nd1, .letE n2 t2 v2 b2 nd2 =>
      exprEqCore bi t1 t2 && exprEqCore bi v1 v2 && exprEqCore bi b1 b2 && nd1 == nd2 &&
        (!bi || n1 == n2)
    | _, _ => false

@[export lean_expr_eqv]
def eqv (a b : Expr) : Bool := exprEqCore false a b

@[export lean_expr_equal]
def equal (a b : Expr) : Bool := exprEqCore true a b

end MartelKernel
