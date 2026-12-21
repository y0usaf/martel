import Martel.Compat
import Martel.LirAst

namespace Martel.Analyze
open Martel.Lir

structure AS where
  exact : UInt64 := 14695981039346656037
  near : UInt64 := 14695981039346656037
  nodes : Nat := 0
  branches : Nat := 0
  vars : HMap UInt32 UInt64 := {}
  calls : Array String := #[]

abbrev AM := StateM AS

@[inline] def fnv (h x : UInt64) : UInt64 := (h ^^^ x) * 1099511628211

def tok (x : UInt64) : AM Unit := modify fun s => { s with exact := fnv s.exact x, near := fnv s.near x }

def lit (x : UInt64) : AM Unit := modify fun s => { s with exact := fnv s.exact x, near := fnv s.near 0x9e3779b97f4a7c15 }

def node (k : UInt64) : AM Unit := do modify (fun s => { s with nodes := s.nodes + 1 }); tok k

def var (v : UInt32) : AM Unit := do
  let s ← get
  match s.vars.get? v with
  | some k => tok k
  | none =>
    let k := s.vars.size.toUInt64
    set { s with vars := s.vars.insert v k }
    tok k

def tyT : IrType → UInt64
  | .float => 1 | .uint8 => 2 | .uint16 => 3 | .uint32 => 4 | .uint64 => 5 | .usize => 6
  | .erased => 7 | .object => 8 | .tobject => 9 | .float32 => 10 | .tagged => 11 | .void => 12
  | .struct fs => 13 + 16 * fs.size.toUInt64 | .union fs => 14 + 16 * fs.size.toUInt64

def argsT (as : Array Arg) : AM Unit := do
  tok as.size.toUInt64
  for a in as do match a with | .erased => tok 0xe | .var v => var v

def callT (fn : String) : AM Unit := do tok (strHash fn); modify fun s => { s with calls := s.calls.push fn }

def ctorT (i : CtorInfo) : AM Unit := do
  tok i.cidx.toUInt64; tok i.size.toNat.toUInt64; tok i.usizeCnt.toNat.toUInt64; tok i.ssize.toNat.toUInt64

def exprT : Expr → AM Unit
  | .ctor i as => do tok 20; ctorT i; argsT as
  | .reset n v => do tok 21; tok n.toNat.toUInt64; var v
  | .reuse sl i u as => do tok 22; var sl; ctorT i; tok (if u then 1 else 0); argsT as
  | .proj i v => do tok 23; tok i.toNat.toUInt64; var v
  | .uproj i v => do tok 24; tok i.toNat.toUInt64; var v
  | .sproj n o v => do tok 25; tok n.toNat.toUInt64; tok o.toNat.toUInt64; var v
  | .fap fn as => do tok 26; callT fn; argsT as
  | .pap fn as => do tok 27; callT fn; argsT as
  | .ap f as => do tok 28; var f; argsT as
  | .box t v => do tok 29; tok (tyT t); var v
  | .unbox v => do tok 30; var v
  | .litNum lo hi => do tok 31; lit (mix64 lo ^^^ hi)
  | .litStr s => do tok 32; lit (strHash s)
  | .isShared v => do tok 33; var v

def bodyT : Nat → FnBody → AM Unit
  | 0, _ => tok 0xdead
  | f + 1, b =>
    match b with
    | .vdecl v t e r => do node 1; var v; tok (tyT t); exprT e; bodyT f r
    | .jdecl j ps val r => do
      node 2; var j; tok ps.size.toUInt64
      for p in ps do var p.var; tok (tyT p.ty)
      bodyT f val; bodyT f r
    | .set v i a r => do node 3; var v; tok i.toNat.toUInt64; argsT #[a]; bodyT f r
    | .setTag v c r => do node 4; var v; tok c.toUInt64; bodyT f r
    | .uset v i y r => do node 5; var v; tok i.toNat.toUInt64; var y; bodyT f r
    | .sset v n o y t r => do node 6; var v; tok n.toNat.toUInt64; tok o.toNat.toUInt64; var y; tok (tyT t); bodyT f r
    | .inc v n c p r => do node 7; var v; tok n.toUInt64; tok (if c then 1 else 0); tok (if p then 1 else 0); bodyT f r
    | .dec v n c p r => do node 8; var v; tok n.toUInt64; tok (if c then 1 else 0); tok (if p then 1 else 0); bodyT f r
    | .del v r => do node 9; var v; bodyT f r
    | .case _ v t alts => do
      node 10; var v; tok (tyT t); tok alts.size.toUInt64
      modify fun s => { s with branches := s.branches + alts.size - 1 }
      for a in alts do
        match a with
        | .ctor i ab => do tok 11; ctorT i; bodyT f ab
        | .dflt ab => do tok 12; bodyT f ab
    | .ret a => do node 13; argsT #[a]
    | .jmp j as => do node 14; var j; argsT as
    | .unreachable => node 15

structure FnInfo where
  name : String
  exact : UInt64
  near : UInt64
  nodes : Nat
  cyclo : Nat
  bytes : Nat
  calls : Array String

instance : Inhabited FnInfo := ⟨{ name := "", exact := 0, near := 0, nodes := 0, cyclo := 0, bytes := 0, calls := #[] }⟩

def analyzeDecl (name : String) (ps : Array Param) (rt : IrType) (b : FnBody) (bytes : Nat) : FnInfo :=
  let act : AM Unit := do
    tok ps.size.toUInt64; tok (tyT rt)
    for p in ps do var p.var; tok (tyT p.ty); tok (if p.borrow then 1 else 0)
    bodyT 100000 b
  let s := (act.run {}).2
  { name, exact := mix64 s.exact, near := mix64 s.near, nodes := s.nodes, cyclo := s.branches + 1, bytes, calls := s.calls }

def pad (w : Nat) (s : String) : String := String.ofList (List.replicate (w - s.length) ' ') ++ s

def hex (x : UInt64) : String := let d := Nat.toDigits 16 x.toNat; String.ofList (List.replicate (16 - d.length) '0' ++ d)

def groups (fs : Array FnInfo) (key : FnInfo → UInt64) : Array (Array FnInfo) := Id.run do
  let mut m : HMap UInt64 (Array FnInfo) := {}
  for f in fs do
    m := m.insert (key f) ((m.getD (key f) #[]).push f)
  let gs := m.fold (fun acc _ g => if g.size > 1 then acc.push g else acc) #[]
  let w (g : Array FnInfo) := (g.size - 1) * (arrGetD g 0 default).nodes
  arrStableSort gs fun a b => w a > w b || (w a == w b && (arrGetD a 0 default).name < (arrGetD b 0 default).name)

def groupLines (title : String) (gs : Array (Array FnInfo)) (top : Nat) : Array String := Id.run do
  let mut out := #[s!"== {title}: {gs.size} groups, {gs.foldl (fun n g => n + g.size - 1) 0} redundant defs, {gs.foldl (fun n g => n + (g.size - 1) * (arrGetD g 0 default).nodes) 0} wasted IR nodes",
    "  rank count irNodes wastedIR emittedB wastedB hash             members"]
  for i in [0:min top gs.size] do
    let g := arrGetD gs i #[]
    let r := arrGetD g 0 default
    let eb := g.foldl (fun n f => n + f.bytes) 0
    let mx := g.foldl (fun n f => max n f.bytes) 0
    let names := String.intercalate ", " ((g.extract 0 4).toList.map (·.name)) ++ (if g.size > 4 then s!", +{g.size - 4}" else "")
    out := out.push s!"{pad 6 (toString (i + 1))} {pad 5 (toString g.size)} {pad 7 (toString r.nodes)} {pad 8 (toString ((g.size - 1) * r.nodes))} {pad 8 (toString eb)} {pad 7 (toString (eb - mx))} {hex r.exact} {names}"
  return out

def rankLines (title : String) (fs : Array FnInfo) (key : FnInfo → Nat) (top : Nat) : Array String := Id.run do
  let s := arrStableSort fs fun a b => key a > key b
  let mut out := #[s!"== top {title}", "  rank   cyclo irNodes emittedB name"]
  for i in [0:min top s.size] do
    let f := arrGetD s i default
    out := out.push s!"{pad 6 (toString (i + 1))} {pad 7 (toString f.cyclo)} {pad 7 (toString f.nodes)} {pad 8 (toString f.bytes)} {f.name}"
  return out

def report (m : Module) (bytes : HMap String Nat) (top : Nat := 20) : String := Id.run do
  let mut fs : Array FnInfo := #[]
  let mut idx : HMap String Nat := {}
  for d in m.decls do
    match d with
    | .fdecl n ps rt b =>
      idx := idx.insert n fs.size
      fs := fs.push (analyzeDecl n ps rt b (bytes.getD n 0))
    | .extern .. => pure ()
  let roots := (m.entries ++ m.inits).push "main"
  let mut seen : Array Bool := arrReplicate fs.size false
  let mut work : Array Nat := #[]
  for r in roots do
    match idx.get? r with
    | some i => if !arrGetD seen i true then seen := arrSet seen i true; work := work.push i
    | none => pure ()
  for _ in [0:fs.size + 1] do
    match work.back? with
    | none => break
    | some i =>
      work := work.pop
      for c in (arrGetD fs i default).calls do
        match idx.get? c with
        | some j => if !arrGetD seen j true then seen := arrSet seen j true; work := work.push j
        | none => pure ()
  let dead := (arrZipIdx fs).filterMap fun (f, i) => if arrGetD seen i true then none else some f
  let totB := bytes.fold (fun n _ b => n + b) 0
  let mut out := #[s!"martel analyze: {fs.size} fdecls, {m.decls.size - fs.size} externs, {fs.size - dead.size} reachable, {dead.size} dead, {bytes.size} emitted fns, {totB} emitted bytes, {fs.foldl (fun n f => n + f.nodes) 0} IR nodes"]
  out := out ++ groupLines "exact structural clones (alpha-normalized vars, FNV-1a 64)" (groups fs (·.exact)) top
  let near := (groups fs (·.near)).filter fun g => (arrGetD g 0 default).nodes ≥ 4 && g.any fun f => f.exact != (arrGetD g 0 default).exact
  out := out ++ groupLines "near clones (alpha-normalized vars + literals erased, differing exact hash, ≥4 IR nodes)" near top
  out := out ++ rankLines "branch/cyclomatic complexity" fs (·.cyclo) top
  out := out ++ rankLines "IR instruction count" fs (·.nodes) top
  out := out ++ rankLines "emitted x86-64 bytes" fs (·.bytes) top
  out := out.push s!"== dead fdecls unreachable from main/entries/inits: {dead.size} ({dead.foldl (fun n f => n + f.nodes) 0} IR nodes)"
  for f in arrStableSort dead (fun a b => a.nodes > b.nodes) do
    out := out.push s!"  {pad 7 (toString f.nodes)} {f.name}"
  return String.intercalate "\n" out.toList ++ "\n"

end Martel.Analyze
