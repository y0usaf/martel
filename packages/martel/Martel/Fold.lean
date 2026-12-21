import Martel.Bits
import Martel.Compat
import Martel.LirAst

namespace Martel.Lir


structure FoldStats where
  constSites : Nat := 0
  aliases : Nat := 0
  merged : Nat := 0
  icfRounds : Nat := 0
  removed : Nat := 0
  deriving Inhabited

inductive Cls where
  | scalar
  | obj
  | other
  deriving BEq, Inhabited

def IrType.cls : IrType → Cls
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize => .scalar
  | .object | .tobject | .tagged => .obj
  | _ => .other

def CtorInfo.nullary (i : CtorInfo) : Bool :=
  i.size == 0 && i.usizeCnt == 0 && i.ssize == 0

def returnsVar : FnBody → UInt32 → Bool
  | .ret (.var r), v => r == v
  | _, _ => false

def boxMask : IrType → Option UInt64
  | .uint8 => some 0xff
  | .uint16 => some 0xffff
  | .uint32 => some 0xffffffff
  | _ => none

def boxedConst (var : UInt32) (lo : UInt64) : FnBody → Option (Cls × Expr)
  | .vdecl y ty2 (.box bt bx) r2 =>
    match boxMask bt with
    | some mask =>
      if bx == var && ty2.cls == .obj && returnsVar r2 y then some (.obj, .litNum (lo &&& mask) 0) else none
    | none => none
  | _ => none

def constOf : FnBody → Option (Cls × Expr)
  | .vdecl var ty e rest =>
    let c := ty.cls
    match e with
    | .litStr _ => if c == .obj && returnsVar rest var then some (c, e) else none
    | .ctor info _ =>
      if c == .obj && info.nullary && returnsVar rest var then some (c, .ctor info #[]) else none
    | .litNum lo hi =>
      if c != .other && returnsVar rest var then some (c, e)
      else if hi == 0 && c == .scalar then boxedConst var lo rest
      else none
    | _ => none
  | _ => none

def argsForward (args : Array Arg) (params : Array Param) : Bool :=
  args.size == params.size &&
    (args.zip params).all fun (a, p) => match a with
      | .var v => v == p.var
      | .erased => false

def aliasOf (params : Array Param) : FnBody → Option String
  | .vdecl var _ (.fap fn args) rest =>
    if returnsVar rest var && argsForward args params then some fn else none
  | _ => none

mutual
@[specialize] def Alt.mapE (f : IrType → Expr → Option Expr) : Alt → Alt × Nat
  | .ctor i b => let (b', n) := b.mapE f; (.ctor i b', n)
  | .dflt b => let (b', n) := b.mapE f; (.dflt b', n)

@[specialize] def FnBody.mapE (f : IrType → Expr → Option Expr) : FnBody → FnBody × Nat
  | .vdecl v t e r =>
    let (r', n) := r.mapE f
    match f t e with
    | some e' => (.vdecl v t e' r', n + 1)
    | none => (.vdecl v t e r', n)
  | .jdecl jp ps val r =>
    let (val', a) := val.mapE f
    let (r', b) := r.mapE f
    (.jdecl jp ps val' r', a + b)
  | .set v i a r => let (r', n) := r.mapE f; (.set v i a r', n)
  | .setTag v c r => let (r', n) := r.mapE f; (.setTag v c r', n)
  | .uset v i y r => let (r', n) := r.mapE f; (.uset v i y r', n)
  | .sset v n o y t r => let (r', k) := r.mapE f; (.sset v n o y t r', k)
  | .inc v n c p r => let (r', k) := r.mapE f; (.inc v n c p r', k)
  | .dec v n c p r => let (r', k) := r.mapE f; (.dec v n c p r', k)
  | .del v r => let (r', n) := r.mapE f; (.del v r', n)
  | .case tid v t alts =>
    let (as, n) := alts.foldl (fun acc a => let (a', k) := a.mapE f; (acc.1.push a', acc.2 + k))
      (Array.mkEmpty alts.size, 0)
    (.case tid v t as, n)
  | b => (b, 0)
end

mutual
@[specialize] def Alt.hasE (p : IrType → Expr → Bool) : Alt → Bool
  | .ctor _ b => b.hasE p
  | .dflt b => b.hasE p

@[specialize] def FnBody.hasE (p : IrType → Expr → Bool) : FnBody → Bool
  | .vdecl _ t e r => p t e || r.hasE p
  | .jdecl _ _ val r => val.hasE p || r.hasE p
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => r.hasE p
  | .case _ _ _ alts => alts.foldl (fun acc a => acc || a.hasE p) false
  | _ => false
end

mutual
def Alt.callees (acc : Array String) : Alt → Array String
  | .ctor _ b => b.callees acc
  | .dflt b => b.callees acc

def FnBody.callees (acc : Array String) : FnBody → Array String
  | .vdecl _ _ e r =>
    match e with
    | .fap fn _ | .pap fn _ => r.callees (acc.push fn)
    | _ => r.callees acc
  | .jdecl _ _ val r => r.callees (val.callees acc)
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => r.callees acc
  | .case _ _ _ alts => alts.foldl (fun a alt => alt.callees a) acc
  | _ => acc
end

@[specialize] def mapDeclBodies (decls : Array Decl) (f : IrType → Expr → Option Expr) : Array Decl × Nat :=
  decls.foldl (fun (acc, n) d => match d with
    | .fdecl name ps rt body =>
      if body.hasE (fun t e => (f t e).isSome) then
        let (b', k) := body.mapE f
        (acc.push (.fdecl name ps rt b'), n + k)
      else (acc.push d, n)
    | e => (acc.push e, n)) (Array.mkEmpty decls.size, 0)

def collectConsts (decls : Array Decl) (pinned : HSet String) : HMap String (Cls × Expr) :=
  decls.foldl (fun m d => match d with
    | .fdecl name ps _ body =>
      if ps.isEmpty && !pinned.contains name then
        match constOf body with
        | some k => m.insert name k
        | none => m
      else m
    | .extern .. => m) {}

def constStep (consts : HMap String (Cls × Expr)) (ty : IrType) : Expr → Option Expr
  | .fap fn args =>
    if args.isEmpty then
      match consts.get? fn with
      | some (c, k) => if ty.cls == c then some k else none
      | none => none
    else none
  | _ => none

def foldConstsLoop (pinned : HSet String) : Nat → Array Decl → Nat → Array Decl × Nat
  | 0, ds, t => (ds, t)
  | f + 1, ds, t =>
    let consts := collectConsts ds pinned
    if consts.isEmpty then (ds, t) else
    let (ds', n) := mapDeclBodies ds (constStep consts)
    if n == 0 then (ds, t) else foldConstsLoop pinned f ds' (t + n)

def foldConsts (decls : Array Decl) (pinned : HSet String) : Array Decl × Nat :=
  foldConstsLoop pinned (decls.size + 2) decls 0

def renameStep (m : HMap String String) (_ : IrType) : Expr → Option Expr
  | .fap fn args => (m.get? fn).map fun t => .fap t args
  | .pap fn args => (m.get? fn).map fun t => .pap t args
  | _ => none

def renameCalls (decls : Array Decl) (m : HMap String String) : Array Decl :=
  if m.isEmpty then decls else (mapDeclBodies decls (renameStep m)).1

def chaseAlias (direct : HMap String String) : Nat → String → HSet String → Option String
  | 0, _, _ => none
  | f + 1, to, seen =>
    match direct.get? to with
    | some nx => if seen.contains to then none else chaseAlias direct f nx (seen.insert to)
    | none => some to

def findAliases (decls : Array Decl) (pinned : HSet String) : HMap String String :=
  let arity : HMap String Nat := decls.foldl (fun m d => match d with
    | .fdecl name ps _ _ => m.insert name ps.size
    | .extern .. => m) {}
  let direct : HMap String String := decls.foldl (fun m d => match d with
    | .fdecl name ps _ body =>
      if pinned.contains name then m else
      match aliasOf ps body with
      | some to => if to != name && arity.get? to == some ps.size then m.insert name to else m
      | none => m
    | .extern .. => m) {}
  direct.fold (fun out src first =>
    match chaseAlias direct (direct.size + 2) first (({} : HSet String).insert src) with
    | some to => if to != src then out.insert src to else out
    | none => out) {}

structure DMap where
  dense : Array UInt32 := #[]
  big : HMap UInt32 UInt32 := {}
  count : Nat := 0
  base : Nat := 0

namespace DMap

def denseLimit : Nat := 8192

def code (m : DMap) (v : UInt32) : UInt32 × DMap :=
  let ⟨dense, big, count, base0⟩ := m
  let base := if count == 0 then v.toNat else base0
  let i := v.toNat - base
  if v.toNat ≥ base && i < denseLimit then
    let c := arrGetD dense i 0
    if c != 0 then (c - 1, ⟨dense, big, count, base⟩)
    else
      let n := count.toUInt32
      let d := if i < dense.size then dense
        else Id.run do
          let mut d := dense
          for _ in [d.size:i + 1] do
            d := d.push 0
          return d
      (n, ⟨aset d i (n + 1), big, count + 1, base⟩)
  else
    match big.get? v with
    | some c => (c, ⟨dense, big, count, base⟩)
    | none =>
      let n := count.toUInt32
      (n, ⟨dense, big.insert v n, count + 1, base⟩)

end DMap

structure Enc where
  out : ByteArray := ByteArray.emptyWithCapacity 256
  vars : DMap := {}
  jps : DMap := {}
  callees : Array UInt32 := #[]

namespace Enc

def u8 (e : Enc) (v : UInt8) : Enc := { e with out := e.out.push v }

@[inline] def baPushU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  b.push v.toUInt8 |>.push (v >>> 8).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 24).toUInt8

def u32 (e : Enc) (v : UInt32) : Enc := { e with out := baPushU32 e.out v }

def u64 (e : Enc) (v : UInt64) : Enc :=
  (e.u32 v.toUInt32).u32 (v >>> 32).toUInt32

def str (e : Enc) (s : String) : Enc :=
  let e := e.u32 s.utf8ByteSize.toUInt32
  { e with out := e.out ++ s.toUTF8 }

def var (e : Enc) (v : UInt32) : Enc :=
  let ⟨out, vars, jps, callees⟩ := e
  let (c, vars) := vars.code v
  Enc.mk (baPushU32 out c) vars jps callees

def jp (e : Enc) (v : UInt32) : Enc :=
  let ⟨out, vars, jps, callees⟩ := e
  let (c, jps) := jps.code v
  Enc.mk (baPushU32 out c) vars jps callees

def ty (e : Enc) : IrType → Enc
  | .float => e.u8 0
  | .uint8 => e.u8 1
  | .uint16 => e.u8 2
  | .uint32 => e.u8 3
  | .uint64 => e.u8 4
  | .usize => e.u8 5
  | .erased => e.u8 6
  | .object => e.u8 7
  | .tobject => e.u8 8
  | .float32 => e.u8 9
  | .tagged => e.u8 10
  | .void => e.u8 11
  | .struct fs => fs.foldl (fun a t => a.ty t) ((e.u8 12).u32 fs.size.toUInt32)
  | .union fs => fs.foldl (fun a t => a.ty t) ((e.u8 13).u32 fs.size.toUInt32)

def arg (e : Enc) : Arg → Enc
  | .erased => e.u8 0
  | .var v => (e.u8 1).var v

def args (e : Enc) (a : Array Arg) : Enc :=
  a.foldl (fun x y => x.arg y) (e.u32 a.size.toUInt32)

def ctor (e : Enc) (c : CtorInfo) : Enc :=
  (((e.u32 c.cidx).u32 c.size.toNat.toUInt32).u32 c.usizeCnt.toNat.toUInt32).u32 c.ssize.toNat.toUInt32

def callee (idx : HMap String UInt32) (e : Enc) (f : String) : Enc :=
  let ⟨out, vars, jps, callees⟩ := e
  match idx.get? f with
  | some c => Enc.mk (out.push 0) vars jps (callees.push c)
  | none => (Enc.mk (out.push 1) vars jps callees).str f

def expr (idx : HMap String UInt32) (e : Enc) : Expr → Enc
  | .ctor info a => ((e.u8 0).ctor info).args a
  | .reset n v => ((e.u8 1).u32 n.toNat.toUInt32).var v
  | .reuse slot info u a => (((((e.u8 2).var slot).ctor info).u8 (if u then 1 else 0))).args a
  | .proj i v => ((e.u8 3).u32 i.toNat.toUInt32).var v
  | .uproj i v => ((e.u8 4).u32 i.toNat.toUInt32).var v
  | .sproj n o v => (((e.u8 5).u32 n.toNat.toUInt32).u32 o.toNat.toUInt32).var v
  | .fap f a => ((e.u8 6).callee idx f).args a
  | .pap f a => ((e.u8 7).callee idx f).args a
  | .ap f a => ((e.u8 8).var f).args a
  | .box t v => ((e.u8 9).ty t).var v
  | .unbox v => (e.u8 10).var v
  | .litNum lo hi => ((e.u8 11).u64 lo).u64 hi
  | .litStr s => (e.u8 12).str s
  | .isShared v => (e.u8 13).var v

def flags (c p : Bool) : UInt8 := (if c then 1 else 0) ||| (if p then 2 else 0)

mutual
def alt (idx : HMap String UInt32) (e : Enc) : Alt → Enc
  | .ctor info b => body idx ((e.u8 0).ctor info) b
  | .dflt b => body idx (e.u8 1) b
  termination_by a => sizeOf a

def body (idx : HMap String UInt32) (e : Enc) : FnBody → Enc
  | .vdecl v t x r => body idx ((((e.u8 0).var v).ty t).expr idx x) r
  | .jdecl j ps val r =>
    let e := ps.foldl (fun a p => a.var p.var) (((e.u8 1).jp j).u32 ps.size.toUInt32)
    body idx (body idx e val) r
  | .set v i a r => body idx ((((e.u8 2).var v).u32 i.toNat.toUInt32).arg a) r
  | .setTag v c r => body idx (((e.u8 3).var v).u32 c) r
  | .uset v i y r => body idx ((((e.u8 4).var v).u32 i.toNat.toUInt32).var y) r
  | .sset v n o y t r => body idx ((((((e.u8 5).var v).u32 n.toNat.toUInt32).u32 o.toNat.toUInt32).var y).ty t) r
  | .inc v n c p r => body idx ((((e.u8 6).var v).u32 n).u8 (flags c p)) r
  | .dec v n c p r => body idx ((((e.u8 7).var v).u32 n).u8 (flags c p)) r
  | .del v r => body idx ((e.u8 8).var v) r
  | .case _ v t alts =>
    alts.foldl (fun a x => alt idx a x) ((((e.u8 9).var v).ty t).u32 alts.size.toUInt32)
  | .ret a => (e.u8 10).arg a
  | .jmp j a => (((e.u8 11).jp j)).args a
  | .unreachable => e.u8 12
  termination_by b => sizeOf b
end

end Enc

structure FDeclView where
  name : String
  params : Array Param
  retTy : IrType
  body : FnBody

def fdeclViews (decls : Array Decl) : Array FDeclView :=
  decls.foldl (fun acc d => match d with
    | .fdecl name params retTy body => acc.push { name, params, retTy, body }
    | .extern .. => acc) #[]

def refineClasses (callees : Array (Array UInt32)) (active : Array Nat) :
    Nat → Array UInt32 → Nat → Nat → Nat → Array UInt32 × Nat
  | 0, cls, _, _, r => (cls, r)
  | f + 1, cls, ncls, base, r =>
    let (table, next) := active.foldl (fun (tbl, nx) i =>
      let key := (arrGetD callees i #[]).foldl (fun k c => k.push (arrGetD cls c.toNat 0)) #[arrGetD cls i 0]
      match (tbl : HMap (Array UInt32) UInt32).get? key with
      | some c => (tbl, nx.push c)
      | none => (tbl.insert key tbl.size.toUInt32, nx.push tbl.size.toUInt32))
      (({} : HMap (Array UInt32) UInt32), (Array.mkEmpty active.size : Array UInt32))
    if table.size == ncls then (cls, r + 1) else
    let cls := (arrZip active next).foldl (fun c (i, k) => aset c i (base + k.toNat).toUInt32) cls
    refineClasses callees active f cls table.size (base + table.size) (r + 1)

def icf (decls : Array Decl) (pinned : HSet String) : HMap String String × Nat :=
  let fds := fdeclViews decls
  let indexOf : HMap String UInt32 :=
    (arrZipIdx fds).foldl (fun m (f, i) => m.insert f.name i.toUInt32) {}
  let (shapes, cls, callees) := fds.foldl (fun (shapes, cls, cs) f =>
    let e : Enc := if pinned.contains f.name then ({} : Enc).u8 1 |>.str f.name else ({} : Enc).u8 0
    let e := f.params.foldl (fun a p => a.var p.var) (e.u32 f.params.size.toUInt32)
    let e := Enc.body indexOf (e.ty f.retTy) f.body
    let key := e.out
    match (shapes : HMap ByteArray UInt32).get? key with
    | some c => (shapes, cls.push c, cs.push e.callees)
    | none => (shapes.insert key shapes.size.toUInt32, cls.push shapes.size.toUInt32, cs.push e.callees))
    (({} : HMap ByteArray UInt32), (#[] : Array UInt32), (#[] : Array (Array UInt32)))
  let counts := cls.foldl (fun c k => amod c k.toNat (· + 1)) (arrReplicate shapes.size 0)
  let active := (arrZipIdx cls).foldl (fun a (k, i) => if arrGetD counts k.toNat 0 ≥ 2 then a.push i else a) #[]
  let nAct := counts.foldl (fun n c => if c ≥ 2 then n + 1 else n) 0
  let (final, rounds) := refineClasses callees active (fds.size + 2) cls nAct shapes.size 0
  let (_, out) := (arrZip fds final).foldl (fun (rep, out) (f, c) =>
    match (rep : HMap UInt32 String).get? c with
    | some r => (rep, (out : HMap String String).insert f.name r)
    | none => (rep.insert c f.name, out)) (({} : HMap UInt32 String), ({} : HMap String String))
  (out, rounds)

def markLive (decls : Array Decl) (byName : HMap String Nat) : Nat → Array Bool → Array Nat → Array Bool
  | 0, live, _ => live
  | f + 1, live, stack =>
    match stack.back? with
    | none => live
    | some i =>
      let stack := stack.pop
      match decls[i]? with
      | some (.fdecl _ _ _ body) =>
        let (live, stack) := (body.callees #[]).foldl (fun (lv, st) fn =>
          match byName.get? fn with
          | some j => if arrGetD lv j true then (lv, st) else (aset lv j true, st.push j)
          | none => (lv, st)) (live, stack)
        markLive decls byName f live stack
      | _ => markLive decls byName f live stack

def dce (decls : Array Decl) (pinned : HSet String) : Array Decl × Nat :=
  let byName : HMap String Nat := (arrZipIdx decls).foldl (fun m (d, i) => match d with
    | .fdecl name .. => m.insert name i
    | .extern .. => m) {}
  let (live, stack) := pinned.fold (fun (lv, st) p =>
    match byName.get? p with
    | some i => if arrGetD lv i true then (lv, st) else (aset lv i true, st.push i)
    | none => (lv, st)) (arrReplicate decls.size false, (#[] : Array Nat))
  let live := markLive decls byName (decls.size + 1) live stack
  let kept := (arrZipIdx decls).foldl (fun acc (d, i) =>
    if !d.isFDecl || arrGetD live i false then acc.push d else acc) #[]
  (kept, decls.size - kept.size)

def defaultPins : Array String :=
  #["IO.FS.readBinFile"]

def foldModule (m : Module) (roots : Array String) : Module × FoldStats :=
  let pinned : HSet String := (roots ++ m.inits).foldl (fun s r => s.insert r) {}
  let (ds, constSites) := foldConsts m.decls pinned
  let aliases := findAliases ds pinned
  let ds := renameCalls ds aliases
  let (dups, icfRounds) := icf ds pinned
  let ds := renameCalls ds dups
  let (ds, removed) := dce ds pinned
  ({ m with decls := ds }, { constSites, aliases := aliases.size, merged := dups.size, icfRounds, removed })

end Martel.Lir
