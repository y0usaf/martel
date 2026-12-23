import Lean.Compiler.IR
import Lean.Environment
import Lean.DeclarationRange

namespace MartelExport.IrExport

open Lean

structure StrTable where
  map : Std.HashMap String UInt32 := {}
  names : Std.HashMap Name UInt32 := {}
  arr : Array String := #[]

def StrTable.intern (st : StrTable) (s : String) : UInt32 × StrTable :=
  match st.map.get? s with
  | some id => (id, st)
  | none =>
    let id : UInt32 := st.arr.size.toUInt32
    (id, { st with map := st.map.insert s id, arr := st.arr.push s })

structure Buf where
  bytes : ByteArray := ByteArray.empty
  strs : StrTable := {}

def Buf.u8 (b : Buf) (v : UInt8) : Buf :=
  { b with bytes := b.bytes.push v }

def Buf.u16 (b : Buf) (v : UInt16) : Buf :=
  let bs := b.bytes
    |>.push (v.toUInt8)
    |>.push ((v >>> 8).toUInt8)
  { b with bytes := bs }

def Buf.u32 (b : Buf) (v : UInt32) : Buf :=
  let bs := b.bytes
    |>.push (v.toUInt8)
    |>.push ((v >>> 8).toUInt8)
    |>.push ((v >>> 16).toUInt8)
    |>.push ((v >>> 24).toUInt8)
  { b with bytes := bs }

def Buf.u64 (b : Buf) (v : UInt64) : Buf :=
  let lo : UInt32 := v.toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  (b.u32 lo).u32 hi

def Buf.strId (b : Buf) (s : String) : Buf :=
  let (id, strs') := b.strs.intern s
  { b with strs := strs' }.u32 id

def Buf.nameId (b : Buf) (n : Name) : Buf :=
  match b.strs.names.get? n with
  | some id => b.u32 id
  | none =>
    let (id, strs) := b.strs.intern n.toString
    { b with strs := { strs with names := strs.names.insert n id } }.u32 id

mutual
def encTy : IR.IRType → Buf → Buf
  | .float, b => b.u8 0
  | .uint8, b => b.u8 1
  | .uint16, b => b.u8 2
  | .uint32, b => b.u8 3
  | .uint64, b => b.u8 4
  | .usize, b => b.u8 5
  | .erased, b => b.u8 6
  | .object, b => b.u8 7
  | .tobject, b => b.u8 8
  | .float32, b => b.u8 9
  | .tagged, b => b.u8 10
  | .void, b => b.u8 11
  | .struct _ ts, b => encTyList ts.toList ((b.u8 12).u16 ts.size.toUInt16)
  | .union _ ts, b => encTyList ts.toList ((b.u8 13).u16 ts.size.toUInt16)

def encTyList : List IR.IRType → Buf → Buf
  | [], b => b
  | t :: rest, b => encTyList rest (encTy t b)
end

def encArg (a : IR.Arg) (b : Buf) : Buf :=
  match a with
  | .erased => b.u8 0
  | .var v => (b.u8 1).u32 v.idx.toUInt32

def encArgs (args : Array IR.Arg) (b : Buf) : Buf :=
  args.foldl (fun acc a => encArg a acc) (b.u16 args.size.toUInt16)

def encParam (p : IR.Param) (b : Buf) : Buf :=
  encTy p.ty (((b.u32 p.x.idx.toUInt32).u8 (if p.borrow then 1 else 0)))

def encParams (ps : Array IR.Param) (b : Buf) : Buf :=
  ps.foldl (fun acc p => encParam p acc) (b.u16 ps.size.toUInt16)

def encCtor (ci : IR.CtorInfo) (b : Buf) : Buf :=
  ((((b.nameId ci.name).u32 ci.cidx.toUInt32).u16 ci.size.toUInt16).u16 ci.usize.toUInt16).u16 ci.ssize.toUInt16

def encExpr (e : IR.Expr) (b : Buf) : Buf :=
  match e with
  | .ctor ci args => encArgs args (encCtor ci (b.u8 0))
  | .reset n x => ((b.u8 1).u16 n.toUInt16).u32 x.idx.toUInt32
  | .reuse x ci updt args =>
    encArgs args (((encCtor ci ((b.u8 2).u32 x.idx.toUInt32)).u8 (if updt then 1 else 0)))
  | .proj i x => ((b.u8 3).u16 i.toUInt16).u32 x.idx.toUInt32
  | .uproj i x => ((b.u8 4).u16 i.toUInt16).u32 x.idx.toUInt32
  | .sproj n off x => (((b.u8 5).u16 n.toUInt16).u16 off.toUInt16).u32 x.idx.toUInt32
  | .fap f args => encArgs args ((b.u8 6).nameId f)
  | .pap f args => encArgs args ((b.u8 7).nameId f)
  | .ap x args => encArgs args ((b.u8 8).u32 x.idx.toUInt32)
  | .box ty x => (encTy ty (b.u8 9)).u32 x.idx.toUInt32
  | .unbox x => (b.u8 10).u32 x.idx.toUInt32
  | .lit (.num n) =>
    let lo : UInt64 := (n % (1 <<< 64)).toUInt64
    let hi : UInt64 := (n >>> 64).toUInt64
    ((b.u8 11).u64 lo).u64 hi
  | .lit (.str s) => (b.u8 12).strId s
  | .isShared x => (b.u8 13).u32 x.idx.toUInt32

mutual
def encBody : IR.FnBody → Buf → Buf
  | .vdecl x ty e rest, b =>
    encBody rest (encExpr e (encTy ty ((b.u8 0).u32 x.idx.toUInt32)))
  | .jdecl j ps v rest, b =>
    encBody rest (encBody v (encParams ps ((b.u8 1).u32 j.idx.toUInt32)))
  | .set x i y rest, b =>
    encBody rest (encArg y (((b.u8 2).u32 x.idx.toUInt32).u16 i.toUInt16))
  | .setTag x cidx rest, b =>
    encBody rest (((b.u8 3).u32 x.idx.toUInt32).u32 cidx.toUInt32)
  | .uset x i y rest, b =>
    encBody rest ((((b.u8 4).u32 x.idx.toUInt32).u16 i.toUInt16).u32 y.idx.toUInt32)
  | .sset x n off y ty rest, b =>
    encBody rest (encTy ty (((((b.u8 5).u32 x.idx.toUInt32).u16 n.toUInt16).u16 off.toUInt16).u32 y.idx.toUInt32))
  | .inc x n c p rest, b =>
    let fl : UInt8 := (if c then 1 else 0) ||| (if p then 2 else 0)
    encBody rest ((((b.u8 6).u32 x.idx.toUInt32).u32 n.toUInt32).u8 fl)
  | .dec x n c p rest, b =>
    let fl : UInt8 := (if c then 1 else 0) ||| (if p then 2 else 0)
    encBody rest ((((b.u8 7).u32 x.idx.toUInt32).u32 n.toUInt32).u8 fl)
  | .del x rest, b =>
    encBody rest ((b.u8 8).u32 x.idx.toUInt32)
  | .case tid x ty alts, b =>
    let b := (encTy ty (((b.u8 9).nameId tid).u32 x.idx.toUInt32)).u16 alts.size.toUInt16
    encAlts alts.toList b
  | .ret a, b => encArg a (b.u8 10)
  | .jmp j args, b => encArgs args ((b.u8 11).u32 j.idx.toUInt32)
  | .unreachable, b => b.u8 12

def encAlts : List IR.Alt → Buf → Buf
  | [], b => b
  | .ctor ci body :: rest, b => encAlts rest (encBody body (encCtor ci (b.u8 0)))
  | .default body :: rest, b => encAlts rest (encBody body (b.u8 1))
end

def encDecl (d : IR.Decl) (b : Buf) : Buf :=
  match d with
  | .fdecl f ps rty body _ =>
    encBody body (encTy rty (encParams ps ((b.u8 0).nameId f)))
  | .extern f ps rty _ =>
    encTy rty (encParams ps ((b.u8 1).nameId f))

mutual
def collectBodyCalls : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ e rest, acc =>
    let acc := match e with
      | .fap fn _ => acc.push fn
      | .pap fn _ => acc.push fn
      | _ => acc
    collectBodyCalls rest acc
  | .jdecl _ _ v rest, acc => collectBodyCalls rest (collectBodyCalls v acc)
  | .set _ _ _ rest, acc => collectBodyCalls rest acc
  | .setTag _ _ rest, acc => collectBodyCalls rest acc
  | .uset _ _ _ rest, acc => collectBodyCalls rest acc
  | .sset _ _ _ _ _ rest, acc => collectBodyCalls rest acc
  | .inc _ _ _ _ rest, acc => collectBodyCalls rest acc
  | .dec _ _ _ _ rest, acc => collectBodyCalls rest acc
  | .del _ rest, acc => collectBodyCalls rest acc
  | .case _ _ _ alts, acc => collectAltCalls alts.toList acc
  | .ret _, acc => acc
  | .jmp _ _, acc => acc
  | .unreachable, acc => acc

def collectAltCalls : List IR.Alt → Array Name → Array Name
  | [], acc => acc
  | .ctor _ body :: rest, acc => collectAltCalls rest (collectBodyCalls body acc)
  | .default body :: rest, acc => collectAltCalls rest (collectBodyCalls body acc)
end

mutual
def bodyWideLit : IR.FnBody → Bool
  | .vdecl _ _ (.lit (.num n)) rest => n >>> 128 != 0 || bodyWideLit rest
  | .vdecl _ _ _ rest => bodyWideLit rest
  | .jdecl _ _ v rest => bodyWideLit v || bodyWideLit rest
  | .set _ _ _ rest => bodyWideLit rest
  | .setTag _ _ rest => bodyWideLit rest
  | .uset _ _ _ rest => bodyWideLit rest
  | .sset _ _ _ _ _ rest => bodyWideLit rest
  | .inc _ _ _ _ rest => bodyWideLit rest
  | .dec _ _ _ _ rest => bodyWideLit rest
  | .del _ rest => bodyWideLit rest
  | .case _ _ _ alts => altsWideLit alts.toList
  | .ret _ => false
  | .jmp _ _ => false
  | .unreachable => false

def altsWideLit : List IR.Alt → Bool
  | [] => false
  | .ctor _ body :: rest => bodyWideLit body || altsWideLit rest
  | .default body :: rest => bodyWideLit body || altsWideLit rest
end

def parseName (s : String) : Name :=
  (s.splitOn ".").foldl (fun acc seg => if seg.isEmpty then acc else Name.str acc seg) Name.anonymous

def buildWire (entries : Array Name) (decls : Array IR.Decl) : ByteArray :=
  let entryBuf : Buf := entries.foldl (fun b n => b.nameId n) ({} : Buf)
  let bodyBuf : Buf := decls.foldl (fun b d => encDecl d b) { strs := entryBuf.strs }
  let hdr0 : Buf :=
    ({ bytes := "LIR1".toUTF8 } : Buf)
      |>.u32 bodyBuf.strs.arr.size.toUInt32
  let hdr1 : Buf := bodyBuf.strs.arr.foldl (fun b s =>
    let utf := s.toUTF8
    let b := b.u32 utf.size.toUInt32
    { b with bytes := b.bytes ++ utf }) hdr0
  let hdr2 := (hdr1.u32 entries.size.toUInt32)
  let withEntries := { hdr2 with bytes := hdr2.bytes ++ entryBuf.bytes }
  let withCount := withEntries.u32 decls.size.toUInt32
  withCount.bytes ++ bodyBuf.bytes

def buildWireInit (entries : Array Name) (decls : Array IR.Decl) (inits : Array Name) : ByteArray :=
  let entryBuf : Buf := entries.foldl (fun b n => b.nameId n) ({} : Buf)
  let bodyBuf : Buf := decls.foldl (fun b d => encDecl d b) { strs := entryBuf.strs }
  let initBuf : Buf := inits.foldl (fun b n => b.nameId n) { strs := bodyBuf.strs }
  let hdr0 : Buf :=
    ({ bytes := "LIR1".toUTF8 } : Buf)
      |>.u32 initBuf.strs.arr.size.toUInt32
  let hdr1 : Buf := initBuf.strs.arr.foldl (fun b s =>
    let utf := s.toUTF8
    let b := b.u32 utf.size.toUInt32
    { b with bytes := b.bytes ++ utf }) hdr0
  let hdr2 := (hdr1.u32 entries.size.toUInt32)
  let withEntries := { hdr2 with bytes := hdr2.bytes ++ entryBuf.bytes }
  let withCount := withEntries.u32 decls.size.toUInt32
  let tail : Buf := ({ bytes := "INIT".toUTF8 } : Buf).u32 inits.size.toUInt32
  withCount.bytes ++ bodyBuf.bytes ++ tail.bytes ++ initBuf.bytes

structure InitEntry where
  decl : Name
  initFn : Name
  line : Nat
  col : Nat
  ranged : Bool

def initEntryLt (a b : InitEntry) : Bool :=
  if a.ranged != b.ranged then a.ranged
  else if a.line != b.line then a.line < b.line
  else if a.col != b.col then a.col < b.col
  else Name.quickLt a.decl b.decl

def declPos (env : Environment) (n : Name) : Option Position :=
  match declRangeExt.find? (level := .exported) env n <|> declRangeExt.find? (level := .server) env n with
  | some r => some r.range.pos
  | none => none

def moduleInits (env : Environment) (modIdx : Nat) : Array InitEntry := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut out : Array InitEntry := #[]
  for attr in [builtinInitAttr, regularInitAttr] do
    let es := attr.ext.getModuleEntries env modIdx
    let es := es ++ (attr.ext.getModuleIREntries env modIdx).filter (!es.contains ·)
    for (decl, initFn) in es do
      if seen.contains decl then continue
      seen := seen.insert decl
      match declPos env decl with
      | some p => out := out.push { decl, initFn, line := p.line, col := p.column, ranged := true }
      | none => out := out.push { decl, initFn, line := 0, col := 0, ranged := false }
  return out.qsort initEntryLt

def valueInitBody (initFn : Name) (ty : IR.IRType) : IR.FnBody :=
  let r : IR.VarId := { idx := 1 }
  let v : IR.VarId := { idx := 2 }
  let e : IR.VarId := { idx := 3 }
  let m : IR.VarId := { idx := 4 }
  let u : IR.VarId := { idx := 5 }
  let u2 : IR.VarId := { idx := 6 }
  let okCi : IR.CtorInfo := { name := ``EStateM.Result.ok, cidx := 0, size := 2, usize := 0, ssize := 0 }
  let errCi : IR.CtorInfo := { name := ``EStateM.Result.error, cidx := 1, size := 2, usize := 0, ssize := 0 }
  let okBody : IR.FnBody :=
    if ty.isScalar then
      .vdecl u .object (.proj 0 r) <|
      .inc u 1 true false <|
      .dec r 1 true false <|
      .vdecl v ty (.unbox u) <|
      .dec u 1 true false <|
      .ret (.var v)
    else
      .vdecl v ty (.proj 0 r) <|
      .inc v 1 true false <|
      .dec r 1 true false <|
      .ret (.var v)
  let errBody : IR.FnBody :=
    .vdecl e .object (.proj 0 r) <|
    .inc e 1 true false <|
    .dec r 1 true false <|
    .vdecl m .object (.fap ``IO.Error.toString #[.var e]) <|
    .vdecl u2 .object (.fap ``panicCore #[.erased, .erased, .var m]) <|
    .unreachable
  .vdecl r .object (.fap initFn #[.erased]) <|
  .case ``EStateM.Result r .object #[.ctor okCi okBody, .ctor errCi errBody]

def exportProviders (env : Environment) : Std.HashMap String Name := Id.run do
  let mut m : Std.HashMap String Name := {}
  for modIdx in [0:env.header.moduleNames.size] do
    for (n, sym) in exportAttr.ext.getModuleEntries env modIdx do
      m := m.insert sym.toString n
  return m

def forwardBody (target : Name) (ps tps : Array IR.Param) (ty : IR.IRType) : IR.FnBody :=
  let r : IR.VarId := { idx := ps.foldl (fun m p => max m p.x.idx) 0 + 1 }
  let pairs := ps.zip (tps.extract 0 ps.size)
  let post := pairs.foldr (fun (p, t) b =>
    if !p.borrow && t.borrow && p.ty.isObj then .dec p.x 1 true false b else b) (.ret (.var r))
  let call : IR.FnBody := .vdecl r ty (.fap target (ps.map fun p => .var p.x)) post
  pairs.foldr (fun (p, t) b =>
    if p.borrow && !t.borrow && p.ty.isObj then .inc p.x 1 true false b else b) call

structure Cli where
  mods : Array Name := #[]
  entries : Array Name := #[]
  out : String := ""
  withInits : Bool := false

def parseCli : List String → Cli → Except String Cli
  | [], acc => .ok acc
  | "--module" :: m :: rest, c => parseCli rest { c with mods := c.mods.push (parseName m) }
  | "--entry" :: e :: rest, c => parseCli rest { c with entries := c.entries.push (parseName e) }
  | "-o" :: o :: rest, c => parseCli rest { c with out := o }
  | "--with-inits" :: rest, c => parseCli rest { c with withInits := true }
  | other :: _, _ => .error s!"unknown argument: {other}"

def runExport (args : List String) : IO UInt32 := do
  match parseCli args {} with
  | .error e =>
    IO.eprintln s!"martel-ir-export: {e}"
    return 1
  | .ok cli =>
    let mods := cli.mods
    let entries := cli.entries
    let outPath := cli.out
    if mods.isEmpty || entries.isEmpty || outPath.isEmpty then
      IO.eprintln "usage: martel-ir-export --module <Mod> [--module ...] --entry <Fn> [--entry ...] [--with-inits] -o <out.lir>"
      return 1
    let given := ((← IO.getEnv "LEAN_PATH").map System.SearchPath.parse).getD []
    initSearchPath (← findSysroot) (given ++ [(← IO.appDir) / ".." / "lib" / "lean"])
    let imports := mods.map fun m => ({ module := m : Import })
    let env ← importModules imports {}
    let mut inits : Array Name := #[]
    let mut valueInits : Std.HashMap Name Name := {}
    if cli.withInits then
      for modIdx in [0:env.header.moduleNames.size] do
        for ie in moduleInits env modIdx do
          if ie.initFn.isAnonymous then
            inits := inits.push ie.decl
          else
            valueInits := valueInits.insert ie.decl ie.initFn
            inits := inits.push ie.decl
    let providers := exportProviders env
    let mut visited : Std.HashSet Name := {}
    let mut queue : Array Name := (entries ++ inits).push `IO.Error.toString
    let mut decls : Array IR.Decl := #[]
    let mut qi : Nat := 0
    while qi < queue.size do
      let n := queue[qi]!
      qi := qi + 1
      if visited.contains n then continue
      visited := visited.insert n
      match IR.findEnvDecl env n with
      | some (.fdecl f ps ty body info) =>
        let body := match valueInits.get? f with
          | some initFn => if ps.isEmpty then valueInitBody initFn ty else body
          | none => body
        if bodyWideLit body then
          IO.eprintln s!"martel-ir-export: {f} has a Nat literal ≥ 2^128, which LIR cannot encode"
          return 1
        decls := decls.push (.fdecl f ps ty body info)
        for c in collectBodyCalls body #[] do
          if !visited.contains c then queue := queue.push c
      | some d@(.extern f ps ty _) =>
        let prov := (getExternNameFor env `c f).bind providers.get?
        match prov with
        | some p =>
          match IR.findEnvDecl env p with
          | some td =>
            decls := decls.push (.fdecl f ps ty (forwardBody p ps td.params ty) {})
            if !visited.contains p then queue := queue.push p
          | none => decls := decls.push d
        | none => decls := decls.push d
      | none =>
        IO.eprintln s!"martel-ir-export: missing IR decl {n}"
        return 1
    let wire := if cli.withInits then buildWireInit entries decls inits else buildWire entries decls
    IO.FS.writeBinFile outPath wire
    let nFdecl := decls.foldl (fun c d => match d with | .fdecl .. => c + 1 | .extern .. => c) 0
    let nExtern := decls.size - nFdecl
    if cli.withInits then
      IO.println s!"exported {outPath}: {nFdecl} fdecls, {nExtern} externs, {inits.size} inits, {wire.size} bytes"
    else
      IO.println s!"exported {outPath}: {nFdecl} fdecls, {nExtern} externs, {wire.size} bytes"
    return 0

end MartelExport.IrExport

def main (args : List String) : IO UInt32 :=
  MartelExport.IrExport.runExport args
