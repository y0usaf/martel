import Martel.Compat
import Martel.LirAst
import Martel.Fold
import Martel.Layout
import Martel.Ir
import Martel.Opt
import Martel.Builder
import Martel.Runtime
import Martel.RtIo
import Martel.Externs
import Martel.RtFast

namespace Martel.LeanIr

open Martel.Ir Martel.Lir Bld

def isScalarIrTy : IrType → Bool
  | .uint8 | .uint16 | .uint32 | .uint64 | .usize => true
  | _ => false

def isObjIrTy : IrType → Bool
  | .object | .tobject | .tagged => true
  | _ => false

def loadKindOf : IrType → LoadKind
  | .uint8 => .u8
  | .uint16 => .u16
  | .uint32 | .float32 => .u32
  | _ => .i64

def storeKindOf : IrType → StoreKind
  | .uint8 => .u8
  | .uint16 => .u16
  | .uint32 | .float32 => .u32
  | _ => .i64

def lowerExternWrapper (name : String) (params : Array Param) (rt : RtIds) : Except String IrFunc :=
  let (res, b) := (do
    let mut pVregs : Array VReg := Array.mkEmpty params.size
    let mut pSig : Array (VReg × Ty) := Array.mkEmpty params.size
    for _ in [0:params.size] do
      let v ← allocI64
      pVregs := pVregs.push v
      pSig := pSig.push (v, .i64)
    match ← emitExternCall name pVregs rt with
    | .error e => pure (Except.error e)
    | .ok r =>
      ret r
      pure (Except.ok pSig)).run {}
  match res with
  | .error e => .error e
  | .ok pSig =>
    .ok { params := pSig, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys,
          insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

structure ByteCountPat where
  bufI : Nat
  targetI : Nat
  idxI : Nat
  lenI : Nat
  accI : Nat

def findParamPosGo (params : Array Param) (v : UInt32) (i : Nat) : Nat → Option Nat
  | 0 => none
  | f + 1 =>
    if (arrGetD params i default).var == v then some i
    else findParamPosGo params v (i + 1) f

def paramPos (params : Array Param) (v : UInt32) : Option Nat :=
  findParamPosGo params v 0 params.size

def findCtorAlt (alts : Array Alt) (cidx : UInt32) (i : Nat) : Nat → Option FnBody
  | 0 => none
  | f + 1 =>
    match arrGetD alts i (.dflt .unreachable) with
    | .ctor info b => if info.cidx == cidx then some b else findCtorAlt alts cidx (i + 1) f
    | .dflt _ => findCtorAlt alts cidx (i + 1) f

def ctorAlt? (alts : Array Alt) (cidx : UInt32) : Option FnBody :=
  findCtorAlt alts cidx 0 alts.size

def argVar? : Arg → Option UInt32
  | .var v => some v
  | .erased => none

def checkRecArg (recArgs : Array Arg) (i : Nat) (want : UInt32) : Bool :=
  argVar? (arrGetD recArgs i .erased) == some want

def tryMatchByteCount (name : String) (params : Array Param) (body : FnBody) : Option ByteCountPat := do
  if params.size != 5 then failure
  let (jpId, jpParam, jpVal, afterJp) ← match body with
    | .jdecl jp jps val rest =>
      if jps.size == 1 then some (jp, (arrGetD jps 0 default).var, val, rest) else none
    | _ => none
  let (idxVar, idxNext, recArgs) ← match jpVal with
    | .vdecl v1 _ (.litNum 1 0) (.vdecl v2 _ (.fap fun1 args1) (.vdecl v3 _ (.fap rf rargs) (.ret (.var rv)))) =>
      if fun1 == "USize.add" && args1.size == 2 && rf == name && rargs.size == 5 && rv == v3 then
        match argVar? (arrGetD args1 0 .erased), argVar? (arrGetD args1 1 .erased) with
        | some a0, some a1 => if a1 == v1 then some (a0, v2, rargs) else none
        | _, _ => none
      else none
    | _ => none
  let (cmpV, lenVar, caseB) ← match afterJp with
    | .vdecl var _ (.fap fun2 args2) rest =>
      if fun2 == "USize.decLt" && args2.size == 2 then
        match argVar? (arrGetD args2 0 .erased), argVar? (arrGetD args2 1 .erased) with
        | some a0, some a1 => if a0 == idxVar then some (var, a1, rest) else none
        | _, _ => none
      else none
    | _ => none
  let alts ← match caseB with
    | .case _ var _ alts => if var == cmpV && alts.size == 2 then some alts else none
    | _ => none
  let falseBody ← ctorAlt? alts 0
  let trueBody ← ctorAlt? alts 1
  let accVar ← match falseBody with
    | .ret (.var v) => some v
    | _ => none
  let (bufVar, targetVar, eqV, innerCase) ← match trueBody with
    | .vdecl vb _ (.fap f1 a1) (.vdecl ve _ (.fap f2 a2) r2) =>
      if f1 == "ByteArray.uget" && a1.size ≥ 2 && f2 == "UInt8.decEq" && a2.size == 2 then
        match argVar? (arrGetD a1 0 .erased), argVar? (arrGetD a1 1 .erased),
              argVar? (arrGetD a2 0 .erased), argVar? (arrGetD a2 1 .erased) with
        | some bv, some iv, some e0, some e1 =>
          if iv == idxVar && e0 == vb then some (bv, e1, ve, r2) else none
        | _, _, _, _ => none
      else none
    | _ => none
  let ialts ← match innerCase with
    | .case _ var _ ialts => if var == eqV && ialts.size == 2 then some ialts else none
    | _ => none
  let ifalse ← ctorAlt? ialts 0
  let itrue ← ctorAlt? ialts 1
  match ifalse with
  | .jmp jp jargs =>
    if jp != jpId || jargs.size != 1 || argVar? (arrGetD jargs 0 .erased) != some accVar then failure
  | _ => failure
  match itrue with
  | .vdecl v1 _ (.litNum 1 0) (.vdecl v2 _ (.fap fun3 args3) (.jmp jp ja)) =>
    if fun3 != "USize.add" || args3.size != 2
      || argVar? (arrGetD args3 0 .erased) != some accVar
      || argVar? (arrGetD args3 1 .erased) != some v1
      || jp != jpId || ja.size != 1
      || argVar? (arrGetD ja 0 .erased) != some v2 then failure
  | _ => failure
  let bufI ← paramPos params bufVar
  let targetI ← paramPos params targetVar
  let idxI ← paramPos params idxVar
  let lenI ← paramPos params lenVar
  let accI ← paramPos params accVar
  if !checkRecArg recArgs bufI bufVar || !checkRecArg recArgs targetI targetVar
    || !checkRecArg recArgs idxI idxNext || !checkRecArg recArgs lenI lenVar
    || !checkRecArg recArgs accI jpParam then failure
  some { bufI, targetI, idxI, lenI, accI }

def emitAvx512ByteCount (params : Array Param) (pat : ByteCountPat) : IrFunc :=
  mkFn .i64 do
    let mut pSig : Array (VReg × Ty) := Array.mkEmpty params.size
    let mut pVregs : Array VReg := Array.mkEmpty params.size
    for _ in [0:params.size] do
      let v ← allocI64
      pVregs := pVregs.push v
      pSig := pSig.push (v, .i64)
    let bufR := arrGetD pVregs pat.bufI VReg.none
    let targetR := arrGetD pVregs pat.targetI VReg.none
    let idxR := arrGetD pVregs pat.idxI VReg.none
    let lenR := arrGetD pVregs pat.lenI VReg.none
    let accR := arrGetD pVregs pat.accI VReg.none
    let dataPtr ← ibinImm .add bufR 24
    let vTarget ← alloc .v64u8
    emit (.un vTarget .vsplat64U8 targetR)
    let idx ← allocI64
    let acc ← allocI64
    mov idx idxR
    mov acc accR
    let lblVec256 ← freshLbl
    let lblVec64 ← freshLbl
    let lblTail ← freshLbl
    let lblDone ← freshLbl
    let lim256 ← ibinImm .sub lenR 256
    brCmpImm .ult lenR 256 lblVec64
    setDepth 1
    label lblVec256
    brCmp .ugt idx lim256 lblVec64
    for lane in [0:4] do
      let v ← alloc .v64u8
      emit (.load v .v64U8 { base := dataPtr, index := idx, disp := I32.ofInt (lane * 64), scale := 1 })
      let km ← alloc .k64
      emit (.vcmpEq64U8 km v vTarget)
      let pc ← un .kpopcnt km
      let accN ← ibin .add acc pc
      mov acc accN
    let idx256 ← ibinImm .add idx 256
    mov idx idx256
    jmp lblVec256
    label lblVec64
    brCmpImm .ult lenR 64 lblTail
    let lim64 ← ibinImm .sub lenR 64
    let lblV64L ← freshLbl
    label lblV64L
    brCmp .ugt idx lim64 lblTail
    let v ← alloc .v64u8
    emit (.load v .v64U8 { base := dataPtr, index := idx, disp := 0, scale := 1 })
    let km ← alloc .k64
    emit (.vcmpEq64U8 km v vTarget)
    let pc ← un .kpopcnt km
    let accN ← ibin .add acc pc
    mov acc accN
    let idx64 ← ibinImm .add idx 64
    mov idx idx64
    jmp lblV64L
    label lblTail
    brCmp .uge idx lenR lblDone
    let bByte ← loadIdx .u8 dataPtr idx 1 0
    let eq ← icmp .eq bByte targetR
    let accT ← ibin .add acc eq
    mov acc accT
    let idx1 ← ibinImm .add idx 1
    mov idx idx1
    jmp lblTail
    setDepth 0
    label lblDone
    ret acc
    pure pSig

structure ByteFindPat where
  bufI : Nat
  targetI : Nat
  idxI : Nat
  lenI : Nat

def tryMatchByteFind (name : String) (params : Array Param) (body : FnBody) : Option ByteFindPat := do
  if params.size != 4 then failure
  let (cmpV, idxVar, lenVar, caseB) ← match body with
    | .vdecl var _ (.fap fun1 args1) rest =>
      if fun1 == "USize.decLt" && args1.size == 2 then
        match argVar? (arrGetD args1 0 .erased), argVar? (arrGetD args1 1 .erased) with
        | some a0, some a1 => some (var, a0, a1, rest)
        | _, _ => none
      else none
    | _ => none
  let alts ← match caseB with
    | .case _ var _ alts => if var == cmpV && alts.size == 2 then some alts else none
    | _ => none
  let falseBody ← ctorAlt? alts 0
  let trueBody ← ctorAlt? alts 1
  match falseBody with
  | .ret (.var v) => if v != lenVar then failure
  | _ => failure
  let (bufVar, targetVar, eqV, innerCase) ← match trueBody with
    | .vdecl vb _ (.fap f1 a1) (.vdecl ve _ (.fap f2 a2) r2) =>
      if f1 == "ByteArray.uget" && a1.size ≥ 2 && f2 == "UInt8.decEq" && a2.size == 2 then
        match argVar? (arrGetD a1 0 .erased), argVar? (arrGetD a1 1 .erased),
              argVar? (arrGetD a2 0 .erased), argVar? (arrGetD a2 1 .erased) with
        | some bv, some iv, some e0, some e1 =>
          if iv == idxVar && e0 == vb then some (bv, e1, ve, r2) else none
        | _, _, _, _ => none
      else none
    | _ => none
  let ialts ← match innerCase with
    | .case _ var _ ialts => if var == eqV && ialts.size == 2 then some ialts else none
    | _ => none
  let ifalse ← ctorAlt? ialts 0
  let itrue ← ctorAlt? ialts 1
  match itrue with
  | .ret (.var v) => if v != idxVar then failure
  | _ => failure
  let (idxNext, recArgs) ← match ifalse with
    | .vdecl v1 _ (.litNum 1 0) (.vdecl v2 _ (.fap fun2 args2) (.vdecl v3 _ (.fap rf rargs) (.ret (.var rv)))) =>
      if fun2 == "USize.add" && args2.size == 2
        && argVar? (arrGetD args2 0 .erased) == some idxVar
        && argVar? (arrGetD args2 1 .erased) == some v1
        && rf == name && rargs.size == 4 && rv == v3 then
        some (v2, rargs)
      else none
    | _ => none
  let bufI ← paramPos params bufVar
  let targetI ← paramPos params targetVar
  let idxI ← paramPos params idxVar
  let lenI ← paramPos params lenVar
  if !checkRecArg recArgs bufI bufVar || !checkRecArg recArgs targetI targetVar
    || !checkRecArg recArgs idxI idxNext || !checkRecArg recArgs lenI lenVar then failure
  some { bufI, targetI, idxI, lenI }

def emitAvx512ByteFind (params : Array Param) (pat : ByteFindPat) : IrFunc :=
  mkFn .i64 do
    let mut pSig : Array (VReg × Ty) := Array.mkEmpty params.size
    let mut pVregs : Array VReg := Array.mkEmpty params.size
    for _ in [0:params.size] do
      let v ← allocI64
      pVregs := pVregs.push v
      pSig := pSig.push (v, .i64)
    let bufR := arrGetD pVregs pat.bufI VReg.none
    let targetR := arrGetD pVregs pat.targetI VReg.none
    let idxR := arrGetD pVregs pat.idxI VReg.none
    let lenR := arrGetD pVregs pat.lenI VReg.none
    let dataPtr ← ibinImm .add bufR 24
    let vTarget ← alloc .v64u8
    emit (.un vTarget .vsplat64U8 targetR)
    let idx ← allocI64
    mov idx idxR
    let lblVec64 ← freshLbl
    let lblHit ← freshLbl
    let lblTail ← freshLbl
    let lblNotfound ← freshLbl
    brCmpImm .ult lenR 64 lblTail
    let lim64 ← ibinImm .sub lenR 64
    let maskHit ← allocI64
    setDepth 1
    label lblVec64
    brCmp .ugt idx lim64 lblTail
    let v ← alloc .v64u8
    emit (.load v .v64U8 { base := dataPtr, index := idx, disp := 0, scale := 1 })
    let km ← alloc .k64
    emit (.vcmpEq64U8 km v vTarget)
    let bits ← un .kToI64 km
    mov maskHit bits
    brCmpImm .ne maskHit 0 lblHit
    let idx64 ← ibinImm .add idx 64
    mov idx idx64
    jmp lblVec64
    setDepth 0
    label lblHit
    let tz ← un .tzcnt maskHit
    let found ← ibin .add idx tz
    ret found
    setDepth 1
    label lblTail
    brCmp .uge idx lenR lblNotfound
    let bByte ← loadIdx .u8 dataPtr idx 1 0
    let lblTmatch ← freshLbl
    brCmp .eq bByte targetR lblTmatch
    let idx1 ← ibinImm .add idx 1
    mov idx idx1
    jmp lblTail
    setDepth 0
    label lblTmatch
    ret idx
    label lblNotfound
    ret lenR
    pure pSig

structure LowerEnv where
  fnName : String
  paramVregs : Array VReg
  selfEntryLbl : Option UInt32
  memoEpilogue : Option (UInt32 × VReg)
  fnIds : HMap String UInt32
  fnArities : HMap String Nat
  rt : RtIds

structure LowerState where
  b : IrBld
  vars : HMap UInt32 VReg
  jps : HMap UInt32 (UInt32 × Array VReg)
  deferred : Array (UInt32 × FnBody)
  ro : RodataPool

abbrev LowerM := ReaderT LowerEnv (EStateM String LowerState)

@[inline] def liftBld {α : Type} (m : BldM α) : LowerM α := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  let (r, b') := m.run b
  .ok r ⟨b', vars, jps, deferred, ro⟩

def evalArg (arg : Arg) : LowerM VReg := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  match arg with
  | .erased =>
    let (r, b') := (cI64 1).run b
    .ok r ⟨b', vars, jps, deferred, ro⟩
  | .var v =>
    match vars.get? v with
    | some vr => .ok vr ⟨b, vars, jps, deferred, ro⟩
    | none =>
      let (r, b') := (cI64 1).run b
      .ok r ⟨b', vars, jps, deferred, ro⟩

def internStrM (s : String) : LowerM UInt32 := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  let (off, ro') := ro.internLeanString s
  .ok off ⟨b, vars, jps, deferred, ro'⟩

def internBigIntM (lo hi : UInt64) : LowerM UInt32 := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  let (off, ro') := ro.internBigInt lo hi
  .ok off ⟨b, vars, jps, deferred, ro'⟩

def setVarM (v : UInt32) (vr : VReg) : LowerM Unit := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  .ok () ⟨b, vars.insert v vr, jps, deferred, ro⟩

def addJpM (jp : UInt32) (lbl : UInt32) (jv : Array VReg) (val : FnBody) : LowerM Unit := fun _ st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  .ok () ⟨b, vars, jps.insert jp (lbl, jv), deferred.push (lbl, val), ro⟩

def getJpM (jp : UInt32) : LowerM (UInt32 × Array VReg) := fun env st =>
  let ⟨b, vars, jps, deferred, ro⟩ := st
  match jps.get? jp with
  | some p => .ok p ⟨b, vars, jps, deferred, ro⟩
  | none => .error s!"unknown jp {jp} in {env.fnName}" ⟨b, vars, jps, deferred, ro⟩

def emitCtorM (info : CtorInfo) (args : Array Arg) : LowerM VReg := do
  let env ← read
  if info.size == 0 && info.usizeCnt == 0 && info.ssize == 0 then
    liftBld (cI64 ((info.cidx.toNat * 2) + 1))
  else
    let sAligned : Int := ((info.ssize.toNat + 7) / 8) * 8
    let total : Int := 8 + 8 * (info.size.toNat + info.usizeCnt.toNat) + sAligned
    let ptr ← liftBld (emitAllocCtor env.rt info.cidx.toNat info.size.toNat total)
    for i in [0:args.size] do
      let av ← evalArg (arrGetD args i .erased)
      liftBld (store .i64 ptr (8 + i * 8) av)
    pure ptr

def lowerExprM (destTy : IrType) (expr : Expr) : LowerM VReg := do
  let env ← read
  match expr with
  | .ctor info args => emitCtorM info args
  | .reset n var =>
    let v ← evalArg (.var var)
    let cn ← liftBld (cI64 n.toNat)
    liftBld (call env.rt.reset #[v, cn])
  | .reuse slot info updtHeader args =>
    let sv ← evalArg (.var slot)
    let out ← liftBld allocI64
    let lblAlloc ← liftBld freshLbl
    let lblFill ← liftBld freshLbl
    liftBld (brCmpImm .eq sv 0 lblAlloc)
    if updtHeader then
      liftBld (storeImm .u8 sv 6 info.size.toNat)
      liftBld (storeImm .u8 sv 7 info.cidx.toNat)
    liftBld (mov out sv)
    liftBld (jmp lblFill)
    liftBld (label lblAlloc)
    let sAligned : Int := ((info.ssize.toNat + 7) / 8) * 8
    let total : Int := 8 + 8 * (info.size.toNat + info.usizeCnt.toNat) + sAligned
    let fresh ← liftBld (emitAllocCtor env.rt info.cidx.toNat info.size.toNat total)
    liftBld (mov out fresh)
    liftBld (label lblFill)
    for i in [0:args.size] do
      let av ← evalArg (arrGetD args i .erased)
      liftBld (store .i64 out (8 + i * 8) av)
    pure out
  | .proj idx var =>
    let v ← evalArg (.var var)
    liftBld (load .i64 v (8 + idx.toNat * 8))
  | .uproj idx var =>
    let v ← evalArg (.var var)
    liftBld (load .i64 v (8 + idx.toNat * 8))
  | .sproj n off var =>
    let v ← evalArg (.var var)
    let disp : Int := 8 + n.toNat * 8 + off.toNat
    liftBld (load (loadKindOf destTy) v disp)
  | .fap fn args =>
    let mut av : Array VReg := Array.mkEmpty args.size
    for i in [0:args.size] do
      av := av.push (← evalArg (arrGetD args i .erased))
    match env.fnIds.get? fn with
    | some fid => liftBld (call fid av)
    | none =>
      match ← liftBld (emitExternCall fn av env.rt) with
      | .ok r => pure r
      | .error e => throw e
  | .pap fn args =>
    let fid ← match env.fnIds.get? fn with
      | some id => pure id
      | none => throw s!"pap missing target fn {fn}"
    let arity := env.fnArities.getD fn args.size
    let nf := args.size
    let bytes ← liftBld (cI64 (16 + nf * 8))
    let c ← liftBld (call env.rt.alloc #[bytes])
    liftBld (storeImm .u32 c 0 1)
    liftBld (storeImm .u16 c 4 nf)
    liftBld (storeImm .u8 c 6 arity)
    liftBld (storeImm .u8 c 7 tagClosure.toNat)
    let fp ← liftBld (leaFunc fid)
    liftBld (store .i64 c 8 fp)
    for i in [0:args.size] do
      let av ← evalArg (arrGetD args i .erased)
      liftBld (store .i64 c (16 + i * 8) av)
    pure c
  | .ap fn args =>
    let mut cur ← evalArg (.var fn)
    let mut av : Array VReg := Array.mkEmpty args.size
    for i in [0:args.size] do
      av := av.push (← evalArg (arrGetD args i .erased))
    let rec go (cur : VReg) (pos : Nat) : Nat → LowerM VReg
      | 0 => pure cur
      | f + 1 =>
        if pos ≥ av.size then pure cur
        else do
          let chunk := Nat.min (av.size - pos) 8
          let mut cargs : Array VReg := Array.mkEmpty (chunk + 1)
          cargs := cargs.push cur
          for k in [0:chunk] do
            cargs := cargs.push (arrGetD av (pos + k) VReg.none)
          let aid := arrGetD env.rt.apply (chunk - 1) 0
          let cur1 ← liftBld (call aid cargs)
          go cur1 (pos + chunk) f
    go cur 0 av.size
  | .box ty var =>
    let v ← evalArg (.var var)
    match ty with
    | .uint64 | .usize | .float =>
      let p ← liftBld (emitAllocCtor env.rt 0 0 16)
      liftBld (store .i64 p 8 v)
      pure p
    | .uint8 =>
      let m ← liftBld (ibinImm .and v 0xff)
      let s ← liftBld (ibinImm .shl m 1)
      liftBld (ibinImm .or s 1)
    | .uint16 =>
      let m ← liftBld (ibinImm .and v 0xffff)
      let s ← liftBld (ibinImm .shl m 1)
      liftBld (ibinImm .or s 1)
    | .uint32 =>
      let m ← liftBld (un .zeroExt32 v)
      let s ← liftBld (ibinImm .shl m 1)
      liftBld (ibinImm .or s 1)
    | .float32 =>
      let p ← liftBld (emitAllocCtor env.rt 0 0 16)
      liftBld (store .u32 p 8 v)
      pure p
    | _ => pure v
  | .unbox var =>
    let v ← evalArg (.var var)
    match destTy with
    | .uint64 | .usize | .float => liftBld (load .i64 v 8)
    | .float32 => liftBld (load .u32 v 8)
    | .uint8 | .uint16 | .uint32 => liftBld (ibinImm .ushr v 1)
    | _ => pure v
  | .litNum lo hi =>
    if isScalarIrTy destTy then
      liftBld (cU64 lo)
    else if hi == 0 && lo < 0x8000000000000000 then
      liftBld (cU64 ((lo <<< 1) ||| 1))
    else
      let off ← internBigIntM lo hi
      liftBld (leaRodata off)
  | .litStr s =>
    let off ← internStrM s
    liftBld (leaRodata off)
  | .isShared var =>
    let v ← evalArg (.var var)
    liftBld do
      let out ← cI64 1
      let lDone ← freshLbl
      brCmpImm .eq v 0 lDone
      brTestImm v 1 false lDone
      let rc ← load .u32 v 0
      brCmpImm .ne rc 1 lDone
      let z ← cI64 0
      mov out z
      label lDone
      pure out

def emitCaseTree (tag : VReg) (items : Array (Nat × UInt32)) (fallLbl : UInt32) : Nat → Nat → Nat → BldM Unit
  | 0, _, _ => jmp fallLbl
  | fuel + 1, lo, hi =>
    if hi - lo ≤ 4 then do
      for k in [lo:hi] do
        let (c, l) := arrGetD items k (0, 0)
        brCmpImm .eq tag c l
      jmp fallLbl
    else do
      let mid := (lo + hi) / 2
      let lR ← freshLbl
      brCmpImm .uge tag (arrGetD items mid (0, 0)).1 lR
      emitCaseTree tag items fallLbl fuel lo mid
      label lR
      emitCaseTree tag items fallLbl fuel mid hi

def lowerBodyM : Nat → FnBody → LowerM Unit
  | 0, _ => throw "lowerBodyM: depth exceeded"
  | fuel + 1, body => do
    let env ← read
    match body with
    | .vdecl var ty expr rest =>
      let tailHit := match env.selfEntryLbl, expr, rest with
        | some entryLbl, .fap fn args, .ret (.var rv) =>
          if fn == env.fnName && rv == var && args.size == env.paramVregs.size then
            some (entryLbl, args)
          else none
        | _, _, _ => none
      match tailHit with
      | some (entryLbl, args) =>
        let mut tmps : Array VReg := Array.mkEmpty args.size
        for i in [0:args.size] do
          let av ← evalArg (arrGetD args i .erased)
          let t ← liftBld allocI64
          liftBld (mov t av)
          tmps := tmps.push t
        for i in [0:tmps.size] do
          let p := arrGetD env.paramVregs i VReg.none
          let t := arrGetD tmps i VReg.none
          liftBld (mov p t)
        liftBld (jmp entryLbl)
      | none =>
        let val ← lowerExprM ty expr
        setVarM var val
        lowerBodyM fuel rest
    | .jdecl jp params val rest =>
      let lbl ← liftBld freshLbl
      let mut jv : Array VReg := Array.mkEmpty params.size
      for i in [0:params.size] do
        let p := arrGetD params i default
        let vr ← liftBld allocI64
        setVarM p.var vr
        jv := jv.push vr
      addJpM jp lbl jv val
      lowerBodyM fuel rest
    | .set var idx arg rest =>
      let obj ← evalArg (.var var)
      let av ← evalArg arg
      liftBld (store .i64 obj (8 + idx.toNat * 8) av)
      lowerBodyM fuel rest
    | .setTag var cidx rest =>
      let obj ← evalArg (.var var)
      liftBld (storeImm .u8 obj 7 cidx.toNat)
      lowerBodyM fuel rest
    | .uset var idx y rest =>
      let obj ← evalArg (.var var)
      let yv ← evalArg (.var y)
      liftBld (store .i64 obj (8 + idx.toNat * 8) yv)
      lowerBodyM fuel rest
    | .sset var n off y ty rest =>
      let obj ← evalArg (.var var)
      let yv ← evalArg (.var y)
      let disp : Int := 8 + n.toNat * 8 + off.toNat
      liftBld (store (storeKindOf ty) obj disp yv)
      lowerBodyM fuel rest
    | .inc var n check persistent rest =>
      if !persistent then
        let obj ← evalArg (.var var)
        liftBld (emitInc env.rt obj n check)
      lowerBodyM fuel rest
    | .dec var n check persistent rest =>
      if !persistent then
        let obj ← evalArg (.var var)
        liftBld (emitDec env.rt obj n check)
      lowerBodyM fuel rest
    | .del var rest =>
      let obj ← evalArg (.var var)
      liftBld (callVoid env.rt.del #[obj])
      lowerBodyM fuel rest
    | .case _ var ty alts =>
      let sv ← evalArg (.var var)
      let tag ←
        if isScalarIrTy ty then pure sv
        else
          let t ← liftBld allocI64
          let lblPtr ← liftBld freshLbl
          let lblGot ← liftBld freshLbl
          liftBld (brTestImm sv 1 true lblPtr)
          let sc ← liftBld (ibinImm .ushr sv 1)
          liftBld (mov t sc)
          liftBld (jmp lblGot)
          liftBld (label lblPtr)
          let bt ← liftBld (load .u8 sv 7)
          liftBld (mov t bt)
          liftBld (label lblGot)
          pure t
      let mut armLbls : Array UInt32 := Array.mkEmpty alts.size
      let mut defIdx : Option Nat := none
      for i in [0:alts.size] do
        armLbls := armLbls.push (← liftBld freshLbl)
        match arrGetD alts i (.dflt .unreachable) with
        | .dflt _ => defIdx := some i
        | .ctor .. => pure ()
      let fall := match defIdx with
        | some d => d
        | none => if alts.size > 0 then alts.size - 1 else 0
      let mut items : Array (Nat × UInt32) := Array.mkEmpty alts.size
      for i in [0:alts.size] do
        match arrGetD alts i (.dflt .unreachable) with
        | .ctor info _ =>
          if i != fall then
            items := items.push (info.cidx.toNat, arrGetD armLbls i 0)
        | .dflt _ => pure ()
      if items.size ≤ 4 then
        for (c, l) in items do
          liftBld (brCmpImm .eq tag c l)
      else
        let sorted := arrStableSort items fun a b => a.1 < b.1
        liftBld (emitCaseTree tag sorted (arrGetD armLbls fall 0) items.size 0 items.size)
      if fall < alts.size then
        liftBld (label (arrGetD armLbls fall 0))
        lowerBodyM fuel (arrGetD alts fall (.dflt .unreachable)).body
      for i in [0:alts.size] do
        if i != fall then
          liftBld (label (arrGetD armLbls i 0))
          lowerBodyM fuel (arrGetD alts i (.dflt .unreachable)).body
    | .ret arg =>
      let v ← evalArg arg
      match env.memoEpilogue with
      | some (epLbl, retSlot) =>
        liftBld (mov retSlot v)
        liftBld (jmp epLbl)
      | none =>
        liftBld (ret v)
    | .jmp jp args =>
      let (lbl, jparams) ← getJpM jp
      let mut tmps : Array VReg := Array.mkEmpty args.size
      for i in [0:args.size] do
        let av ← evalArg (arrGetD args i .erased)
        let t ← liftBld allocI64
        liftBld (mov t av)
        tmps := tmps.push t
      for i in [0:tmps.size] do
        if i < jparams.size then
          liftBld (mov (arrGetD jparams i VReg.none) (arrGetD tmps i VReg.none))
      liftBld (jmp lbl)
    | .unreachable =>
      let z ← liftBld (cI64 1)
      liftBld (ret z)

def drainDeferredM (bodyFuel : Nat) : Nat → Nat → LowerM Unit
  | 0, _ => pure ()
  | f + 1, di => do
    let st ← get
    if di < st.deferred.size then
      let (lbl, jbody) := arrGetD st.deferred di (0, .unreachable)
      liftBld (label lbl)
      lowerBodyM bodyFuel jbody
      drainDeferredM bodyFuel f (di + 1)

def lowerFDecl (name : String) (params : Array Param) (retTy : IrType) (body : FnBody)
    (fnIds : HMap String UInt32) (fnArities : HMap String Nat) (rt : RtIds) (ro : RodataPool)
    (memoBssOff : Option UInt32) (useAvx512 : Bool) (overrides : Array NativeOverrideDesc) :
    Except String (IrFunc × Bool × RodataPool) :=
  match lookupNativeOverride overrides name params.size with
  | some ov => .ok (buildNativeOverride ov.kind rt, false, ro)
  | none =>
    if useAvx512 then
      match tryMatchByteCount name params body with
      | some pat => .ok (emitAvx512ByteCount params pat, true, ro)
      | none =>
        match tryMatchByteFind name params body with
        | some pat => .ok (emitAvx512ByteFind params pat, true, ro)
        | none =>
          lowerFDeclNormal name params retTy body fnIds fnArities rt ro memoBssOff
    else
      lowerFDeclNormal name params retTy body fnIds fnArities rt ro memoBssOff
where
  lowerFDeclNormal (name : String) (params : Array Param) (retTy : IrType) (body : FnBody)
      (fnIds : HMap String UInt32) (fnArities : HMap String Nat) (rt : RtIds) (ro : RodataPool)
      (memoBssOff : Option UInt32) : Except String (IrFunc × Bool × RodataPool) :=
    let memoObj := isObjIrTy retTy
    let ((pSig, paramVregs, vars, selfEntryLbl, memoEpilogue), b0) := (do
      let mut pSig : Array (VReg × Ty) := Array.mkEmpty params.size
      let mut paramVregs : Array VReg := Array.mkEmpty params.size
      let mut vars : HMap UInt32 VReg := {}
      for i in [0:params.size] do
        let p := arrGetD params i default
        let vr ← allocI64
        pSig := pSig.push (vr, .i64)
        paramVregs := paramVregs.push vr
        vars := vars.insert p.var vr
      let (selfEntryLbl, memoEpilogue) ←
        match memoBssOff with
        | some moff =>
          let slotAddr ← leaBss moff
          let flag ← load .i64 slotAddr 0
          let lblCompute ← freshLbl
          brCmpImm .eq flag 0 lblCompute
          let cached ← if memoObj then pure flag else load .i64 slotAddr 8
          ret cached
          label lblCompute
          let epLbl ← freshLbl
          let retSlot ← allocI64
          pure (none, some (epLbl, retSlot))
        | none =>
          if params.size > 0 then
            let elbl ← freshLbl
            label elbl
            pure (some elbl, none)
          else
            pure (none, none)
      pure (pSig, paramVregs, vars, selfEntryLbl, memoEpilogue)).run {}
    let env : LowerEnv := { fnName := name, paramVregs, selfEntryLbl, memoEpilogue, fnIds, fnArities, rt }
    let st0 : LowerState := { b := b0, vars, jps := {}, deferred := #[], ro }
    let prog : LowerM Unit := do
      lowerBodyM 200000 body
      drainDeferredM 200000 100000 0
      match memoBssOff, memoEpilogue with
      | some moff, some (epLbl, retSlot) =>
        liftBld do
          label epLbl
          let slotAddr ← leaBss moff
          if memoObj then
            let r ← call rt.memoSet #[retSlot, slotAddr]
            ret r
          else
            store .i64 slotAddr 8 retSlot
            let c1 ← cI64 1
            store .i64 slotAddr 0 c1
            ret retSlot
      | _, _ => pure ()
    match (prog.run env).run st0 with
    | .error e _ => .error e
    | .ok () st =>
      let b := st.b
      let irf : IrFunc := {
        params := pSig, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys,
        insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes
      }
      .ok (irf, false, st.ro)

def emitCStrEq (a lit : VReg) : BldM VReg := do
  let res ← cI64 0
  let i ← cI64 0
  let lblLoop ← freshLbl
  let lblEq ← freshLbl
  let lblDone ← freshLbl
  label lblLoop
  let ca ← loadIdx .u8 a i 1 0
  let cb ← loadIdx .u8 lit i 1 0
  brCmp .ne ca cb lblDone
  brCmpImm .eq ca 0 lblEq
  let i1 ← ibinImm .add i 1
  mov i i1
  jmp lblLoop
  label lblEq
  let c1 ← cI64 1
  mov res c1
  label lblDone
  pure res

def errorToString : String := "IO.Error.toString"

def buildEntryMain (entryId : UInt32) (entryArity : Nat) (initFns : Array (UInt32 × Nat))
    (rt : RtIds) (ro : RodataPool) (shellJobctl keepSigpipe : Bool) (winchFns : Option (UInt32 × UInt32))
    (errToString : Option UInt32) : IrFunc × RodataPool := Id.run do
  let mut ro := ro
  let (uncaught, roU) := ro.internCStr "uncaught exception: "
  ro := roU
  let mut fgRunLit : UInt32 := 0
  let mut fgContLit : UInt32 := 0
  if shellJobctl then
    let (r1, ro1) := ro.internCStr "--fg-run"
    let (r2, ro2) := ro1.internCStr "--fg-cont"
    fgRunLit := r1
    fgContLit := r2
    ro := ro2
  let irf : IrFunc := mkFn .i64 do
    let argc ← allocI64
    let argv ← alloc .i64
    let envp ← allocI64
    if shellJobctl then
      let lblNormal ← freshLbl
      let lblChkCont ← freshLbl
      brCmpImm .lt argc 4 lblNormal
      let a1 ← load .i64 argv 8
      let litRun ← leaRodata fgRunLit
      let isRun ← emitCStrEq a1 litRun
      brCmpImm .eq isRun 0 lblChkCont
      callVoid rt.ioFgRun #[argv, envp]
      label lblChkCont
      brCmpImm .ne argc 4 lblNormal
      let litCont ← leaRodata fgContLit
      let isCont ← emitCStrEq a1 litCont
      brCmpImm .eq isCont 0 lblNormal
      let sp ← load .i64 argv 16
      let ps_ ← load .i64 argv 24
      callVoid rt.ioFgCont #[sp, ps_]
      label lblNormal
    let sigActOff ← allocStack 32
    let sigAct ← stackAddr sigActOff
    let sigIgn ← cI64 1
    let sigZ ← cI64 0
    store .i64 sigAct 0 sigIgn
    store .i64 sigAct 8 sigZ
    store .i64 sigAct 16 sigZ
    store .i64 sigAct 24 sigZ
    let sigpipe ← cI64 13
    let sigsz ← cI64 8
    unless keepSigpipe do
      let _ ← syscall 13 #[sigpipe, sigAct, sigZ, sigsz]
    match winchFns with
    | some (winchFn, sigretFn) =>
      let h ← leaFunc winchFn
      let flags ← cI64 0x04000000
      let restorer ← leaFunc sigretFn
      store .i64 sigAct 0 h
      store .i64 sigAct 8 flags
      store .i64 sigAct 16 restorer
      store .i64 sigAct 24 sigZ
      let sigwinch ← cI64 28
      let _ ← syscall 13 #[sigwinch, sigAct, sigZ, sigsz]
    | none => pure ()
    let envpSlot ← leaBss bssEnvp
    store .i64 envpSlot 0 envp
    let argv0Slot ← leaBss bssArgv0
    let lblNoA0 ← freshLbl
    brCmpImm .le argc 0 lblNoA0
    let a0 ← load .i64 argv 0
    store .i64 argv0Slot 0 a0
    label lblNoA0
    let lblErr ← freshLbl
    let failed ← cI64 1
    if initFns.size > 0 then
      let initW ← cI64 1
      for idx in [0:initFns.size] do
        let (initId, initArity) := arrGetD initFns idx (0, 0)
        if initArity == 0 then
          let _ ← call initId #[]
        else
          let ires ← call initId #[initW]
          mov failed ires
          brTestImm ires 1 false lblErr
          let itag ← load .u8 ires 7
          brCmpImm .ne itag 0 lblErr
          emitDec rt ires 1 false
    let doneSlot ← leaBss bssInitDone
    storeImm .i64 doneSlot 0 1
    let res ←
      if entryArity ≥ 2 then
        let lst ← cI64 1
        let i ← allocI64
        mov i argc
        let c1 ← cI64 1
        let c2 ← cI64 2
        let c24 ← cI64 24
        let lblAl ← freshLbl
        let lblAd ← freshLbl
        label lblAl
        brCmpImm .le i 1 lblAd
        let im1 ← ibinImm .sub i 1
        mov i im1
        let cstr ← loadIdx .i64 argv i 8 0
        let slen ← cI64 0
        let lblSl ← freshLbl
        let lblSd ← freshLbl
        label lblSl
        let ch ← loadIdx .u8 cstr slen 1 0
        brCmpImm .eq ch 0 lblSd
        let sl1 ← ibinImm .add slen 1
        mov slen sl1
        jmp lblSl
        label lblSd
        let lstr ← call rt.strFromBuf #[cstr, slen]
        let node ← call rt.allocCtor #[c1, c2, c24]
        store .i64 node 8 lstr
        store .i64 node 16 lst
        mov lst node
        jmp lblAl
        label lblAd
        let w ← cI64 1
        call entryId #[lst, w]
      else if entryArity == 1 then
        let w ← cI64 1
        call entryId #[w]
      else
        call entryId #[]
    mov failed res
    brTestImm res 1 false lblErr
    let tag ← load .u8 res 7
    brCmpImm .ne tag 0 lblErr
    let val ← load .i64 res 8
    let lblBoxCode ← freshLbl
    brTestImm val 1 true lblBoxCode
    let code ← ibinImm .ushr val 1
    ret code
    label lblBoxCode
    let z ← cI64 0
    ret z
    label lblErr
    let c1e ← cI64 1
    match errToString with
    | some showId =>
      let lblQuiet ← freshLbl
      brTestImm failed 1 false lblQuiet
      let err ← load .i64 failed 8
      let msg ← call showId #[err]
      let pre ← leaRodata uncaught
      let c2e ← cI64 2
      let preLen ← cI64 20
      let _ ← syscall 1 #[c2e, pre, preLen]
      let _ ← call rt.panicCore #[c1e, msg]
      label lblQuiet
    | none => pure ()
    ret c1e
    pure #[(argc, .i64), (argv, .i64), (envp, .i64)]
  return (irf, ro)

mutual
def collectPapsAlt (out : HSet String) : Alt → HSet String
  | .ctor _ b => collectPaps out b
  | .dflt b => collectPaps out b
  termination_by a => sizeOf a

def collectPaps (out : HSet String) : FnBody → HSet String
  | .vdecl _ _ e r =>
    let out := match e with
      | .pap fn _ => out.insert fn
      | _ => out
    collectPaps out r
  | .jdecl _ _ val r => collectPaps (collectPaps out val) r
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => collectPaps out r
  | .case _ _ _ alts => alts.foldl collectPapsAlt out
  | _ => out
  termination_by b => sizeOf b
end

def fnRefsGo (insts : Array Inst) (i : Nat) (seen : Array Bool) (work : Array Nat) : Array Bool × Array Nat :=
  if h : i < insts.size then
    match insts[i] with
    | .call _ _ t _ _ | .tailCall t _ _ | .leaFunc _ t =>
      if arrGetD seen t.toNat true then fnRefsGo insts (i + 1) seen work
      else fnRefsGo insts (i + 1) (aset seen t.toNat true) (work.push t.toNat)
    | _ => fnRefsGo insts (i + 1) seen work
  else (seen, work)
  termination_by insts.size - i

def liveFns (funcs : Array IrFunc) : Nat → Array Bool → Array Nat → Array Bool
  | 0, seen, _ => seen
  | fuel + 1, seen, work =>
    match work.back? with
    | none => seen
    | some f =>
      let (seen, work) := fnRefsGo (arrGetD funcs f {}).insts 0 seen work.pop
      liveFns funcs fuel seen work

structure CompileOpts where
  entry : Option String := none
  optimize : Bool := true
  avx512 : Bool := true
  shellJobctl : Bool := false
  keepSigpipe : Bool := false
  deepStack : Bool := false
  overrides : Array NativeOverrideDesc := defaultNativeOverrides
  pins : Array String := #[]
  deriving Inhabited

def shellStackBytes : Nat := 0x40000000

structure LoweredModule where
  funcs : Array IrFunc
  rodata : ByteArray
  bssLen : Nat
  mainId : UInt32
  rtStubsVal : RtStubs
  order : Array Nat
  nRt : Nat
  names : Array String
  mainStack : Nat := 0

def lowerModule (mod0 : Module) (opts : CompileOpts := {}) : Except String LoweredModule := do
  let entryName ← match opts.entry with
    | some e => pure e
    | none =>
      if mod0.entries.size > 0 then pure (arrGetD mod0.entries 0 "")
      else throw "lir: no entry specified"
  let mod1 :=
    if opts.optimize then
      let roots := (opts.overrides.foldl (fun a ov => a.push ov.name) #[entryName, errorToString]) ++ opts.pins
      (foldModule mod0 roots).1
    else mod0
  let mut fnArities : HMap String Nat := .withCap mod1.decls.size
  let mut papTargets : HSet String := {}
  let mut externDecls : Array (String × Array Param × IrType) := #[]
  let mut fdeclIndices : Array Nat := #[]
  for idx in [0:mod1.decls.size] do
    match arrGetD mod1.decls idx (.extern "" #[] .void) with
    | .fdecl name params _ body =>
      fnArities := fnArities.insert name params.size
      papTargets := collectPaps papTargets body
      fdeclIndices := fdeclIndices.push idx
    | .extern name params retTy =>
      fnArities := fnArities.insert name params.size
      externDecls := externDecls.push (name, params, retTy)
  let papArities : Array Nat := papTargets.fold (fun acc t =>
    match fnArities.get? t with
    | some ar => if ar > 0 then acc.push ar else acc
    | none => acc) #[]
  let (rt, funcs0) := RtIds.reserve #[]
  let mut funcs := funcs0
  let mut ro : RodataPool := {}
  let mut fnIds : HMap String UInt32 := .withCap mod1.decls.size
  let mut memoSlots : HMap String UInt32 := {}
  let mut nextMemo : UInt32 := bssMemoBase
  for i in [0:fdeclIndices.size] do
    let di := arrGetD fdeclIndices i 0
    match arrGetD mod1.decls di (.extern "" #[] .void) with
    | .fdecl name params retTy _ =>
      let id := funcs.size.toUInt32
      funcs := funcs.push {}
      fnIds := fnIds.insert name id
      if params.size == 0 then
        memoSlots := memoSlots.insert name nextMemo
        nextMemo := nextMemo + if isObjIrTy retTy then 8 else 16
    | _ => pure ()
  let mut externWrappers : Array (UInt32 × String × Array Param × IrType) := #[]
  for i in [0:externDecls.size] do
    let (name, params, retTy) := arrGetD externDecls i ("", #[], .void)
    if papTargets.contains name then
      let id := funcs.size.toUInt32
      funcs := funcs.push {}
      fnIds := fnIds.insert name id
      externWrappers := externWrappers.push (id, name, params, retTy)
  let (funcs1, ro1) := emitCoreRuntime funcs rt ro papArities
  let (funcs2, ro2) := emitIoRuntime funcs1 rt ro1
  funcs := emitFastRuntime (emitExtRuntime funcs2 rt) rt
  ro := ro2
  for i in [0:externWrappers.size] do
    let (id, name, params, _) := arrGetD externWrappers i (0, "", #[], .void)
    let f ← lowerExternWrapper name params rt
    funcs := arrSet funcs id.toNat f
  for i in [0:fdeclIndices.size] do
    let di := arrGetD fdeclIndices i 0
    match arrGetD mod1.decls di (.extern "" #[] .void) with
    | .fdecl name params retTy body =>
      let id := fnIds.getD name 0
      let memoOff := memoSlots.get? name
      let (irf, _, ro') ← lowerFDecl name params retTy body fnIds fnArities rt ro memoOff opts.avx512 opts.overrides
      ro := ro'
      funcs := arrSet funcs id.toNat irf
    | _ => pure ()
  let entryId ← match fnIds.get? entryName with
    | some id => pure id
    | none => throw s!"lir: missing entry function {entryName}"
  let entryArity := fnArities.getD entryName 0
  let mut initEntries : Array (UInt32 × Nat) := Array.mkEmpty mod1.inits.size
  for i in [0:mod1.inits.size] do
    let initName := arrGetD mod1.inits i ""
    let id ← match fnIds.get? initName with
      | some id => pure id
      | none => throw s!"lir: missing init function {initName}"
    let arity := fnArities.getD initName 1
    initEntries := initEntries.push (id, arity)
  let shellJobctl := opts.shellJobctl
  let mut installWinch := shellJobctl
  for i in [0:opts.overrides.size] do
    let ov := arrGetD opts.overrides i default
    if ov.needsWinch && fnIds.contains ov.name then
      installWinch := true
  let winchFns ←
    if installWinch then
      let winchId := funcs.size.toUInt32
      funcs := funcs.push buildWinchHandler
      let sigretId := funcs.size.toUInt32
      funcs := funcs.push buildRtSigreturn
      pure (some (winchId, sigretId))
    else
      pure none
  let (mainFn, ro3) := buildEntryMain entryId entryArity initEntries rt ro shellJobctl opts.keepSigpipe winchFns (fnIds.get? errorToString)
  ro := ro3
  let mainId := funcs.size.toUInt32
  funcs := funcs.push mainFn
  let live := liveFns funcs (funcs.size + 1) (aset (arrReplicate funcs.size false) mainId.toNat true) #[mainId.toNat]
  if opts.optimize then
    for i in [0:funcs.size] do
      if arrGetD live i false then
        let f := arrGetD funcs i {}
        funcs := arrSet funcs i {}
        funcs := arrSet funcs i (optimizeIr f).1
  let bssLen := ((nextMemo.toNat + 63) / 64) * 64
  let leanIds : HSet Nat := fnIds.fold (fun s _ id => s.insert id.toNat) {}
  let mut first : Array Nat := #[]
  for i in [0:funcs.size] do
    if arrGetD live i false && !leanIds.contains i && i != mainId.toNat then
      first := first.push i
  let nRt := first.size
  first := first.push mainId.toNat
  first := first.push entryId.toNat
  let fnIdsNat : HMap String Nat := fnIds.fold (fun m k v => m.insert k v.toNat) (.withCap mod1.decls.size)
  let lay := hotOrder mod1 fnIdsNat funcs.size entryName first
  pure {
    funcs, rodata := ro.bytes.toByteArray, bssLen, mainId,
    rtStubsVal := rtStubs rt, order := lay.order.filter (arrGetD live · false), nRt
    names := fnIds.fold (fun a k v => arrSet a v.toNat k)
      ((arrZipIdx runtimeNames).foldl (fun a (n, i) => arrSet a i s!"runtime {n}")
        (arrSet (arrReplicate funcs.size "") mainId.toNat "runtime main"))
    mainStack := if shellJobctl || opts.deepStack then shellStackBytes else 0
  }

end Martel.LeanIr
