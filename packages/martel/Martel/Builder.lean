import Martel.Compat
import Martel.Ir

namespace Martel.LeanIr

open Martel.Ir

def tagClosure : UInt8 := 245
def tagArray : UInt8 := 246
def tagSArray : UInt8 := 248
def tagString : UInt8 := 249
def tagBigInt : UInt8 := 250
def tagRef : UInt8 := 251
def tagTask : UInt8 := 252
def tagHandle : UInt8 := 253

def bssChunks : UInt32 := 0
def bssInitDone : UInt32 := 8
def bssEnvp : UInt32 := 16
def bssArgv0 : UInt32 := 24
def bssFreelist : UInt32 := 32
def bssHeapLock : UInt32 := 808
def bssMtFlag : UInt32 := 816
def bssWinchFlag : UInt32 := 824
def bssStdStreams : UInt32 := 832
def bssSearch : UInt32 := 856
def bssUnitsUsed : UInt32 := 888
def bssUnitsLeft : UInt32 := 896
def bssUnitsNew : UInt32 := 904
def bssMemoBase : UInt32 := 912
def taskStackBytes : Int := 2 * 1024 * 1024

structure U64Pair where
  lo : UInt64
  hi : UInt64
  deriving BEq, DecidableEq, Inhabited

instance : FastHash U64Pair := ⟨fun p => mix64 (p.lo ^^^ (p.hi * 0x9e3779b97f4a7c15))⟩

structure RodataPool where
  bytes : ByteBuf := ByteBuf.withCap 4096
  strCache : HMap String UInt32 := {}
  cstrCache : HMap String UInt32 := {}
  bigintCache : HMap U64Pair UInt32 := {}
  deriving Inhabited

namespace RodataPool

def align8 (b : ByteBuf) : ByteBuf :=
  let rem := b.size &&& 7
  if rem == 0 then b else b.pushZeros (8 - rem)

def utf8CharCount (s : String) : UInt64 := s.length.toUInt64

def pushStrBytes (b : ByteBuf) (s : String) : ByteBuf := Id.run do
  let n := s.utf8ByteSize
  let mut d := b.data
  for i in [0:n] do
    let p : String.Pos.Raw := ⟨i⟩
    if h : p < s.rawEndPos then
      d := d.push (s.getUTF8Byte p h)
  return ⟨d⟩

def internLeanString (ro : RodataPool) (s : String) : UInt32 × RodataPool :=
  let ⟨bytes, strCache, cstrCache, bigintCache⟩ := ro
  match strCache.get? s with
  | some off => (off, ⟨bytes, strCache, cstrCache, bigintCache⟩)
  | none =>
    let bytes := align8 bytes
    let off := bytes.size.toUInt32
    let mSize : UInt64 := (s.utf8ByteSize + 1).toUInt64
    let mLen : UInt64 := utf8CharCount s
    let bytes := bytes.pushU32 0
    let bytes := bytes.pushU16 0
    let bytes := bytes.push 0
    let bytes := bytes.push tagString
    let bytes := bytes.pushU64 mSize
    let bytes := bytes.pushU64 mSize
    let bytes := bytes.pushU64 mLen
    let bytes := pushStrBytes bytes s
    let bytes := bytes.push 0
    let bytes := align8 bytes
    (off, ⟨bytes, strCache.insert s off, cstrCache, bigintCache⟩)

def internCStr (ro : RodataPool) (s : String) : UInt32 × RodataPool :=
  let ⟨bytes, strCache, cstrCache, bigintCache⟩ := ro
  match cstrCache.get? s with
  | some off => (off, ⟨bytes, strCache, cstrCache, bigintCache⟩)
  | none =>
    let off := bytes.size.toUInt32
    let bytes := (pushStrBytes bytes s).push 0
    (off, ⟨bytes, strCache, cstrCache.insert s off, bigintCache⟩)

def internBigInt (ro : RodataPool) (lo hi : UInt64) : UInt32 × RodataPool :=
  let ⟨bytes, strCache, cstrCache, bigintCache⟩ := ro
  let key : U64Pair := ⟨lo, hi⟩
  match bigintCache.get? key with
  | some off => (off, ⟨bytes, strCache, cstrCache, bigintCache⟩)
  | none =>
    let bytes := align8 bytes
    let off := bytes.size.toUInt32
    let nl : UInt32 := if hi == 0 then 1 else 2
    let bytes := bytes.pushU32 0
    let bytes := bytes.pushU16 0
    let bytes := bytes.push 0
    let bytes := bytes.push tagBigInt
    let bytes := bytes.pushU32 nl
    let bytes := bytes.pushU32 nl
    let bytes := bytes.pushU64 0
    let bytes := bytes.pushU64 lo
    let bytes := if hi == 0 then bytes else bytes.pushU64 hi
    (off, ⟨bytes, strCache, cstrCache, bigintCache.insert key off⟩)

end RodataPool

structure RtIds where
  alloc : UInt32
  free : UInt32
  del : UInt32
  inc : UInt32
  dec : UInt32
  allocHandle : UInt32
  markPersistent : UInt32
  isShared : UInt32
  reset : UInt32
  allocCtor : UInt32
  apply : Array UInt32
  intFromI64 : UInt32
  natLog2 : UInt32
  natAdd : UInt32
  natSub : UInt32
  natMul : UInt32
  natDiv : UInt32
  natMod : UInt32
  natPow : UInt32
  natLand : UInt32
  natLor : UInt32
  natXor : UInt32
  natShl : UInt32
  natShr : UInt32
  natEq : UInt32
  natLe : UInt32
  natLt : UInt32
  intOfNat : UInt32
  intNegSucc : UInt32
  intAdd : UInt32
  intSub : UInt32
  intMul : UInt32
  intEdiv : UInt32
  intEmod : UInt32
  intNeg : UInt32
  intNatAbs : UInt32
  intEq : UInt32
  intLe : UInt32
  intLt : UInt32
  uintOfNat : UInt32
  uint64ToNat : UInt32
  usizeRepr : UInt32
  strFromBuf : UInt32
  strAppend : UInt32
  strPush : UInt32
  strEq : UInt32
  strLt : UInt32
  strOfList : UInt32
  strToList : UInt32
  strOfByteArray : UInt32
  strExtract : UInt32
  strDecodeChar : UInt32
  strNext : UInt32
  strSet : UInt32
  strMemcmp : UInt32
  baEmpty : UInt32
  baMk : UInt32
  baCopySlice : UInt32
  baValidateUtf8 : UInt32
  arrEmpty : UInt32
  arrMk : UInt32
  arrToList : UInt32
  arrPush : UInt32
  arrPop : UInt32
  arrSwap : UInt32
  stMkRef : UInt32
  stRefGet : UInt32
  stRefSwap : UInt32
  panicCore : UInt32
  dbgSleep : UInt32
  ioMakeOk : UInt32
  ioMakeErr : UInt32
  ioErrnoErr : UInt32
  ioMakeStream : UInt32
  ioStreamFlush : UInt32
  ioStreamRead : UInt32
  ioStreamWrite : UInt32
  ioStreamGetline : UInt32
  ioStreamPutstr : UInt32
  ioStreamIstty : UInt32
  ioGetStdin : UInt32
  ioGetStdout : UInt32
  ioGetStderr : UInt32
  ioHandleMk : UInt32
  ioHandleRead : UInt32
  ioHandleWrite : UInt32
  ioHandlePutstr : UInt32
  ioHandleFlush : UInt32
  ioCreateDir : UInt32
  ioRemoveFile : UInt32
  ioRealPath : UInt32
  ioCurrentDir : UInt32
  ioAppPath : UInt32
  ioGetEnv : UInt32
  ioMonoMs : UInt32
  ioMonoNs : UInt32
  ioMetadata : UInt32
  ioSymlinkMetadata : UInt32
  ioReadDir : UInt32
  ioProcessSpawn : UInt32
  ioChildWait : UInt32
  ioChildKill : UInt32
  ioChildTakeStdin : UInt32
  ioAsTask : UInt32
  ioTaskTrampoline : UInt32
  ioTaskGet : UInt32
  ioTaskState : UInt32
  ioReadBinFileFast : UInt32
  ioFgRun : UInt32
  ioFgCont : UInt32
  memoSet : UInt32
  mpzNew : UInt32
  mpzNormNat : UInt32
  mpzNormInt : UInt32
  mpnAdd : UInt32
  mpnSub : UInt32
  mpnMul : UInt32
  mpnDivMod : UInt32
  mpnCmp : UInt32
  intMag : UInt32
  intFromSignNat : UInt32
  arrExcl : UInt32
  arrUset : UInt32
  arrSetBang : UInt32
  mkArray : UInt32
  baPush : UInt32
  taskPure : UInt32
  taskMap : UInt32
  taskBind : UInt32
  mapTask : UInt32
  promiseNew : UInt32
  promiseResolve : UInt32
  setStdin : UInt32
  setStdout : UInt32
  setStderr : UInt32
  randomBytes : UInt32
  strHash : UInt32
  strIsValidPos : UInt32
  nameEq : UInt32
  natGcd : UInt32
  regionRead : UInt32
  allocSlow : UInt32
  freeSlow : UInt32
  allocCtorSlow : UInt32
  arrPushSlow : UInt32
  arrPopSlow : UInt32
  arrSwapSlow : UInt32
  arrUsetSlow : UInt32
  baPushSlow : UInt32
  ioRename : UInt32
  ioChmod : UInt32
  takeUnits : UInt32
  sweep : UInt32
  giveBack : UInt32
  wait : UInt32
  deriving Inhabited

def RtIds.reserve (funcs : Array IrFunc) : RtIds × Array IrFunc := Id.run do
  let base := funcs.size
  let mut fs := funcs
  for _ in [0:162] do
    fs := fs.push {}
  let id (k : Nat) : UInt32 := (base + k).toUInt32
  let rt : RtIds := {
    alloc := id 0, free := id 1, del := id 2, inc := id 3, dec := id 4
    allocHandle := id 5, markPersistent := id 6, isShared := id 7, reset := id 8, allocCtor := id 9
    apply := #[id 10, id 11, id 12, id 13, id 14, id 15, id 16, id 17]
    intFromI64 := id 18, natLog2 := id 19
    natAdd := id 20, natSub := id 21, natMul := id 22, natDiv := id 23, natMod := id 24
    natPow := id 25, natLand := id 26, natLor := id 27, natXor := id 28, natShl := id 29
    natShr := id 30, natEq := id 31, natLe := id 32, natLt := id 33
    intOfNat := id 34, intNegSucc := id 35, intAdd := id 36, intSub := id 37, intMul := id 38
    intEdiv := id 39, intEmod := id 40, intNeg := id 41, intNatAbs := id 42
    intEq := id 43, intLe := id 44, intLt := id 45
    uintOfNat := id 46, uint64ToNat := id 47, usizeRepr := id 48
    strFromBuf := id 49, strAppend := id 50, strPush := id 51, strEq := id 52, strLt := id 53
    strOfList := id 54, strToList := id 55, strOfByteArray := id 56, strExtract := id 57
    strDecodeChar := id 58, strNext := id 59, strSet := id 60, strMemcmp := id 61
    baEmpty := id 62, baMk := id 63, baCopySlice := id 64, baValidateUtf8 := id 65
    arrEmpty := id 66, arrMk := id 67, arrToList := id 68, arrPush := id 69, arrPop := id 70, arrSwap := id 71
    stMkRef := id 72, stRefGet := id 73, stRefSwap := id 74, panicCore := id 75, dbgSleep := id 76
    ioMakeOk := id 77, ioMakeErr := id 78, ioErrnoErr := id 79, ioMakeStream := id 80
    ioStreamFlush := id 81, ioStreamRead := id 82, ioStreamWrite := id 83
    ioStreamGetline := id 84, ioStreamPutstr := id 85, ioStreamIstty := id 86
    ioGetStdin := id 87, ioGetStdout := id 88, ioGetStderr := id 89
    ioHandleMk := id 90, ioHandleRead := id 91, ioHandleWrite := id 92
    ioHandlePutstr := id 93, ioHandleFlush := id 94
    ioCreateDir := id 95, ioRemoveFile := id 96, ioRealPath := id 97, ioCurrentDir := id 98
    ioAppPath := id 99, ioGetEnv := id 100, ioMonoMs := id 101, ioMonoNs := id 102
    ioMetadata := id 103, ioSymlinkMetadata := id 104, ioReadDir := id 105
    ioProcessSpawn := id 106, ioChildWait := id 107, ioChildKill := id 108, ioChildTakeStdin := id 109
    ioAsTask := id 110, ioTaskTrampoline := id 111, ioTaskGet := id 112, ioTaskState := id 113
    ioReadBinFileFast := id 114, ioFgRun := id 115, ioFgCont := id 116, memoSet := id 117
    mpzNew := id 118, mpzNormNat := id 119, mpzNormInt := id 120, mpnAdd := id 121, mpnSub := id 122
    mpnMul := id 123, mpnDivMod := id 124, mpnCmp := id 125, intMag := id 126, intFromSignNat := id 127
    arrExcl := id 128, arrUset := id 129, arrSetBang := id 130, mkArray := id 131, baPush := id 132
    taskPure := id 133, taskMap := id 134, taskBind := id 135, mapTask := id 136
    promiseNew := id 137, promiseResolve := id 138
    setStdin := id 139, setStdout := id 140, setStderr := id 141, randomBytes := id 142
    strHash := id 143, strIsValidPos := id 144, nameEq := id 145, natGcd := id 146, regionRead := id 147
    allocSlow := id 148, freeSlow := id 149, allocCtorSlow := id 150, arrPushSlow := id 151
    arrPopSlow := id 152, arrSwapSlow := id 153, arrUsetSlow := id 154, baPushSlow := id 155
    ioRename := id 156, ioChmod := id 157, takeUnits := id 158, sweep := id 159, giveBack := id 160, wait := id 161
  }
  return (rt, fs)

def runtimeNames : Array String :=
  #["alloc", "free", "del", "inc", "dec", "allocHandle", "markPersistent", "isShared", "reset", "allocCtor",
    "apply1", "apply2", "apply3", "apply4", "apply5", "apply6", "apply7", "apply8", "intFromI64", "natLog2",
    "natAdd", "natSub", "natMul", "natDiv", "natMod", "natPow", "natLand", "natLor", "natXor", "natShl", "natShr",
    "natEq", "natLe", "natLt", "intOfNat", "intNegSucc", "intAdd", "intSub", "intMul", "intEdiv", "intEmod",
    "intNeg", "intNatAbs", "intEq", "intLe", "intLt", "uintOfNat", "uint64ToNat", "usizeRepr", "strFromBuf",
    "strAppend", "strPush", "strEq", "strLt", "strOfList", "strToList", "strOfByteArray", "strExtract",
    "strDecodeChar", "strNext", "strSet", "strMemcmp", "baEmpty", "baMk", "baCopySlice", "baValidateUtf8",
    "arrEmpty", "arrMk", "arrToList", "arrPush", "arrPop", "arrSwap", "stMkRef", "stRefGet", "stRefSwap",
    "panicCore", "dbgSleep", "ioMakeOk", "ioMakeErr", "ioErrnoErr", "ioMakeStream", "ioStreamFlush",
    "ioStreamRead", "ioStreamWrite", "ioStreamGetline", "ioStreamPutstr", "ioStreamIstty", "ioGetStdin",
    "ioGetStdout", "ioGetStderr", "ioHandleMk", "ioHandleRead", "ioHandleWrite", "ioHandlePutstr", "ioHandleFlush",
    "ioCreateDir", "ioRemoveFile", "ioRealPath", "ioCurrentDir", "ioAppPath", "ioGetEnv", "ioMonoMs", "ioMonoNs",
    "ioMetadata", "ioSymlinkMetadata", "ioReadDir", "ioProcessSpawn", "ioChildWait", "ioChildKill",
    "ioChildTakeStdin", "ioAsTask", "ioTaskTrampoline", "ioTaskGet", "ioTaskState", "ioReadBinFileFast", "ioFgRun",
    "ioFgCont", "memoSet", "mpzNew", "mpzNormNat", "mpzNormInt", "mpnAdd", "mpnSub", "mpnMul", "mpnDivMod",
    "mpnCmp", "intMag", "intFromSignNat", "arrExcl", "arrUset", "arrSetBang", "mkArray", "baPush", "taskPure",
    "taskMap", "taskBind", "mapTask", "promiseNew", "promiseResolve", "setStdin", "setStdout", "setStderr",
    "randomBytes", "strHash", "strIsValidPos", "nameEq", "natGcd", "regionRead", "allocSlow", "freeSlow",
    "allocCtorSlow", "arrPushSlow", "arrPopSlow", "arrSwapSlow", "arrUsetSlow", "baPushSlow",
    "ioRename", "ioChmod", "takeUnits", "sweep", "giveBack", "wait"]

def setFn (fs : Array IrFunc) (id : UInt32) (f : IrFunc) : Array IrFunc := arrSet fs id.toNat f

structure IrBld where
  vregClasses : Array RegClass := #[]
  vregTys : Array Ty := #[]
  insts : Array Inst := #[]
  loopDepths : Array UInt8 := #[]
  callArgs : CallArgs := #[]
  stackBytes : UInt32 := 0
  nextLbl : UInt32 := 0
  curDepth : UInt8 := 0
  deriving Inhabited

abbrev BldM := StateM IrBld

namespace Bld

def alloc (ty : Ty) : BldM VReg := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  let v : VReg := ⟨vc.size.toUInt32⟩
  (v, ⟨vc.push ty.regClass, vt.push ty, ins, ld, ca, sb, nl, cd⟩)

def allocI64 : BldM VReg := alloc .i64

def allocStack (bytes : UInt32) : BldM UInt32 := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  let aligned := (bytes + 7) &&& (u32Not 7)
  (sb, ⟨vc, vt, ins, ld, ca, sb + aligned, nl, cd⟩)

def freshLbl : BldM UInt32 := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  (nl, ⟨vc, vt, ins, ld, ca, sb, nl + 1, cd⟩)

def setDepth (d : UInt8) : BldM Unit := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, _⟩ := b
  ((), ⟨vc, vt, ins, ld, ca, sb, nl, d⟩)

def emit (inst : Inst) : BldM Unit := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  ((), ⟨vc, vt, ins.push inst, ld.push cd, ca, sb, nl, cd⟩)

def label (id : UInt32) : BldM Unit := emit (.label id)
def jmp (target : UInt32) : BldM Unit := emit (.jmp target)

def withDst (mk : VReg → Inst) : BldM VReg := do
  let dst ← allocI64
  emit (mk dst)
  pure dst

def cI64 (val : Int) : BldM VReg := withDst (.constI64 · (I64.ofInt val))

def cU64 (val : UInt64) : BldM VReg := withDst (.constI64 · ⟨val⟩)

def mov (dst src : VReg) : BldM Unit := emit (.mov dst src false)

def ibin (op : IBinOp) (a b : VReg) : BldM VReg := withDst (.ibin · op a b)

def ibinImm (op : IBinOp) (a : VReg) (imm : Int) : BldM VReg := withDst (.ibinImm · op a (I32.ofInt imm))

def icmp (op : CmpOp) (a b : VReg) : BldM VReg := withDst (.icmp · op a b)

def icmpImm (op : CmpOp) (a : VReg) (imm : Int) : BldM VReg := withDst (.icmpImm · op a (I32.ofInt imm))

def brCmp (op : CmpOp) (a b : VReg) (target : UInt32) : BldM Unit :=
  emit (.branchICmp op a b target)

def brCmpImm (op : CmpOp) (a : VReg) (imm : Int) (target : UInt32) : BldM Unit :=
  emit (.branchICmpImm op a (I32.ofInt imm) target)

def brTestImm (a : VReg) (imm : Int) (zero : Bool) (target : UInt32) : BldM Unit :=
  emit (.branchTestImm a (I32.ofInt imm) zero target)

def load (kind : LoadKind) (base : VReg) (disp : Int) : BldM VReg := withDst (.load · kind { base, index := VReg.none, disp := I32.ofInt disp, scale := 1 })

def loadIdx (kind : LoadKind) (base index : VReg) (scale : UInt8) (disp : Int) : BldM VReg := withDst (.load · kind { base, index, disp := I32.ofInt disp, scale })

def store (kind : StoreKind) (base : VReg) (disp : Int) (val : VReg) : BldM Unit :=
  emit (.store kind { base, index := VReg.none, disp := I32.ofInt disp, scale := 1 } val)

def storeIdx (kind : StoreKind) (base index : VReg) (scale : UInt8) (disp : Int) (val : VReg) : BldM Unit :=
  emit (.store kind { base, index, disp := I32.ofInt disp, scale } val)

def storeImm (kind : StoreKind) (base : VReg) (disp : Int) (imm : Int) : BldM Unit :=
  emit (.storeImm kind base VReg.none 1 (I32.ofInt disp) (I32.ofInt imm))

def lea (base index : VReg) (scale : UInt8) (disp : Int) : BldM VReg := withDst (.lea · { base, index, disp := I32.ofInt disp, scale })

def leaBss (bssOffset : UInt32) : BldM VReg := withDst (.leaBss · bssOffset)

def leaRodata (roOffset : UInt32) : BldM VReg := withDst (.leaRodata · roOffset)

def leaFunc (target : UInt32) : BldM VReg := withDst (.leaFunc · target)

def stackAddr (off : UInt32) : BldM VReg := withDst (.stackAddr · off)

def un (op : UnOp) (src : VReg) : BldM VReg := withDst (.un · op src)

def pushArgs (args : Array VReg) : BldM (UInt32 × UInt8) := fun b =>
  let ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
  let start := ca.size.toUInt32
  let ca' := args.foldl (fun a r => a.push (r, .gpr)) ca
  ((start, args.size.toUInt8), ⟨vc, vt, ins, ld, ca', sb, nl, cd⟩)

def call (target : UInt32) (args : Array VReg) : BldM VReg := do
  let (st, len) ← pushArgs args
  withDst (.call · .gpr target st len)

def callVoid (target : UInt32) (args : Array VReg) : BldM Unit := do
  let (st, len) ← pushArgs args
  emit (.call VReg.none .gpr target st len)

def indirectCall (fn : VReg) (args : Array VReg) : BldM VReg := do
  let (st, len) ← pushArgs args
  withDst (.indirectCall · .gpr fn st len)

def syscall (nr : Int) (args : Array VReg) : BldM VReg := do
  let num ← cI64 nr
  let (st, len) ← pushArgs args
  withDst (.syscall · num st len)

def ret (val : VReg) : BldM Unit := emit (.ret (some (val, .gpr)))

def tailCall (target : UInt32) (args : Array VReg) : BldM Unit := do
  let (st, len) ← pushArgs args
  emit (.tailCall target st len)

def retVoid : BldM Unit := emit (.ret none)

def mkFn (retTy : Ty) (m : BldM (Array (VReg × Ty))) : IrFunc :=
  let (params, b) := m.run {}
  { params, retTy, vregClasses := b.vregClasses, vregTys := b.vregTys,
    insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs,
    stackBytes := b.stackBytes }

def buildFn (nParams : Nat) (retTy : Ty) (f : Array VReg → BldM Unit) : IrFunc := mkFn retTy do
  let mut ps : Array VReg := Array.mkEmpty nParams
  for _ in [0:nParams] do
    ps := ps.push (← allocI64)
  f ps
  pure (ps.map fun v => (v, .i64))

def emitHeapLock : BldM VReg := do
  let mtAddr ← leaBss bssMtFlag
  let mt ← load .i64 mtAddr 0
  let locked ← icmpImm .ne mt 0
  let lblDone ← freshLbl
  brCmpImm .eq locked 0 lblDone
  let lockAddr ← leaBss bssHeapLock
  let lblSpin ← freshLbl
  label lblSpin
  let old ← cI64 1
  emit (.atomicAdd { base := lockAddr, index := VReg.none, disp := 0, scale := 1 } old)
  brCmpImm .eq old 0 lblDone
  let back ← cI64 (-1)
  emit (.atomicAdd { base := lockAddr, index := VReg.none, disp := 0, scale := 1 } back)
  emit .cpuPause
  jmp lblSpin
  label lblDone
  pure locked

def emitHeapUnlock (locked : VReg) : BldM Unit := do
  let lblSkip ← freshLbl
  brCmpImm .eq locked 0 lblSkip
  let lockAddr ← leaBss bssHeapLock
  let back ← cI64 (-1)
  emit (.atomicAdd { base := lockAddr, index := VReg.none, disp := 0, scale := 1 } back)
  label lblSkip

def emitNatClamp (n : VReg) : BldM VReg := do
  let out ← cU64 0x8000000000000000
  let lblBig ← freshLbl
  brTestImm n 1 true lblBig
  let v ← ibinImm .ushr n 1
  mov out v
  label lblBig
  pure out

def emitIncInline (rt : RtIds) (obj : VReg) (n : Int) : BldM Unit := do
  let lblSkip ← freshLbl
  brCmpImm .eq obj 0 lblSkip
  brTestImm obj 1 false lblSkip
  let cn ← cI64 n
  callVoid rt.inc #[obj, cn]
  label lblSkip

def emitRcThunk (target : UInt32) (obj : VReg) (check : Bool) : BldM Unit := do
  let (st, len) ← pushArgs #[obj]
  let dc : RegClass := if check then .vec else .gpr
  emit (.call VReg.none dc target st len)

def emitInc (rt : RtIds) (obj : VReg) (n : UInt32) (check : Bool) : BldM Unit := do
  if n == 0 then return ()
  if n == 1 then
    emitRcThunk rt.inc obj check
    return ()
  let lblSkip ← freshLbl
  brCmpImm .eq obj 0 lblSkip
  brTestImm obj 1 false lblSkip
  let cn ← cI64 n.toNat
  callVoid rt.inc #[obj, cn]
  label lblSkip

def emitDec (rt : RtIds) (obj : VReg) (n : UInt32) (check : Bool) : BldM Unit := do
  if n == 0 then return ()
  if n == 1 then
    emitRcThunk rt.dec obj check
    return ()
  let lblSkip ← freshLbl
  brCmpImm .eq obj 0 lblSkip
  brTestImm obj 1 false lblSkip
  let cn ← cI64 n.toNat
  callVoid rt.dec #[obj, cn]
  label lblSkip

def emitAllocCtor (rt : RtIds) (tag nobjs total : Int) : BldM VReg := do
  if tag ≥ 0 && tag < 256 && nobjs ≥ 0 && nobjs < 256 && total ≥ 0 && total < 0x10000 then
    let packed ← cI64 (tag + nobjs * 256 + total * 65536)
    call rt.allocCtor #[packed]
  else
    let t ← cI64 tag
    let n ← cI64 nobjs
    let s ← cI64 total
    call rt.allocCtor #[t, n, s]

end Bld

end Martel.LeanIr
