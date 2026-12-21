import Martel.Builder
import Martel.RtBignum

namespace Martel.LeanIr

open Martel.Ir Bld

def setHdr (o : VReg) (rc cs other : Int) (tag : UInt8) : BldM Unit := do
  storeImm .u32 o 0 rc
  storeImm .u16 o 4 cs
  storeImm .u8 o 6 other
  storeImm .u8 o 7 tag.toNat

def allocArr (rt : RtIds) (sz cap : VReg) : BldM VReg := do
  let b24 ← cI64 24
  let bytes ← lea b24 cap 8 0
  let a ← call rt.alloc #[bytes]
  setHdr a 1 0 0 tagArray
  store .i64 a 8 sz
  store .i64 a 16 cap
  pure a

def allocBytes (rt : RtIds) (sz cap : VReg) : BldM VReg := do
  let total ← ibinImm .add cap 24
  let a ← call rt.alloc #[total]
  setHdr a 1 1 0 tagSArray
  store .i64 a 8 sz
  store .i64 a 16 cap
  pure a

def decObj (rt : RtIds) (o : VReg) : BldM Unit := do
  let c1 ← cI64 1
  callVoid rt.dec #[o, c1]

def maxInto (out x : VReg) : BldM Unit := do
  let l ← freshLbl
  brCmp .uge out x l
  mov out x
  label l

def buildArrExcl (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let arr := pArg ps 0
  let shared ← call rt.isShared #[arr]
  let lCopy ← freshLbl
  brCmpImm .ne shared 0 lCopy
  ret arr
  label lCopy
  let sz ← load .i64 arr 8
  let na ← allocArr rt sz sz
  let z ← cI64 0
  forUp z sz fun i => do
    let el ← loadIdx .i64 arr i 8 24
    emitIncInline rt el 1
    storeIdx .i64 na i 8 24 el
  decObj rt arr
  ret na

def buildArrUset (rt : RtIds) : IrFunc := buildFn 3 .i64 fun ps => do
  let a ← call rt.arrExcl #[pArg ps 0]
  let i := pArg ps 1
  let old ← loadIdx .i64 a i 8 24
  decObj rt old
  storeIdx .i64 a i 8 24 (pArg ps 2)
  ret a

def buildArrSetBang (rt : RtIds) : IrFunc := buildFn 3 .i64 fun ps => do
  let arr := pArg ps 0
  let idx := pArg ps 1
  let v := pArg ps 2
  let lBad ← freshLbl
  brTestImm idx 1 true lBad
  let i ← ibinImm .ushr idx 1
  let sz ← load .i64 arr 8
  brCmp .uge i sz lBad
  let r ← call rt.arrUset #[arr, i, v]
  ret r
  label lBad
  decObj rt v
  ret arr

def buildMkArray (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let n := pArg ps 0
  let v := pArg ps 1
  let sz ← call rt.uintOfNat #[n]
  decObj rt n
  let na ← allocArr rt sz sz
  let z ← cI64 0
  forUp z sz fun i => storeIdx .i64 na i 8 24 v
  let lZero ← freshLbl
  let lDone ← freshLbl
  brCmpImm .eq sz 0 lZero
  brCmpImm .eq sz 1 lDone
  brTestImm v 1 false lDone
  let cnt ← ibinImm .sub sz 1
  callVoid rt.inc #[v, cnt]
  jmp lDone
  label lZero
  decObj rt v
  label lDone
  ret na

def buildBaPush (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let ba := pArg ps 0
  let byte := pArg ps 1
  let sz ← load .i64 ba 8
  let cap ← load .i64 ba 16
  let shared ← call rt.isShared #[ba]
  let lGrow ← freshLbl
  brCmpImm .ne shared 0 lGrow
  brCmp .uge sz cap lGrow
  storeIdx .u8 ba sz 1 24 byte
  let sz1 ← ibinImm .add sz 1
  store .i64 ba 8 sz1
  ret ba
  label lGrow
  let ncap ← ibinImm .shl sz 1
  let c8 ← cI64 8
  maxInto ncap c8
  let szp ← ibinImm .add sz 1
  maxInto ncap szp
  let nb ← allocBytes rt szp ncap
  let z ← cI64 0
  forUp z sz fun i => do
    let bv ← loadIdx .u8 ba i 1 24
    storeIdx .u8 nb i 1 24 bv
  storeIdx .u8 nb sz 1 24 byte
  decObj rt ba
  ret nb

def emitTaskObj (rt : RtIds) (done : Int) (v : VReg) : BldM VReg := do
  let c48 ← cI64 48
  let t ← call rt.alloc #[c48]
  setHdr t 1 48 0 tagTask
  let d ← cI64 done
  store .i64 t 8 d
  store .i64 t 16 v
  let z ← cI64 0
  store .i64 t 24 z
  store .i64 t 32 z
  store .i64 t 40 z
  pure t

def buildTaskPure (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let t ← emitTaskObj rt 1 (pArg ps 0)
  ret t

def buildTaskMap (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let v ← call rt.ioTaskGet #[pArg ps 1]
  let r ← call (arrGetD rt.apply 0 0) #[pArg ps 0, v]
  let t ← call rt.taskPure #[r]
  ret t

def buildTaskBind (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let v ← call rt.ioTaskGet #[pArg ps 0]
  let r ← call (arrGetD rt.apply 0 0) #[pArg ps 1, v]
  ret r

def buildMapTask (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let v ← call rt.ioTaskGet #[pArg ps 1]
  let w ← cI64 1
  let r ← call (arrGetD rt.apply 1 0) #[pArg ps 0, v, w]
  let t ← call rt.taskPure #[r]
  ret t

def buildPromiseNew (rt : RtIds) : IrFunc := buildFn 0 .i64 fun _ => do
  let u ← cI64 1
  let t ← emitTaskObj rt 0 u
  ret t

def buildPromiseResolve (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let v := pArg ps 0
  let p := pArg ps 1
  let done ← allocI64
  emit (.atomicLoad done { base := p, index := VReg.none, disp := I32.ofInt 8, scale := 1 })
  let lAlready ← freshLbl
  brCmpImm .ne done 0 lAlready
  let c1 ← cI64 1
  let c16 ← cI64 16
  let sm ← call rt.allocCtor #[c1, c1, c16]
  store .i64 sm 8 v
  store .i64 p 16 sm
  emit .fence
  let one ← cI64 1
  emit (.atomicStore { base := p, index := VReg.none, disp := I32.ofInt 8, scale := 1 } one)
  let faddr ← ibinImm .add p 8
  let opWake ← cI64 129
  let all ← cI64 0x7fffffff
  let z ← cI64 0
  let _ ← syscall 202 #[faddr, opWake, all, z, z, z]
  let u ← cI64 1
  ret u
  label lAlready
  decObj rt v
  let u2 ← cI64 1
  ret u2

def buildSetStd (idx : Nat) (getId : UInt32) : IrFunc := buildFn 1 .i64 fun ps => do
  let slot ← leaBss (bssStdStreams + (8 * idx).toUInt32)
  let old ← load .i64 slot 0
  let lHave ← freshLbl
  brCmpImm .ne old 0 lHave
  let d ← call getId #[]
  mov old d
  label lHave
  store .i64 slot 0 (pArg ps 0)
  ret old

def buildRandomBytes (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let n := pArg ps 0
  let ba ← allocBytes rt n n
  let off ← cI64 0
  let lTop ← freshLbl
  let lDone ← freshLbl
  label lTop
  brCmp .uge off n lDone
  let base ← ibinImm .add ba 24
  let p ← ibin .add base off
  let rem ← ibin .sub n off
  let z ← cI64 0
  let r ← syscall 318 #[p, rem, z]
  brCmpImm .le r 0 lDone
  let o2 ← ibin .add off r
  mov off o2
  jmp lTop
  label lDone
  let ok ← call rt.ioMakeOk #[ba]
  ret ok

def murmurM : UInt64 := 0xc6a4a7935bd1e995

def emitMixHash (h k : VReg) : BldM VReg := do
  let m ← cU64 murmurM
  let k1 ← ibin .mul k m
  let s ← ibinImm .ushr k1 47
  let k2 ← ibin .xor k1 s
  let k3 ← ibin .xor k2 m
  let h1 ← ibin .xor h k3
  ibin .mul h1 m

def buildStrHash : IrFunc := buildFn 1 .i64 fun ps => do
  let s := pArg ps 0
  let msz ← load .i64 s 8
  let len ← ibinImm .sub msz 1
  let m ← cU64 murmurM
  let lm ← ibin .mul len m
  let h ← ibinImm .xor lm 11
  let nblk ← ibinImm .ushr len 3
  let z ← cI64 0
  forUp z nblk fun i => do
    let k ← loadIdx .i64 s i 8 32
    let k1 ← ibin .mul k m
    let sh ← ibinImm .ushr k1 47
    let k2 ← ibin .xor k1 sh
    let k3 ← ibin .mul k2 m
    let h1 ← ibin .xor h k3
    let h2 ← ibin .mul h1 m
    mov h h2
  let tail ← ibinImm .and len 7
  let lNoTail ← freshLbl
  brCmpImm .eq tail 0 lNoTail
  let tb ← ibinImm .shl nblk 3
  let t ← cI64 0
  let j ← allocI64
  mov j tail
  let lT ← freshLbl
  let lTe ← freshLbl
  label lT
  brCmpImm .eq j 0 lTe
  let j1 ← ibinImm .sub j 1
  mov j j1
  let pos ← ibin .add tb j
  let bv ← loadIdx .u8 s pos 1 32
  let ts ← ibinImm .shl t 8
  let t2 ← ibin .or ts bv
  mov t t2
  jmp lT
  label lTe
  let h3 ← ibin .xor h t
  let h4 ← ibin .mul h3 m
  mov h h4
  label lNoTail
  let f1 ← ibinImm .ushr h 47
  let h5 ← ibin .xor h f1
  let h6 ← ibin .mul h5 m
  let f2 ← ibinImm .ushr h6 47
  let h7 ← ibin .xor h6 f2
  ret h7

def buildStrIsValidPos : IrFunc := buildFn 2 .i64 fun ps => do
  let s := pArg ps 0
  let pos := pArg ps 1
  let lFalse ← freshLbl
  let lTrue ← freshLbl
  brTestImm pos 1 true lFalse
  let i ← ibinImm .ushr pos 1
  let msz ← load .i64 s 8
  let sz ← ibinImm .sub msz 1
  brCmp .ugt i sz lFalse
  brCmp .eq i sz lTrue
  let bv ← loadIdx .u8 s i 1 32
  let hi ← ibinImm .and bv 0xc0
  brCmpImm .eq hi 0x80 lFalse
  label lTrue
  let one ← cI64 1
  ret one
  label lFalse
  let z ← cI64 0
  ret z

def buildNameEq (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let a ← allocI64
  let b ← allocI64
  mov a (pArg ps 0)
  mov b (pArg ps 1)
  let lTrue ← freshLbl
  let lFalse ← freshLbl
  let lTop ← freshLbl
  label lTop
  brCmp .eq a b lTrue
  brTestImm a 1 false lFalse
  brTestImm b 1 false lFalse
  let ha ← load .i64 a 24
  let hb ← load .i64 b 24
  brCmp .ne ha hb lFalse
  let ta ← load .u8 a 7
  let tb ← load .u8 b 7
  brCmp .ne ta tb lFalse
  let fa ← load .i64 a 16
  let fb ← load .i64 b 16
  let eq ← allocI64
  let lNum ← freshLbl
  let lCmp ← freshLbl
  brCmpImm .ne ta 1 lNum
  let e1 ← call rt.strEq #[fa, fb]
  mov eq e1
  jmp lCmp
  label lNum
  let e2 ← call rt.natEq #[fa, fb]
  mov eq e2
  label lCmp
  brCmpImm .eq eq 0 lFalse
  let pa ← load .i64 a 8
  let pb ← load .i64 b 8
  mov a pa
  mov b pb
  jmp lTop
  label lTrue
  let one ← cI64 1
  ret one
  label lFalse
  let z ← cI64 0
  ret z

def buildNatGcd (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let x ← allocI64
  let y ← allocI64
  mov x (pArg ps 0)
  mov y (pArg ps 1)
  emitIncInline rt x 1
  emitIncInline rt y 1
  let lTop ← freshLbl
  let lDone ← freshLbl
  label lTop
  brCmpImm .eq y 1 lDone
  let t ← call rt.natMod #[x, y]
  decObj rt x
  mov x y
  mov y t
  jmp lTop
  label lDone
  ret x

structure RegionCtx where
  dBase : VReg
  dataSz : VReg
  delta : VReg
  deps : VReg
  nDeps : VReg

def emitFixPtr (cx : RegionCtx) (p : VReg) : BldM VReg := do
  let out ← allocI64
  mov out p
  let lDone ← freshLbl
  let lDeps ← freshLbl
  brTestImm p 1 false lDone
  let off ← ibin .sub p cx.dBase
  brCmp .uge off cx.dataSz lDeps
  let nv ← ibin .add p cx.delta
  mov out nv
  jmp lDone
  label lDeps
  let z ← cI64 0
  forUp z cx.nDeps fun j => do
    let r ← loadIdx .i64 cx.deps j 8 24
    let db ← load .i64 r 32
    let dsz ← load .i64 r 24
    let o2 ← ibin .sub p db
    let lNext ← freshLbl
    brCmp .uge o2 dsz lNext
    let root ← load .i64 r 16
    let boff ← load .i64 r 40
    let beg ← ibin .sub root boff
    let nv2 ← ibin .add beg o2
    mov out nv2
    jmp lDone
    label lNext
  label lDone
  pure out

def emitFixSlots (cx : RegionCtx) (obj n : VReg) (disp : Int) : BldM Unit := do
  let z ← cI64 0
  forUp z n fun i => do
    let v ← loadIdx .i64 obj i 8 disp
    let f ← emitFixPtr cx v
    storeIdx .i64 obj i 8 disp f

def buildRegionRead (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let fname := pArg ps 0
  let deps := pArg ps 1
  let z ← cI64 0
  let path ← ibinImm .add fname 32
  let dirfd ← cI64 (-100)
  let oflags ← cI64 0x80000
  let fd ← syscall 257 #[dirfd, path, oflags, z]
  let lOpenOk ← freshLbl
  brCmpImm .ge fd 0 lOpenOk
  let en ← ibin .sub z fd
  let r0 ← call rt.ioErrnoErr #[en, fname]
  ret r0
  label lOpenOk
  let stOff ← allocStack 144
  let st ← stackAddr stOff
  let _ ← syscall 5 #[fd, st]
  let size ← load .i64 st 48
  let hOff ← allocStack 96
  let hb ← stackAddr hOff
  let c88 ← cI64 88
  let got ← syscall 17 #[fd, hb, c88, z]
  let lBad ← freshLbl
  brCmpImm .ne got 88 lBad
  let m4 ← load .u32 hb 0
  brCmpImm .ne m4 0x61656c6f lBad
  let m5 ← load .u8 hb 4
  brCmpImm .ne m5 0x6e lBad
  let ver ← load .u8 hb 5
  let lVerOk ← freshLbl
  brCmpImm .eq ver 2 lVerOk
  brCmpImm .ne ver 3 lBad
  label lVerOk
  let flg ← load .u8 hb 6
  brCmpImm .ne flg 1 lBad
  brCmpImm .lt size 96 lBad
  let base ← load .i64 hb 80
  let prot ← cI64 3
  let mflags ← cI64 0x100002
  let buf ← syscall 9 #[base, size, prot, mflags, fd, z]
  let isMmap ← cI64 0
  let lAtBase ← freshLbl
  let lMapDone ← freshLbl
  let lMapFail ← freshLbl
  brCmp .eq buf base lAtBase
  let lSkipUnmap ← freshLbl
  brCmpImm .uge buf (-4095) lSkipUnmap
  let _ ← syscall 11 #[buf, size]
  label lSkipUnmap
  let pflags ← cI64 2
  let buf2 ← syscall 9 #[z, size, prot, pflags, fd, z]
  brCmpImm .uge buf2 (-4095) lMapFail
  mov buf buf2
  jmp lMapDone
  label lAtBase
  let one ← cI64 1
  mov isMmap one
  label lMapDone
  let _ ← syscall 3 #[fd]
  let dataOff ← cI64 88
  let dataSz ← ibinImm .sub size 88
  let lV2 ← freshLbl
  let lUnsupported ← freshLbl
  brCmpImm .ne ver 3 lV2
  let dsz ← load .i64 buf 88
  mov dataSz dsz
  let c96 ← cI64 96
  mov dataOff c96
  let ncl ← loadIdx .u32 buf dsz 1 96
  brCmpImm .ne ncl 0 lUnsupported
  label lV2
  let dBegin ← ibin .add buf dataOff
  let dBase ← ibin .add base dataOff
  let delta ← ibin .sub buf base
  let need ← icmpImm .ne delta 0
  let nDeps ← load .i64 deps 8
  forUp z nDeps fun j => do
    let r ← loadIdx .i64 deps j 8 24
    let root ← load .i64 r 16
    let boff ← load .i64 r 40
    let beg ← ibin .sub root boff
    let db ← load .i64 r 32
    let lSame ← freshLbl
    brCmp .eq beg db lSame
    let o ← cI64 1
    mov need o
    label lSame
  let root0 ← load .i64 dBegin 0
  let rootV ← allocI64
  mov rootV root0
  let lNoReloc ← freshLbl
  brCmpImm .eq need 0 lNoReloc
  let cx : RegionCtx := { dBase, dataSz, delta, deps, nDeps }
  let fr ← emitFixPtr cx root0
  mov rootV fr
  let cur ← ibinImm .add dBegin 8
  let endp ← ibin .add dBegin dataSz
  let lTop ← freshLbl
  let lAdv ← freshLbl
  let sz ← allocI64
  label lTop
  brCmp .uge cur endp lNoReloc
  let tag ← load .u8 cur 7
  let lNotCtor ← freshLbl
  brCmpImm .ugt tag 244 lNotCtor
  let n ← load .u8 cur 6
  emitFixSlots cx cur n 8
  let csz ← load .u16 cur 4
  mov sz csz
  jmp lAdv
  label lNotCtor
  let lNotArr ← freshLbl
  brCmpImm .ne tag 246 lNotArr
  let an ← load .i64 cur 8
  emitFixSlots cx cur an 24
  let acap ← load .i64 cur 16
  let b24 ← cI64 24
  let asz ← lea b24 acap 8 0
  mov sz asz
  jmp lAdv
  label lNotArr
  let lNotSArr ← freshLbl
  brCmpImm .ne tag 248 lNotSArr
  let esz ← load .u8 cur 6
  let scap ← load .i64 cur 16
  let sb ← ibin .mul esz scap
  let ssz ← ibinImm .add sb 24
  mov sz ssz
  jmp lAdv
  label lNotSArr
  let lNotStr ← freshLbl
  brCmpImm .ne tag 249 lNotStr
  let tcap ← load .i64 cur 16
  let tsz ← ibinImm .add tcap 32
  mov sz tsz
  jmp lAdv
  label lNotStr
  brCmpImm .ne tag 250 lUnsupported
  let md ← load .i64 cur 16
  let md2 ← ibin .add md delta
  store .i64 cur 16 md2
  let msz ← load .u32 cur 12
  let mx ← ibinImm .shl msz 32
  let ms ← ibinImm .shr mx 32
  let lPos ← freshLbl
  brCmpImm .ge ms 0 lPos
  let mneg ← ibin .sub z ms
  mov ms mneg
  label lPos
  let b24m ← cI64 24
  let mbytes ← lea b24m ms 8 0
  mov sz mbytes
  label lAdv
  let s7 ← ibinImm .add sz 7
  let s8 ← ibinImm .and s7 (-8)
  brCmpImm .eq s8 0 lUnsupported
  let nc ← ibin .add cur s8
  mov cur nc
  jmp lTop
  label lNoReloc
  let c0 ← cI64 0
  let c2 ← cI64 2
  let c56 ← cI64 56
  let reg ← call rt.allocCtor #[c0, c2, c56]
  emitIncInline rt fname 1
  store .i64 reg 8 fname
  store .i64 reg 16 rootV
  store .i64 reg 24 size
  store .i64 reg 32 base
  let boffV ← ibin .sub rootV buf
  store .i64 reg 40 boffV
  store .u8 reg 48 isMmap
  let c24 ← cI64 24
  let pair ← call rt.allocCtor #[c0, c2, c24]
  store .i64 pair 8 rootV
  store .i64 pair 16 reg
  let ok ← call rt.ioMakeOk #[pair]
  ret ok
  label lUnsupported
  let _ ← syscall 11 #[buf, size]
  let e95 ← cI64 95
  let r1 ← call rt.ioErrnoErr #[e95, fname]
  ret r1
  label lMapFail
  let _ ← syscall 3 #[fd]
  let e12 ← cI64 12
  let r2 ← call rt.ioErrnoErr #[e12, fname]
  ret r2
  label lBad
  let _ ← syscall 3 #[fd]
  let e22 ← cI64 22
  let r3 ← call rt.ioErrnoErr #[e22, fname]
  ret r3

def emitExtRuntime (funcs : Array IrFunc) (rt : RtIds) : Array IrFunc := Id.run do
  let mut fs := funcs
  fs := arrSet fs rt.arrExcl.toNat (buildArrExcl rt)
  fs := arrSet fs rt.arrUset.toNat (buildArrUset rt)
  fs := arrSet fs rt.arrSetBang.toNat (buildArrSetBang rt)
  fs := arrSet fs rt.mkArray.toNat (buildMkArray rt)
  fs := arrSet fs rt.baPush.toNat (buildBaPush rt)
  fs := arrSet fs rt.taskPure.toNat (buildTaskPure rt)
  fs := arrSet fs rt.taskMap.toNat (buildTaskMap rt)
  fs := arrSet fs rt.taskBind.toNat (buildTaskBind rt)
  fs := arrSet fs rt.mapTask.toNat (buildMapTask rt)
  fs := arrSet fs rt.promiseNew.toNat (buildPromiseNew rt)
  fs := arrSet fs rt.promiseResolve.toNat (buildPromiseResolve rt)
  fs := arrSet fs rt.setStdin.toNat (buildSetStd 0 rt.ioGetStdin)
  fs := arrSet fs rt.setStdout.toNat (buildSetStd 1 rt.ioGetStdout)
  fs := arrSet fs rt.setStderr.toNat (buildSetStd 2 rt.ioGetStderr)
  fs := arrSet fs rt.randomBytes.toNat (buildRandomBytes rt)
  fs := arrSet fs rt.strHash.toNat buildStrHash
  fs := arrSet fs rt.strIsValidPos.toNat buildStrIsValidPos
  fs := arrSet fs rt.nameEq.toNat (buildNameEq rt)
  fs := arrSet fs rt.natGcd.toNat (buildNatGcd rt)
  fs := arrSet fs rt.regionRead.toNat (buildRegionRead rt)
  return fs

end Martel.LeanIr
