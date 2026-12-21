import Martel.RtExt

namespace Martel.LeanIr

open Martel.Ir Bld

def fastOr (n : Nat) (slow : UInt32) (body : Array VReg → UInt32 → BldM Unit) : IrFunc :=
  buildFn n .i64 fun ps => do
    let lSlow ← freshLbl
    body ps lSlow
    label lSlow
    tailCall slow ps

def brShared (o : VReg) (l : UInt32) : BldM Unit := do
  let rc ← load .u32 o 0
  brCmpImm .ne rc 1 l

def brMt (l : UInt32) : BldM Unit := do
  let a ← leaBss bssMtFlag
  let mt ← load .i64 a 0
  brCmpImm .ne mt 0 l

def emitFreePop (raw : VReg) (lSlow : UInt32) : BldM VReg := do
  brCmpImm .eq raw 0 lSlow
  brCmpImm .ugt raw 512 lSlow
  brMt lSlow
  let t ← ibinImm .add raw 15
  let sz ← ibinImm .and t (-16)
  let cls ← ibinImm .ushr sz 4
  let fl ← leaBss bssFreelist
  let head ← loadIdx .i64 fl cls 8 0
  let out ← allocI64
  let lBump ← freshLbl
  let lHave ← freshLbl
  brCmpImm .eq head 0 lBump
  let nx ← load .i64 head 8
  storeIdx .i64 fl cls 8 0 nx
  emit (.prefetchT0 { base := nx, disp := 8 })
  mov out head
  jmp lHave
  label lBump
  let curA ← leaBss bssHeapCur
  let cur ← load .i64 curA 0
  brCmpImm .eq cur 0 lSlow
  let endA ← leaBss bssHeapEnd
  let e ← load .i64 endA 0
  let bsz ← ibinImm .add sz 16
  let nxt ← ibin .add cur bsz
  brCmp .ugt nxt e lSlow
  store .i64 curA 0 nxt
  mov out cur
  label lHave
  store .i64 out 0 cls
  let o ← ibinImm .add out 16
  pure o

def buildAllocFast (rt : RtIds) : IrFunc := fastOr 1 rt.allocSlow fun ps lSlow => do
  let o ← emitFreePop (pArg ps 0) lSlow
  ret o

def buildAllocCtorFast (rt : RtIds) : IrFunc := fastOr 3 rt.allocCtorSlow fun ps lSlow => do
  let o ← emitFreePop (pArg ps 2) lSlow
  let t ← ibinImm .add (pArg ps 2) 15
  let sz ← ibinImm .and t (-16)
  storeImm .u32 o 0 1
  store .u16 o 4 sz
  store .u8 o 6 (pArg ps 1)
  store .u8 o 7 (pArg ps 0)
  ret o

def buildFreeFast (rt : RtIds) : IrFunc := buildFn 1 .unit fun ps => do
  let obj := pArg ps 0
  let lRet ← freshLbl
  let lSlow ← freshLbl
  brCmpImm .eq obj 0 lRet
  brTestImm obj 15 false lRet
  let blk ← ibinImm .sub obj 16
  let cls ← load .i64 blk 0
  brCmpImm .eq cls 0 lSlow
  brCmpImm .uge cls heapClasses lRet
  brMt lSlow
  storeImm .u32 obj 0 0
  let fl ← leaBss bssFreelist
  let head ← loadIdx .i64 fl cls 8 0
  store .i64 blk 8 head
  storeIdx .i64 fl cls 8 0 blk
  label lRet
  retVoid
  label lSlow
  tailCall rt.freeSlow ps

def buildArrPushFast (rt : RtIds) : IrFunc := fastOr 2 rt.arrPushSlow fun ps lSlow => do
  let arr := pArg ps 0
  brShared arr lSlow
  let sz ← load .i64 arr 8
  let cap ← load .i64 arr 16
  brCmp .uge sz cap lSlow
  storeIdx .i64 arr sz 8 24 (pArg ps 1)
  let sz1 ← ibinImm .add sz 1
  store .i64 arr 8 sz1
  ret arr

def buildBaPushFast (rt : RtIds) : IrFunc := fastOr 2 rt.baPushSlow fun ps lSlow => do
  let ba := pArg ps 0
  brShared ba lSlow
  let sz ← load .i64 ba 8
  let cap ← load .i64 ba 16
  brCmp .uge sz cap lSlow
  storeIdx .u8 ba sz 1 24 (pArg ps 1)
  let sz1 ← ibinImm .add sz 1
  store .i64 ba 8 sz1
  ret ba

def buildArrPopFast (rt : RtIds) : IrFunc := fastOr 1 rt.arrPopSlow fun ps lSlow => do
  let arr := pArg ps 0
  let sz ← load .i64 arr 8
  brCmpImm .eq sz 0 lSlow
  brShared arr lSlow
  let nsz ← ibinImm .sub sz 1
  let last ← loadIdx .i64 arr nsz 8 24
  store .i64 arr 8 nsz
  emitDec rt last 1 true
  ret arr

def buildArrSwapFast (rt : RtIds) : IrFunc := fastOr 3 rt.arrSwapSlow fun ps lSlow => do
  let arr := pArg ps 0
  let both ← ibin .and (pArg ps 1) (pArg ps 2)
  brTestImm both 1 true lSlow
  let iv ← ibinImm .ushr (pArg ps 1) 1
  let jv ← ibinImm .ushr (pArg ps 2) 1
  let sz ← load .i64 arr 8
  brCmp .uge iv sz lSlow
  brCmp .uge jv sz lSlow
  brShared arr lSlow
  let ei ← loadIdx .i64 arr iv 8 24
  let ej ← loadIdx .i64 arr jv 8 24
  storeIdx .i64 arr iv 8 24 ej
  storeIdx .i64 arr jv 8 24 ei
  ret arr

def buildArrUsetFast (rt : RtIds) : IrFunc := fastOr 3 rt.arrUsetSlow fun ps lSlow => do
  let arr := pArg ps 0
  brShared arr lSlow
  let old ← loadIdx .i64 arr (pArg ps 1) 8 24
  storeIdx .i64 arr (pArg ps 1) 8 24 (pArg ps 2)
  emitDec rt old 1 true
  ret arr

def emitFastRuntime (funcs : Array IrFunc) (rt : RtIds) : Array IrFunc :=
  let mv (fs : Array IrFunc) (fast slow : UInt32) (f : IrFunc) : Array IrFunc :=
    arrSet (arrSet fs slow.toNat (arrGetD fs fast.toNat {})) fast.toNat f
  let fs := mv funcs rt.alloc rt.allocSlow (buildAllocFast rt)
  let fs := mv fs rt.free rt.freeSlow (buildFreeFast rt)
  let fs := mv fs rt.allocCtor rt.allocCtorSlow (buildAllocCtorFast rt)
  let fs := mv fs rt.arrPush rt.arrPushSlow (buildArrPushFast rt)
  let fs := mv fs rt.arrPop rt.arrPopSlow (buildArrPopFast rt)
  let fs := mv fs rt.arrSwap rt.arrSwapSlow (buildArrSwapFast rt)
  let fs := mv fs rt.arrUset rt.arrUsetSlow (buildArrUsetFast rt)
  mv fs rt.baPush rt.baPushSlow (buildBaPushFast rt)

end Martel.LeanIr
