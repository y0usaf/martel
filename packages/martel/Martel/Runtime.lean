import Martel.RtAlloc
import Martel.RtNum
import Martel.RtBignum
import Martel.RtStr

namespace Martel.LeanIr

open Martel.Ir

def rtStubs (rt : RtIds) : RtStubs :=
  { inc := rt.inc, dec := rt.dec, mtBss := bssMtFlag, allocCtor := rt.allocCtor }

def emitCoreRuntime (funcs : Array IrFunc) (rt : RtIds) (ro : RodataPool)
    (papArities : Array Nat) : Array IrFunc × RodataPool := Id.run do
  let mut fs := funcs
  let mut ro := ro
  fs := setFn fs rt.alloc (buildAlloc rt)
  fs := setFn fs rt.takeUnits (buildTakeUnits rt)
  fs := setFn fs rt.sweep buildSweep
  fs := setFn fs rt.giveBack (buildGiveBack rt)
  fs := setFn fs rt.wait (buildWait rt)
  fs := setFn fs rt.free buildFree
  fs := setFn fs rt.del (buildDel rt)
  fs := setFn fs rt.inc buildInc
  fs := setFn fs rt.dec (buildDec rt)
  fs := setFn fs rt.allocHandle (buildAllocHandle rt)
  fs := setFn fs rt.markPersistent (buildMarkPersistent rt)
  fs := setFn fs rt.memoSet (buildMemoSet rt)
  fs := setFn fs rt.isShared buildIsShared
  fs := setFn fs rt.reset (buildReset rt)
  fs := setFn fs rt.allocCtor (buildAllocCtor rt)
  for n in [1:9] do
    let aid := arrGetD rt.apply (n - 1) 0
    fs := setFn fs aid (buildApplyN rt n papArities)
  fs := setFn fs rt.intFromI64 (buildIntFromI64 rt)
  fs := setFn fs rt.natLog2 buildNatLog2
  fs := setFn fs rt.mpzNew (buildMpzNew rt)
  fs := setFn fs rt.mpzNormNat (buildMpzNormNat rt)
  fs := setFn fs rt.mpzNormInt (buildMpzNormInt rt)
  fs := setFn fs rt.mpnAdd buildMpnAdd
  fs := setFn fs rt.mpnSub buildMpnSub
  fs := setFn fs rt.mpnMul buildMpnMul
  fs := setFn fs rt.mpnDivMod (buildMpnDivMod rt)
  fs := setFn fs rt.mpnCmp buildMpnCmp
  fs := setFn fs rt.intMag (buildIntMag rt)
  fs := setFn fs rt.intFromSignNat (buildIntFromSignNat rt)
  fs := setFn fs rt.natAdd (buildNatAdd rt)
  fs := setFn fs rt.natSub (buildNatSub rt)
  fs := setFn fs rt.natMul (buildNatMul rt)
  fs := setFn fs rt.natDiv (buildNatDivMod rt false)
  fs := setFn fs rt.natMod (buildNatDivMod rt true)
  fs := setFn fs rt.natPow (buildNatPow rt)
  fs := setFn fs rt.natLand (buildNatBitop rt .and)
  fs := setFn fs rt.natLor (buildNatBitop rt .or)
  fs := setFn fs rt.natXor (buildNatBitop rt .xor)
  fs := setFn fs rt.natShl (buildNatShift rt false)
  fs := setFn fs rt.natShr (buildNatShift rt true)
  fs := setFn fs rt.natEq (buildNatCmp rt .eq)
  fs := setFn fs rt.natLe (buildNatCmp rt .le)
  fs := setFn fs rt.natLt (buildNatCmp rt .lt)
  fs := setFn fs rt.intOfNat (buildIntOfNat rt)
  fs := setFn fs rt.intNegSucc (buildIntNegSucc rt)
  fs := setFn fs rt.intAdd (buildIntAddSub rt false)
  fs := setFn fs rt.intSub (buildIntAddSub rt true)
  fs := setFn fs rt.intMul (buildIntMul rt)
  fs := setFn fs rt.intEdiv (buildIntEdivEmod rt false)
  fs := setFn fs rt.intEmod (buildIntEdivEmod rt true)
  fs := setFn fs rt.intNeg (buildIntNeg rt)
  fs := setFn fs rt.intNatAbs (buildIntMag rt)
  fs := setFn fs rt.intEq (buildIntCmp rt .eq)
  fs := setFn fs rt.intLe (buildIntCmp rt .le)
  fs := setFn fs rt.intLt (buildIntCmp rt .lt)
  fs := setFn fs rt.uintOfNat buildUintOfNat
  fs := setFn fs rt.uint64ToNat (buildUint64ToNat rt)
  fs := setFn fs rt.usizeRepr (buildUsizeRepr rt)
  fs := setFn fs rt.strFromBuf (buildStrFromBuf rt)
  fs := setFn fs rt.strAppend (buildStrAppend rt)
  fs := setFn fs rt.strPush (buildStrPush rt)
  fs := setFn fs rt.strEq buildStrEq
  fs := setFn fs rt.strLt buildStrLt
  fs := setFn fs rt.strOfList (buildStrOfList rt)
  fs := setFn fs rt.strToList (buildStrToList rt)
  fs := setFn fs rt.strOfByteArray (buildStrOfByteArray rt)
  let (fExt, ro') := buildStrExtract rt ro
  ro := ro'
  fs := setFn fs rt.strExtract fExt
  fs := setFn fs rt.strDecodeChar buildStrDecodeChar
  fs := setFn fs rt.strNext (buildStrNext rt)
  fs := setFn fs rt.strSet (buildStrSet rt)
  fs := setFn fs rt.strMemcmp buildStrMemcmp
  fs := setFn fs rt.baEmpty (buildBaEmpty rt)
  fs := setFn fs rt.baMk (buildBaMk rt)
  fs := setFn fs rt.baCopySlice (buildBaCopySlice rt)
  fs := setFn fs rt.baValidateUtf8 buildBaValidateUtf8
  fs := setFn fs rt.arrEmpty (buildArrEmpty rt)
  fs := setFn fs rt.arrMk (buildArrMk rt)
  fs := setFn fs rt.arrToList (buildArrToList rt)
  fs := setFn fs rt.arrPush (buildArrPush rt)
  fs := setFn fs rt.arrPop (buildArrPop rt)
  fs := setFn fs rt.arrSwap (buildArrSwap rt)
  fs := setFn fs rt.stMkRef (buildStMkRef rt)
  fs := setFn fs rt.stRefGet (buildStRefGet rt)
  fs := setFn fs rt.stRefSwap buildStRefSwap
  fs := setFn fs rt.panicCore (buildPanicCore rt)
  fs := setFn fs rt.dbgSleep (buildDbgSleep rt)
  return (fs, ro)

end Martel.LeanIr
