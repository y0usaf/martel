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
  fs := arrSet fs rt.alloc.toNat buildAlloc
  fs := arrSet fs rt.free.toNat buildFree
  fs := arrSet fs rt.del.toNat (buildDel rt)
  fs := arrSet fs rt.inc.toNat buildInc
  fs := arrSet fs rt.dec.toNat (buildDec rt)
  fs := arrSet fs rt.allocHandle.toNat (buildAllocHandle rt)
  fs := arrSet fs rt.markPersistent.toNat (buildMarkPersistent rt)
  fs := arrSet fs rt.memoSet.toNat (buildMemoSet rt)
  fs := arrSet fs rt.isShared.toNat buildIsShared
  fs := arrSet fs rt.reset.toNat (buildReset rt)
  fs := arrSet fs rt.allocCtor.toNat (buildAllocCtor rt)
  for n in [1:9] do
    let aid := arrGetD rt.apply (n - 1) 0
    fs := arrSet fs aid.toNat (buildApplyN rt n papArities)
  fs := arrSet fs rt.intFromI64.toNat (buildIntFromI64 rt)
  fs := arrSet fs rt.natLog2.toNat buildNatLog2
  fs := arrSet fs rt.mpzNew.toNat (buildMpzNew rt)
  fs := arrSet fs rt.mpzNormNat.toNat (buildMpzNormNat rt)
  fs := arrSet fs rt.mpzNormInt.toNat (buildMpzNormInt rt)
  fs := arrSet fs rt.mpnAdd.toNat buildMpnAdd
  fs := arrSet fs rt.mpnSub.toNat buildMpnSub
  fs := arrSet fs rt.mpnMul.toNat buildMpnMul
  fs := arrSet fs rt.mpnDivMod.toNat (buildMpnDivMod rt)
  fs := arrSet fs rt.mpnCmp.toNat buildMpnCmp
  fs := arrSet fs rt.intMag.toNat (buildIntMag rt)
  fs := arrSet fs rt.intFromSignNat.toNat (buildIntFromSignNat rt)
  fs := arrSet fs rt.natAdd.toNat (buildNatAdd rt)
  fs := arrSet fs rt.natSub.toNat (buildNatSub rt)
  fs := arrSet fs rt.natMul.toNat (buildNatMul rt)
  fs := arrSet fs rt.natDiv.toNat (buildNatDivMod rt false)
  fs := arrSet fs rt.natMod.toNat (buildNatDivMod rt true)
  fs := arrSet fs rt.natPow.toNat (buildNatPow rt)
  fs := arrSet fs rt.natLand.toNat (buildNatBitop rt .and)
  fs := arrSet fs rt.natLor.toNat (buildNatBitop rt .or)
  fs := arrSet fs rt.natXor.toNat (buildNatBitop rt .xor)
  fs := arrSet fs rt.natShl.toNat (buildNatShift rt false)
  fs := arrSet fs rt.natShr.toNat (buildNatShift rt true)
  fs := arrSet fs rt.natEq.toNat (buildNatCmp rt .eq)
  fs := arrSet fs rt.natLe.toNat (buildNatCmp rt .le)
  fs := arrSet fs rt.natLt.toNat (buildNatCmp rt .lt)
  fs := arrSet fs rt.intOfNat.toNat (buildIntOfNat rt)
  fs := arrSet fs rt.intNegSucc.toNat (buildIntNegSucc rt)
  fs := arrSet fs rt.intAdd.toNat (buildIntAddSub rt false)
  fs := arrSet fs rt.intSub.toNat (buildIntAddSub rt true)
  fs := arrSet fs rt.intMul.toNat (buildIntMul rt)
  fs := arrSet fs rt.intEdiv.toNat (buildIntEdivEmod rt false)
  fs := arrSet fs rt.intEmod.toNat (buildIntEdivEmod rt true)
  fs := arrSet fs rt.intNeg.toNat (buildIntNeg rt)
  fs := arrSet fs rt.intNatAbs.toNat (buildIntMag rt)
  fs := arrSet fs rt.intEq.toNat (buildIntCmp rt .eq)
  fs := arrSet fs rt.intLe.toNat (buildIntCmp rt .le)
  fs := arrSet fs rt.intLt.toNat (buildIntCmp rt .lt)
  fs := arrSet fs rt.uintOfNat.toNat buildUintOfNat
  fs := arrSet fs rt.uint64ToNat.toNat (buildUint64ToNat rt)
  fs := arrSet fs rt.usizeRepr.toNat (buildUsizeRepr rt)
  fs := arrSet fs rt.strFromBuf.toNat (buildStrFromBuf rt)
  fs := arrSet fs rt.strAppend.toNat (buildStrAppend rt)
  fs := arrSet fs rt.strPush.toNat (buildStrPush rt)
  fs := arrSet fs rt.strEq.toNat buildStrEq
  fs := arrSet fs rt.strLt.toNat buildStrLt
  fs := arrSet fs rt.strOfList.toNat (buildStrOfList rt)
  fs := arrSet fs rt.strToList.toNat (buildStrToList rt)
  fs := arrSet fs rt.strOfByteArray.toNat (buildStrOfByteArray rt)
  let (fExt, ro') := buildStrExtract rt ro
  ro := ro'
  fs := arrSet fs rt.strExtract.toNat fExt
  fs := arrSet fs rt.strDecodeChar.toNat buildStrDecodeChar
  fs := arrSet fs rt.strNext.toNat buildStrNext
  fs := arrSet fs rt.strSet.toNat (buildStrSet rt)
  fs := arrSet fs rt.strMemcmp.toNat buildStrMemcmp
  fs := arrSet fs rt.baEmpty.toNat (buildBaEmpty rt)
  fs := arrSet fs rt.baMk.toNat (buildBaMk rt)
  fs := arrSet fs rt.baCopySlice.toNat (buildBaCopySlice rt)
  fs := arrSet fs rt.baValidateUtf8.toNat buildBaValidateUtf8
  fs := arrSet fs rt.arrEmpty.toNat (buildArrEmpty rt)
  fs := arrSet fs rt.arrMk.toNat (buildArrMk rt)
  fs := arrSet fs rt.arrToList.toNat (buildArrToList rt)
  fs := arrSet fs rt.arrPush.toNat (buildArrPush rt)
  fs := arrSet fs rt.arrPop.toNat (buildArrPop rt)
  fs := arrSet fs rt.arrSwap.toNat (buildArrSwap rt)
  fs := arrSet fs rt.stMkRef.toNat (buildStMkRef rt)
  fs := arrSet fs rt.stRefGet.toNat (buildStRefGet rt)
  fs := arrSet fs rt.stRefSwap.toNat buildStRefSwap
  fs := arrSet fs rt.panicCore.toNat buildPanicCore
  fs := arrSet fs rt.dbgSleep.toNat (buildDbgSleep rt)
  return (fs, ro)

end Martel.LeanIr
