import Martel.RtIoCore
import Martel.RtIoProc

namespace Martel.LeanIr

open Martel.Ir

def emitIoRuntime (funcs : Array IrFunc) (rt : RtIds) (ro : RodataPool) :
    Array IrFunc × RodataPool := Id.run do
  let mut fs := funcs
  let mut ro := ro
  fs := arrSet fs rt.ioMakeOk.toNat (buildIoMakeOk rt)
  fs := arrSet fs rt.ioMakeErr.toNat (buildIoMakeErr rt)
  let (fErrno, ro') := buildIoErrnoErr rt ro
  ro := ro'
  fs := arrSet fs rt.ioErrnoErr.toNat fErrno
  fs := arrSet fs rt.ioStreamFlush.toNat (buildStreamFlush rt)
  fs := arrSet fs rt.ioStreamRead.toNat (buildStreamRead rt)
  fs := arrSet fs rt.ioStreamWrite.toNat (buildStreamWrite rt)
  fs := arrSet fs rt.ioStreamGetline.toNat (buildStreamGetline rt)
  fs := arrSet fs rt.ioStreamPutstr.toNat (buildStreamPutstr rt)
  fs := arrSet fs rt.ioStreamIstty.toNat buildStreamIstty
  fs := arrSet fs rt.ioMakeStream.toNat (buildMakeStream rt)
  fs := arrSet fs rt.ioGetStdin.toNat (buildGetStdStream rt 0)
  fs := arrSet fs rt.ioGetStdout.toNat (buildGetStdStream rt 1)
  fs := arrSet fs rt.ioGetStderr.toNat (buildGetStdStream rt 2)
  fs := arrSet fs rt.ioHandleMk.toNat (buildHandleMk rt)
  fs := arrSet fs rt.ioHandleRead.toNat (buildHandleRead rt)
  fs := arrSet fs rt.ioHandleWrite.toNat (buildHandleWrite rt)
  fs := arrSet fs rt.ioHandlePutstr.toNat (buildHandlePutstr rt)
  fs := arrSet fs rt.ioHandleFlush.toNat (buildHandleFlush rt)
  fs := arrSet fs rt.ioCreateDir.toNat (buildCreateDir rt)
  fs := arrSet fs rt.ioRemoveFile.toNat (buildRemoveFile rt)
  let (fRp, ro') := buildRealPath rt ro
  ro := ro'
  fs := arrSet fs rt.ioRealPath.toNat fRp
  fs := arrSet fs rt.ioCurrentDir.toNat (buildCurrentDir rt)
  let (fAp, ro') := buildAppPath rt ro
  ro := ro'
  fs := arrSet fs rt.ioAppPath.toNat fAp
  fs := arrSet fs rt.ioGetEnv.toNat (buildGetEnv rt)
  fs := arrSet fs rt.ioMonoMs.toNat (buildMonoTime rt false)
  fs := arrSet fs rt.ioMonoNs.toNat (buildMonoTime rt true)
  fs := arrSet fs rt.ioMetadata.toNat (buildMetadata rt 4)
  fs := arrSet fs rt.ioSymlinkMetadata.toNat (buildMetadata rt 6)
  fs := arrSet fs rt.ioReadDir.toNat (buildReadDir rt)
  let (fSp, ro') := buildProcessSpawn rt ro
  ro := ro'
  fs := arrSet fs rt.ioProcessSpawn.toNat fSp
  fs := arrSet fs rt.ioChildWait.toNat (buildChildWait rt)
  fs := arrSet fs rt.ioChildKill.toNat (buildChildKill rt)
  fs := arrSet fs rt.ioChildTakeStdin.toNat (buildChildTakeStdin rt)
  fs := arrSet fs rt.ioTaskTrampoline.toNat (buildTaskTrampoline rt)
  fs := arrSet fs rt.ioAsTask.toNat (buildAsTask rt)
  fs := arrSet fs rt.ioTaskGet.toNat (buildTaskGet rt)
  fs := arrSet fs rt.ioTaskState.toNat buildTaskState
  fs := arrSet fs rt.ioReadBinFileFast.toNat (buildReadBinFileFast rt)
  fs := arrSet fs rt.ioFgRun.toNat buildFgRun
  fs := arrSet fs rt.ioFgCont.toNat buildFgCont
  return (fs, ro)

end Martel.LeanIr
