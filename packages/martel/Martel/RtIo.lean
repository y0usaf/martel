import Martel.RtIoCore
import Martel.RtIoProc

namespace Martel.LeanIr

open Martel.Ir

def emitIoRuntime (funcs : Array IrFunc) (rt : RtIds) (ro : RodataPool) :
    Array IrFunc × RodataPool := Id.run do
  let mut fs := funcs
  let mut ro := ro
  fs := setFn fs rt.ioMakeOk (buildIoMakeOk rt)
  fs := setFn fs rt.ioMakeErr (buildIoMakeErr rt)
  let (fErrno, ro') := buildIoErrnoErr rt ro
  ro := ro'
  fs := setFn fs rt.ioErrnoErr fErrno
  fs := setFn fs rt.ioStreamFlush (buildStreamFlush rt)
  fs := setFn fs rt.ioStreamRead (buildStreamRead rt)
  fs := setFn fs rt.ioStreamWrite (buildStreamWrite rt)
  fs := setFn fs rt.ioStreamGetline (buildStreamGetline rt)
  fs := setFn fs rt.ioStreamPutstr (buildStreamPutstr rt)
  fs := setFn fs rt.ioStreamIstty buildStreamIstty
  fs := setFn fs rt.ioMakeStream (buildMakeStream rt)
  fs := setFn fs rt.ioGetStdin (buildGetStdStream rt 0)
  fs := setFn fs rt.ioGetStdout (buildGetStdStream rt 1)
  fs := setFn fs rt.ioGetStderr (buildGetStdStream rt 2)
  fs := setFn fs rt.ioHandleMk (buildHandleMk rt)
  fs := setFn fs rt.ioHandleRead (buildHandleRead rt)
  fs := setFn fs rt.ioHandleWrite (buildHandleWrite rt)
  fs := setFn fs rt.ioHandlePutstr (buildHandlePutstr rt)
  fs := setFn fs rt.ioHandleFlush (buildHandleFlush rt)
  fs := setFn fs rt.ioCreateDir (buildCreateDir rt)
  fs := setFn fs rt.ioRemoveFile (buildRemoveFile rt)
  fs := setFn fs rt.ioRename (buildRename rt)
  fs := setFn fs rt.ioChmod (buildChmod rt)
  let (fRp, ro') := buildRealPath rt ro
  ro := ro'
  fs := setFn fs rt.ioRealPath fRp
  fs := setFn fs rt.ioCurrentDir (buildCurrentDir rt)
  let (fAp, ro') := buildAppPath rt ro
  ro := ro'
  fs := setFn fs rt.ioAppPath fAp
  fs := setFn fs rt.ioGetEnv (buildGetEnv rt)
  fs := setFn fs rt.ioMonoMs (buildMonoTime rt false)
  fs := setFn fs rt.ioMonoNs (buildMonoTime rt true)
  fs := setFn fs rt.ioMetadata (buildMetadata rt 4)
  fs := setFn fs rt.ioSymlinkMetadata (buildMetadata rt 6)
  fs := setFn fs rt.ioReadDir (buildReadDir rt)
  let (fSp, ro') := buildProcessSpawn rt ro
  ro := ro'
  fs := setFn fs rt.ioProcessSpawn fSp
  fs := setFn fs rt.ioChildWait (buildChildWait rt)
  fs := setFn fs rt.ioChildKill (buildChildKill rt)
  fs := setFn fs rt.ioChildTakeStdin (buildChildTakeStdin rt)
  fs := setFn fs rt.ioTaskTrampoline (buildTaskTrampoline rt)
  fs := setFn fs rt.ioAsTask (buildAsTask rt)
  fs := setFn fs rt.ioTaskGet (buildTaskGet rt)
  fs := setFn fs rt.ioTaskState buildTaskState
  fs := setFn fs rt.ioReadBinFileFast (buildReadBinFileFast rt)
  fs := setFn fs rt.ioFgRun buildFgRun
  fs := setFn fs rt.ioFgCont buildFgCont
  return (fs, ro)

end Martel.LeanIr
