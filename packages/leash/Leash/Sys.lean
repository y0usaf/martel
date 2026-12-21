import Leash.Bytes

namespace Leash.Sys

open Leash.Bytes

@[extern "dup2"] opaque cDup2 (a b : UInt32) : BaseIO UInt32
@[extern "fcntl"] opaque cFcntl (fd cmd arg : UInt32) : BaseIO UInt32
@[extern "close"] opaque cClose (fd : UInt32) : BaseIO UInt32
@[extern "lseek"] opaque cLseek (fd : UInt32) (off : UInt64) (whence : UInt32) : BaseIO UInt64
@[extern "fork"] opaque cFork : BaseIO UInt32
@[extern "pipe2"] opaque cPipe2 (addr : USize) (flags : UInt32) : BaseIO UInt32
@[extern "waitpid"] opaque cWaitpid (pid : UInt32) (status : USize) (opts : UInt32) : BaseIO UInt32
@[extern "syscall"] opaque cSyscall (nr : UInt64) (arg : UInt32) : BaseIO UInt64
@[extern "signal"] opaque cSignal (sig : UInt32) (handler : USize) : BaseIO USize
@[extern "mmap"] opaque cMmap (addr len : USize) (prot flags fd : UInt32) (off : UInt64) : BaseIO USize
@[extern "munmap"] opaque cMunmap (addr len : USize) : BaseIO UInt32
@[extern "read"] opaque cRead (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "write"] opaque cWrite (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "memrchr"] opaque cMemrchr (buf : USize) (c : UInt32) (n : USize) : BaseIO USize
@[extern "memfd_create"] opaque cMemfd (name : USize) (flags : UInt32) : BaseIO UInt32

def failed (r : UInt32) : Bool := r == 0xFFFFFFFF

def pageSize : USize := 65536

def withPage {α : Type} (act : USize → IO α) : IO α := do
  let page ← cMmap 0 pageSize 3 34 0xFFFFFFFF 0
  try act page
  finally
    let _ ← cMunmap page pageSize

def memfd : IO UInt32 := withPage fun page => do
  let fd ← cMemfd page 1
  if failed fd then throw (IO.userError "memfd_create failed")
  pure fd

def fdPath (fd : UInt32) : String := s!"/proc/self/fd/{fd}"

def closeFd (fd : UInt32) : IO Unit := do
  let _ ← cClose fd

def peek (addr : USize) (n : Nat) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  let m ← memfd
  try
    let _ ← cWrite m addr (USize.ofNat n)
    IO.FS.readBinFile (fdPath m)
  finally
    closeFd m

def moveHigh (fd : UInt32) : IO UInt32 := do
  let hi ← cFcntl fd 1030 10
  let _ ← cClose fd
  if failed hi then throw (IO.userError "too many open files")
  pure hi

def saveFd (fd : UInt32) : IO (Option UInt32) := do
  let copy ← cFcntl fd 1030 10
  pure (if failed copy then none else some copy)

def restoreFd (fd : UInt32) : Option UInt32 → IO Unit
  | some copy => do
    let _ ← cDup2 copy fd
    closeFd copy
  | none => closeFd fd

def isOpen (fd : UInt32) : IO Bool := do
  pure !(failed (← cFcntl fd 1 0))

def nextFreeFd : IO UInt32 := do
  let probe ← memfd
  closeFd probe
  pure probe

def openHigh (path : String) (mode : IO.FS.Mode) : IO UInt32 := do
  let low ← nextFreeFd
  let h ← IO.FS.Handle.mk path mode
  let hi ← cFcntl low 1030 10
  h.flush
  if failed hi then throw (IO.userError "too many open files")
  pure hi

def dataFd (data : ByteArray) : IO UInt32 := do
  let m ← memfd
  if !data.isEmpty then
    let h ← IO.FS.Handle.mk (fdPath m) .write
    h.write data
    h.flush
  moveHigh m

def writeOut (data : ByteArray) : IO Unit := do
  if data.isEmpty then return ()
  try
    let out ← IO.getStdout
    out.write data
    out.flush
  catch _ => pure ()

def writeErr (data : ByteArray) : IO Unit := do
  if data.isEmpty then return ()
  try
    let err ← IO.getStderr
    err.write data
    err.flush
  catch _ => pure ()

def seekPos (fd : UInt32) : IO (Option UInt64) := do
  let pos ← cLseek fd 0 1
  pure (if pos == 0xFFFFFFFFFFFFFFFF then none else some pos)

def readLoop (fd : UInt32) (page : USize) : Nat → ByteArray → IO ByteArray
  | 0, acc => pure acc
  | fuel + 1, acc => do
    let k ← cRead fd page pageSize
    let n := k.toNat
    if n == 0 || n > pageSize.toNat then pure acc
    else readLoop fd page fuel (acc ++ (← peek page n))

def readAll (fd : UInt32) : IO ByteArray := withPage fun page =>
  readLoop fd page (1 <<< 40) ByteArray.empty

def readByteLoop (fd : UInt32) (page : USize) (delim : UInt8) : Nat → Nat → ByteArray → IO (ByteArray × Bool)
  | 0, _, acc => pure (acc, false)
  | fuel + 1, len, acc => do
    let at_ := page + USize.ofNat len
    let k ← cRead fd at_ 1
    if k.toNat != 1 then
      pure (acc ++ (← peek page len), false)
    else if (← cMemrchr at_ delim.toUInt32 1) != 0 then
      pure (acc ++ (← peek page len), true)
    else if len + 1 ≥ pageSize.toNat then
      readByteLoop fd page delim fuel 0 (acc ++ (← peek page (len + 1)))
    else
      readByteLoop fd page delim fuel (len + 1) acc

def readSeekLoop (fd : UInt32) (page : USize) (delim : UInt8) : Nat → ByteArray → IO (ByteArray × Bool)
  | 0, acc => pure (acc, false)
  | fuel + 1, acc => do
    let k ← cRead fd page 4096
    let n := k.toNat
    if n == 0 || n > 4096 then pure (acc, false)
    else
      let chunk ← peek page n
      match chunk.findIdx? (· == delim) with
      | some i =>
        let _ ← cLseek fd (0 - UInt64.ofNat (n - i - 1)) 1
        pure (acc ++ chunk.extract 0 i, true)
      | none => readSeekLoop fd page delim fuel (acc ++ chunk)

def readDelim (fd : UInt32) (delim : UInt8) : IO (ByteArray × Bool) := do
  let seekable := (← seekPos fd).isSome
  withPage fun page =>
    if seekable then readSeekLoop fd page delim (1 <<< 40) ByteArray.empty
    else readByteLoop fd page delim (1 <<< 40) 0 ByteArray.empty

def readByte (fd : UInt32) : IO (Option UInt8) := withPage fun page => do
  let k ← cRead fd page 1
  if k.toNat != 1 then pure none
  else
    let b ← peek page 1
    pure (some (b.get! 0))

structure Pipe where
  rd : UInt32
  wr : UInt32

def le32 (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) |||
    ((b.get! (i + 2)).toUInt32 <<< 16) ||| ((b.get! (i + 3)).toUInt32 <<< 24)

def pipe : IO Pipe := do
  let (r, w) ← withPage fun page => do
    let rc ← cPipe2 page 0x80000
    if failed rc then throw (IO.userError "pipe failed")
    let b ← peek page 8
    pure (le32 b 0, le32 b 4)
  pure { rd := ← moveHigh r, wr := ← moveHigh w }

def defaultSigpipe : IO Unit := do
  let _ ← cSignal 13 0

def waitPid (pid : UInt32) : IO Int := withPage fun page => do
  let rc ← cWaitpid pid page 0
  if failed rc then pure 127
  else
    let st := (le32 (← peek page 4) 0).toNat
    pure (Int.ofNat (if st % 128 == 0 then st / 256 % 256 else 128 + st % 128))

def forkChild (act : IO Int) : IO UInt32 := do
  (← IO.getStdout).flush
  let pid ← cFork
  if failed pid then throw (IO.userError "fork failed")
  if pid == 0 then
    let code ← try act catch e =>
      writeErr (encode s!"leash: {e}\n")
      pure 1
    try (← IO.getStdout).flush catch _ => pure ()
    let _ ← cSyscall 231 (UInt32.ofNat (code % 256).toNat)
  pure pid

def withSavedFds {α : Type} (fds : List UInt32) (act : IO α) : IO α := do
  let saved ← fds.mapM (fun fd => do pure (fd, ← saveFd fd))
  try act
  finally
    for (fd, copy) in saved.reverse do
      restoreFd fd copy

def userFds : List UInt32 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def capture {α : Type} (act : IO α) : IO (α × ByteArray × ByteArray) := do
  (← IO.getStdout).flush
  let out ← moveHigh (← memfd)
  let err ← moveHigh (← memfd)
  try
    let res ← withSavedFds [1, 2] do
      let _ ← cDup2 out 1
      let _ ← cDup2 err 2
      let r ← act
      (← IO.getStdout).flush
      pure r
    pure (res, ← IO.FS.readBinFile (fdPath out), ← IO.FS.readBinFile (fdPath err))
  finally
    closeFd out
    closeFd err

def captureOut {α : Type} (act : IO α) : IO (α × ByteArray) := do
  (← IO.getStdout).flush
  let out ← moveHigh (← memfd)
  try
    let res ← withSavedFds userFds do
      let _ ← cDup2 out 1
      let r ← act
      (← IO.getStdout).flush
      pure r
    pure (res, ← IO.FS.readBinFile (fdPath out))
  finally
    closeFd out

end Leash.Sys
