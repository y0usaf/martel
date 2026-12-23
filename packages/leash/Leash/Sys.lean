import Leash.Bytes
import Leash.Redirect

namespace Leash.Sys

open Leash.Bytes

@[extern "dup2"] opaque _root_.Posix.dup2 (a b : UInt32) : BaseIO UInt32
@[extern "fcntl"] opaque _root_.Posix.fcntl (fd cmd arg : UInt32) : BaseIO UInt32
@[extern "close"] opaque _root_.Posix.close (fd : UInt32) : BaseIO UInt32
@[extern "lseek"] opaque _root_.Posix.lseek (fd : UInt32) (off : UInt64) (whence : UInt32) : BaseIO UInt64
@[extern "fork"] opaque _root_.Posix.fork : BaseIO UInt32
@[extern "pipe2"] opaque _root_.Posix.pipe2 (addr : USize) (flags : UInt32) : BaseIO UInt32
@[extern "waitpid"] opaque _root_.Posix.waitpid (pid : UInt32) (status : USize) (opts : UInt32) : BaseIO UInt32
@[extern "syscall"] opaque _root_.Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize
@[extern "signal"] opaque _root_.Posix.signal (sig : UInt32) (handler : USize) : BaseIO USize
@[extern "mmap"] opaque _root_.Posix.mmap (addr len : USize) (prot flags fd : UInt32) (off : UInt64) : BaseIO USize
@[extern "munmap"] opaque _root_.Posix.munmap (addr len : USize) : BaseIO UInt32
@[extern "read"] opaque _root_.Posix.read (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "write"] opaque _root_.Posix.write (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "memrchr"] opaque _root_.Posix.memrchr (buf : USize) (c : UInt32) (n : USize) : BaseIO USize
@[extern "memfd_create"] opaque _root_.Posix.memfd (name : USize) (flags : UInt32) : BaseIO UInt32

def failed (r : UInt32) : Bool := r == 0xFFFFFFFF

def pageSize : USize := 65536

def withPage {α : Type} (act : USize → IO α) : IO α := do
  let page ← Posix.mmap 0 pageSize 3 34 0xFFFFFFFF 0
  try act page
  finally
    let _ ← Posix.munmap page pageSize

def memfd : IO UInt32 := withPage fun page => do
  let fd ← Posix.memfd page 1
  if failed fd then throw (IO.userError "memfd_create failed")
  pure fd

def fdPath (fd : UInt32) : String := s!"/proc/self/fd/{fd}"

def closeFd (fd : UInt32) : IO Unit := do
  let _ ← Posix.close fd

def peek (addr : USize) (n : Nat) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  let m ← memfd
  try
    let _ ← Posix.write m addr (USize.ofNat n)
    IO.FS.readBinFile (fdPath m)
  finally
    closeFd m

def moveHigh (fd : UInt32) : IO UInt32 := do
  let hi ← Posix.fcntl fd 1030 10
  let _ ← Posix.close fd
  if failed hi then throw (IO.userError "too many open files")
  pure hi

def saveFd (fd : UInt32) : IO (Option UInt32) := do
  let copy ← Posix.fcntl fd 1030 10
  pure (if failed copy then none else some copy)

def restoreFd (fd : UInt32) : Option UInt32 → IO Unit
  | some copy => do
    let _ ← Posix.dup2 copy fd
    closeFd copy
  | none => closeFd fd

def isOpen (fd : UInt32) : IO Bool := do
  pure !(failed (← Posix.fcntl fd 1 0))

def nextFreeFd : IO UInt32 := do
  let copy ← Posix.fcntl 0 1030 0
  let probe ← if failed copy then memfd else pure copy
  closeFd probe
  pure probe

def openHigh (path : String) (mode : IO.FS.Mode) : IO UInt32 := do
  let low ← nextFreeFd
  let h ← IO.FS.Handle.mk path mode
  let hi ← Posix.fcntl low 1030 10
  h.flush
  if low < 3 then closeFd low
  if failed hi then throw (IO.userError "too many open files")
  pure hi

def dataFd (data : ByteArray) : IO UInt32 := do
  let m ← memfd
  if !data.isEmpty then
    let h ← IO.FS.Handle.mk (fdPath m) .write
    h.write data
    h.flush
  moveHigh m

def pathCall (path : String) (call : USize → BaseIO USize) : IO USize := withPage fun page => do
  let text ← dataFd (encode path)
  let _ ← Posix.read text page pageSize
  closeFd text
  call page

def pathReachable (path : String) (mode : USize := 0) : IO Bool := do
  pure ((← pathCall path fun p => Posix.syscall6 21 p mode 0 0 0 0) == 0)

def isFifo (path : String) : IO Bool := withPage fun page => do
  let got ← pathCall path fun p => Posix.syscall6 4 p page 0 0 0 0
  if got != 0 then pure false
  else pure ((← peek page 32).get! 25 &&& 0xF0 == 0x10)

def chdir (path : String) : IO Bool := do
  pure ((← pathCall path fun p => Posix.syscall6 80 p 0 0 0 0 0) == 0)

def getcwd : IO (Option String) := withPage fun page => do
  let n := (← Posix.syscall6 79 page pageSize 0 0 0 0).toNat
  if n == 0 || n > pageSize.toNat then pure none
  else pure (some (decode (← peek page (n - 1))))

def keepDir {α : Type} (act : IO α) : IO α := do
  let dir ← moveHigh (← pathCall "/proc/self/cwd" fun p => Posix.syscall6 2 p 0o12200000 0 0 0 0).toUInt32
  try act
  finally
    let _ ← Posix.syscall6 81 dir.toUSize 0 0 0 0 0
    closeFd dir

def writeOut (s : FileRules.Stream) (data : FileRules.Text) : IO (Except IO.Error (FileRules.Took data)) := do
  try
    let h ← match s with
      | .out => IO.getStdout
      | .err => IO.getStderr
    h.write data.1
    h.flush
    pure (.ok ⟨data.1.size, data.2, Nat.le_refl _⟩)
  catch e => pure (.error e)

def writeErr (data : ByteArray) : IO Unit := do
  if data.isEmpty then return ()
  try
    let err ← IO.getStderr
    err.write data
    err.flush
  catch _ => pure ()

def seekPos (fd : UInt32) : IO (Option UInt64) := do
  let pos ← Posix.lseek fd 0 1
  pure (if pos == 0xFFFFFFFFFFFFFFFF then none else some pos)

def le32 (b : ByteArray) (i : Nat) : UInt32 :=
  (b.get! i).toUInt32 ||| ((b.get! (i + 1)).toUInt32 <<< 8) |||
    ((b.get! (i + 2)).toUInt32 <<< 16) ||| ((b.get! (i + 3)).toUInt32 <<< 24)

def noPid (r : USize) : Bool := r == 0 || r > 0x7fffffff

def le64 (n : Nat) : ByteArray :=
  (List.range 8).foldl (fun acc i => acc.push (UInt8.ofNat (n >>> (8 * i)))) ByteArray.empty

def loadLoop (fd : UInt32) (addr : USize) : Nat → Nat → IO Unit
  | 0, _ => pure ()
  | fuel + 1, left => do
    let n := (← Posix.read fd addr (USize.ofNat left)).toNat
    if n == 0 || n ≥ left then pure ()
    else loadLoop fd (addr + USize.ofNat n) fuel (left - n)

def withWords {α : Type} (words : List Nat) (act : USize → IO α) : IO α := withPage fun page => do
  let image ← dataFd (words.foldl (fun acc w => acc ++ le64 w) ByteArray.empty)
  loadLoop image page 4 (8 * words.length)
  closeFd image
  act page

def signalBit (sig : Nat) : Nat := 1 <<< (sig - 1)

def cpuMicros : IO (Nat × Nat) := withPage fun page => do
  let word := fun (data : ByteArray) (at_ : Nat) =>
    (List.range 8).foldr (fun i acc => acc * 256 + (data.get! (at_ + i)).toNat) 0
  let sample := fun (who : USize) => do
    let _ ← Posix.syscall6 98 who page 0 0 0 0
    let data ← peek page 32
    pure (word data 0 * 1000000 + word data 8, word data 16 * 1000000 + word data 24)
  let (u0, s0) ← sample 0
  let (u1, s1) ← sample (0 - 1)
  pure (u0 + u1, s0 + s1)

def ignoredSignals : IO Nat := do
  let text ← try IO.FS.readFile "/proc/self/status" catch _ => pure ""
  let digits := ((text.splitOn "SigIgn:\t")[1]?.getD "").toList.takeWhile Char.isAlphanum
  pure (digits.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0)

def ignoredAtStart (sig : Nat) : IO Bool := withPage fun page => do
  let _ ← Posix.syscall6 13 (USize.ofNat sig) 0 page 8 0 0
  pure ((← Posix.memrchr page 1 1) != 0)

def setSignalMask (mask : Nat) : IO Unit := withWords [mask] fun page => do
  let _ ← Posix.syscall6 14 2 page 0 8 0 0

def takeSignal (mask : Nat) : IO (Option Nat) := withWords [mask, 0, 0] fun page => do
  let got ← Posix.syscall6 128 page 0 (page + 8) 8 0 0
  pure (if noPid got then none else some got.toNat)

def pendingSignal (mask : Nat) : IO (Option Nat) := withPage fun page => do
  let _ ← Posix.syscall6 127 page 8 0 0 0 0
  let set := (le32 (← peek page 4) 0).toNat &&& mask
  pure ((List.range 32).find? (fun i => set.testBit i) |>.map (· + 1))

def signalsPending : IO Bool := withPage fun page => do
  let _ ← Posix.syscall6 127 page 8 0 0 0 0
  [0, 1, 2, 3].anyM fun (i : USize) => do pure ((← Posix.memrchr (page + i) 0 1) == 0)

def pollWait : Option Nat → IO USize
  | none => pure (0 - 1)
  | some deadline => do pure (USize.ofNat (min ((deadline - (← IO.monoNanosNow) + 999999) / 1000000) 2000000000))

def awaitWithin (deadline : Option Nat) (fd : UInt32) (mask : Nat) (beside : List UInt32 := []) : IO Bool := do
  let sig ← withWords [mask] fun page => Posix.syscall6 289 (0 - 1) page 8 0x80000 0 0
  let entry := fun (n : Nat) => n % 4294967296 + 4294967296
  let got ← withWords (entry fd.toNat :: entry sig.toNat :: beside.map (entry ·.toNat)) fun page => do
    Posix.syscall6 7 page (USize.ofNat (2 + beside.length)) (← pollWait deadline) 0 0 0
  closeFd sig.toUInt32
  pure (got != 0)

def awaitReady (fd : UInt32) (mask : Nat) (beside : List UInt32 := []) : IO Unit := do
  let _ ← awaitWithin none fd mask beside

def inputWaiting (fd : UInt32) : IO Bool := withPage fun page => do
  let _ ← Posix.syscall6 16 fd.toUSize 0x541B page 0 0 0
  [0, 1, 2, 3].anyM fun (i : USize) => do pure ((← Posix.memrchr (page + i) 0 1) == 0)

def readable (mask : Nat) (fd : UInt32) (deadline : Option Nat := none) : IO Bool := do
  if mask == 0 && deadline.isNone then return true
  if !(← awaitWithin deadline fd mask) then return false
  if mask == 0 then return true
  pure (← pendingSignal mask).isNone

def readLoop (mask : Nat) (fd : UInt32) (page : USize) : Nat → ByteArray → IO ByteArray
  | 0, acc => pure acc
  | fuel + 1, acc => do
    if !(← readable mask fd) then return acc
    let k ← Posix.read fd page pageSize
    let n := k.toNat
    if n == 0 || n > pageSize.toNat then pure acc
    else readLoop mask fd page fuel (acc ++ (← peek page n))

def readAll (fd : UInt32) (mask : Nat := 0) : IO ByteArray := withPage fun page =>
  readLoop mask fd page (1 <<< 40) ByteArray.empty

def readByteLoop (deadline : Option Nat) (mask : Nat) (fd : UInt32) (page : USize) (delim : UInt8) : Nat → Nat → ByteArray → IO (ByteArray × Bool)
  | 0, _, acc => pure (acc, false)
  | fuel + 1, len, acc => do
    if !(← readable mask fd deadline) then return (acc ++ (← peek page len), false)
    let at_ := page + USize.ofNat len
    let k ← Posix.read fd at_ 1
    if k.toNat != 1 then
      pure (acc ++ (← peek page len), false)
    else if (← Posix.memrchr at_ delim.toUInt32 1) != 0 then
      pure (acc ++ (← peek page len), true)
    else if len + 1 ≥ pageSize.toNat then
      readByteLoop deadline mask fd page delim fuel 0 (acc ++ (← peek page (len + 1)))
    else
      readByteLoop deadline mask fd page delim fuel (len + 1) acc

def readSeekLoop (fd : UInt32) (page : USize) (delim : UInt8) : Nat → ByteArray → IO (ByteArray × Bool)
  | 0, acc => pure (acc, false)
  | fuel + 1, acc => do
    let k ← Posix.read fd page 4096
    let n := k.toNat
    if n == 0 || n > 4096 then pure (acc, false)
    else
      let chunk ← peek page n
      match chunk.findIdx? (· == delim) with
      | some i =>
        let _ ← Posix.lseek fd (0 - UInt64.ofNat (n - i - 1)) 1
        pure (acc ++ chunk.extract 0 i, true)
      | none => readSeekLoop fd page delim fuel (acc ++ chunk)

def readDelim (fd : UInt32) (delim : UInt8) (mask : Nat := 0) (deadline : Option Nat := none) : IO (ByteArray × Bool) := do
  let seekable := (← seekPos fd).isSome
  withPage fun page =>
    if seekable then readSeekLoop fd page delim (1 <<< 40) ByteArray.empty
    else readByteLoop deadline mask fd page delim (1 <<< 40) 0 ByteArray.empty

def readByte (fd : UInt32) (mask : Nat := 0) (deadline : Option Nat := none) : IO (Option UInt8) := withPage fun page => do
  if !(← readable mask fd deadline) then return none
  let k ← Posix.read fd page 1
  if k.toNat != 1 then pure none
  else
    let b ← peek page 1
    pure (some (b.get! 0))

structure Pipe where
  rd : UInt32
  wr : UInt32

def pipe : IO Pipe := do
  let (r, w) ← withPage fun page => do
    let rc ← Posix.pipe2 page 0x80000
    if failed rc then throw (IO.userError "pipe failed")
    let b ← peek page 8
    pure (le32 b 0, le32 b 4)
  pure { rd := ← moveHigh r, wr := ← moveHigh w }

def defaultSigpipe (ignored : Bool := false) : IO Unit := do
  let _ ← Posix.signal 13 (if ignored then 1 else 0)

def exitOfStatus (st : Nat) : Int :=
  Int.ofNat (if st % 128 == 0 then st / 256 % 256 else 128 + st % 128)

def peekStatus (page : USize) : IO Nat := do
  pure (le32 (← peek page 4) 0).toNat

def decodeStatus (page : USize) : IO Int := do
  pure (exitOfStatus (← peekStatus page))

def waitPid (pid : UInt32) : IO Int := withPage fun page => do
  let rc ← Posix.waitpid pid page 0
  if failed rc then pure 127
  else decodeStatus page

def anyChild : USize := 0 - 1

def interrupted : USize := 0 - 4

def reapZombies : IO (List (Nat × Nat)) :=
  withPage fun page => do
    let mut seen := []
    repeat
      let got ← Posix.syscall6 61 anyChild page 1 0 0 0
      if noPid got then break
      seen := (got.toNat, ← peekStatus page) :: seen
    pure seen

inductive ChildState where
  | same
  | gone
  | changed (status : Nat)

def childState (pid : Nat) (block : Bool) : IO ChildState := withPage fun page => do
  let opts : USize := if block then 2 else 11
  repeat
    let got ← Posix.syscall6 61 (USize.ofNat pid) page opts 0 0 0
    if got == 0 then return .same
    if got ≤ 0x7fffffff then return .changed (← peekStatus page)
    if got != interrupted then break
  pure .gone

def nextWaitable (stops : Bool) : IO (Option Nat) := withPage fun page => do
  let opts : USize := if stops then 0x1000006 else 0x1000004
  repeat
    let got ← Posix.syscall6 247 0 0 page opts 0 0
    if got == 0 then return some (le32 (← peek page 20) 16).toNat
    if got != interrupted then break
  pure none

def reapUntil (targets others : List Nat) (stops : Bool := false) : IO (List (Nat × Nat)) := do
  let mut wanted := targets
  let mut known := targets ++ others
  let mut seen := []
  repeat
    if known.isEmpty || (wanted.isEmpty && !targets.isEmpty) then break
    let some pid ← nextWaitable stops | break
    if !known.contains pid then break
    if let .changed status ← childState pid false then seen := (pid, status) :: seen
    known := known.erase pid
    wanted := wanted.erase pid
  pure seen

def sendSignal (target : USize) (sig : Nat) : IO Bool := do
  pure ((← Posix.syscall6 62 target (USize.ofNat sig) 0 0 0 0) == 0)

def forkChild (act : IO Int) : IO UInt32 := do
  (← IO.getStdout).flush
  let pid ← Posix.fork
  if failed pid then throw (IO.userError "fork failed")
  if pid == 0 then
    let _ ← withPage fun page => Posix.syscall6 14 2 page 0 8 0 0
    let code ← try act catch e =>
      writeErr (encode s!"leash: {e}\n")
      pure 1
    try (← IO.getStdout).flush catch _ => pure ()
    let _ ← Posix.syscall6 231 (USize.ofNat (code % 256).toNat) 0 0 0 0 0
  pure pid

def selfPid : IO USize := Posix.syscall6 39 0 0 0 0 0 0

def setGroup (pid leader : Nat) : IO Unit := do
  let _ ← Posix.syscall6 109 (USize.ofNat pid) (USize.ofNat leader) 0 0 0 0

def giveTerminal (group : Nat) : IO Unit := do
  let tty ← pathCall "/dev/tty" fun p => Posix.syscall6 2 p 0o2000002 0 0 0 0
  if tty ≤ 0x7fffffff then
    let _ ← withWords [group] fun page => Posix.syscall6 16 tty 0x5410 page 0 0 0
    closeFd tty.toUInt32

def takeTerminal : IO Unit := do
  giveTerminal (← Posix.syscall6 111 0 0 0 0 0 0).toNat

def enterForeground (leader : Nat) : IO Unit := do
  setGroup 0 leader
  setSignalMask (signalBit 22)
  let own := (← selfPid).toNat
  giveTerminal (if leader == 0 then own else leader)
  setSignalMask 0

def watchFds (pids : List Nat) : IO (List UInt32) := do
  let fds ← pids.mapM fun pid => Posix.syscall6 434 (USize.ofNat pid) 0 0 0 0 0
  pure ((fds.filter (!noPid ·)).map (·.toUInt32))

def awaitChild (pid mask : Nat) (others : List Nat := []) : IO Unit := do
  let fd ← Posix.syscall6 434 (USize.ofNat pid) 0 0 0 0 0
  if noPid fd then IO.sleep 5
  else
    let beside ← watchFds others
    awaitReady fd.toUInt32 mask beside
    for other in beside do closeFd other
    closeFd fd.toUInt32

def exposeFd (fd : UInt32) : IO UInt32 := do
  for i in [0:54] do
    let slot := UInt32.ofNat (63 - i)
    if !(← isOpen slot) then
      let got ← Posix.fcntl fd 0 slot
      if got == slot then
        closeFd fd
        return slot
      if !(failed got) then closeFd got
  let got ← Posix.fcntl fd 0 64
  closeFd fd
  if failed got then throw (IO.userError "too many open files")
  pure got

def withSavedFds {α : Type} (fds : List UInt32) (act : IO α) : IO α := do
  let saved ← fds.mapM (fun fd => do pure (fd, ← saveFd fd))
  try act
  finally
    for (fd, copy) in saved.reverse do
      restoreFd fd copy

def userFds : List UInt32 := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

def captureMark : UInt32 := 60

def sessionMark : UInt32 := 61

def captureFd (mark : UInt32) : IO UInt32 := do
  let fd ← moveHigh (← memfd)
  let _ ← Posix.fcntl fd 4 1024
  let _ ← Posix.fcntl fd 10 mark
  pure fd

def flock (fd op : UInt32) : IO Bool := do
  repeat
    let got ← Posix.syscall6 73 fd.toUSize op.toUSize 0 0 0 0
    if got != interrupted then return got == 0
  pure false

def claimCaptures (terminal : Bool) : IO (List (UInt32 × UInt32)) := do
  let mut claimed := []
  for fd in userFds.drop 1 do
    let mark ← Posix.fcntl fd 11 0
    if terminal && mark == sessionMark then
      claimed := (fd, ← openHigh "/dev/tty" .readWrite) :: claimed
    else if mark == captureMark || mark == sessionMark then
      let own ← openHigh (fdPath fd) .append
      let _ ← flock own 1
      claimed := (fd, own) :: claimed
  pure claimed

def closeInternalFds : IO Unit := do
  for fd in [10:128] do
    let fd := UInt32.ofNat fd
    if (← Posix.fcntl fd 1 0) == 1 then closeFd fd

abbrev Tail := UInt32 × Nat × Bool

def drainTail (t : Tail) : IO (ByteArray × Option Tail) := do
  let (fd, pos, isErr) := t
  let idle ← flock fd 6
  let reader ← openHigh (fdPath fd) .read
  let _ ← Posix.lseek reader (UInt64.ofNat pos) 0
  let data ← if pos == 0 then IO.FS.readBinFile (fdPath fd) else readAll reader
  closeFd reader
  if idle then
    closeFd fd
    pure (data, none)
  else
    let next := pos + data.size
    let _ ← Posix.syscall6 285 fd.toUSize 3 0 (USize.ofNat next) 0 0
    pure (data, some (fd, next, isErr))

def drainTails (tails : List Tail) : IO (ByteArray × ByteArray × List Tail) := do
  let mut out := ByteArray.empty
  let mut err := ByteArray.empty
  let mut kept := []
  for t in tails do
    let (data, rest) ← drainTail t
    if t.2.2 then err := err ++ data else out := out ++ data
    kept := kept ++ rest.toList
  pure (out, err, kept)

def capture {α : Type} (tails : List Tail) (act : IO α) : IO (α × ByteArray × ByteArray × List Tail) := do
  (← IO.getStdout).flush
  let out ← captureFd sessionMark
  let err ← captureFd sessionMark
  try
    let res ← withSavedFds [1, 2] do
      let _ ← Posix.dup2 out 1
      let _ ← Posix.dup2 err 2
      let r ← act
      (← IO.getStdout).flush
      pure r
    pure (res, ← drainTails (tails ++ [(out, 0, false), (err, 0, true)]))
  catch e =>
    closeFd out
    closeFd err
    throw e

def captureOut {α : Type} (mask : Nat) (act : IO α) : IO (α × ByteArray) := keepDir do
  (← IO.getStdout).flush
  let out ← captureFd captureMark
  try
    let res ← withSavedFds userFds do
      let _ ← Posix.dup2 out 1
      let r ← act
      (← IO.getStdout).flush
      pure r
    if mask == 0 then
      let _ ← flock out 2
    else
      repeat
        if (← flock out 6) || (← pendingSignal mask).isSome then break
        IO.sleep 5
    pure (res, ← IO.FS.readBinFile (fdPath out))
  finally
    closeFd out

def execReplace (path : String) (argv env : List String) (cwd : String) : IO Unit := do
  let head := 8 * (argv.length + env.length + 2)
  let place := fun (acc : ByteArray × Nat) (s : String) =>
    let b := encode s
    ((acc.1 ++ b).push 0, acc.2 + b.size + 1)
  let strings := ([cwd, path] ++ argv ++ env).foldl place (ByteArray.empty, 0)
  let total := head + strings.2
  let base ← Posix.mmap 0 (USize.ofNat total) 3 34 0xFFFFFFFF 0
  let mut at_ := base.toNat + head
  let mut table := ByteArray.empty
  let cwdAt := at_
  at_ := at_ + (encode cwd).size + 1
  let pathAt := at_
  at_ := at_ + (encode path).size + 1
  for group in [argv, env] do
    for s in group do
      table := table ++ le64 at_
      at_ := at_ + (encode s).size + 1
    table := table ++ le64 0
  let image ← dataFd (table ++ strings.1)
  loadLoop image base total total
  closeFd image
  let _ ← Posix.syscall6 80 (USize.ofNat cwdAt) 0 0 0 0 0
  let _ ← Posix.syscall6 59 (USize.ofNat pathAt) base (base + USize.ofNat (8 * (argv.length + 1))) 0 0 0
  let _ ← Posix.munmap base (USize.ofNat total)

end Leash.Sys
