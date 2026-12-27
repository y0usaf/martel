namespace Tsp.Sys

@[extern "close"] opaque _root_.Posix.close (fd : UInt32) : BaseIO UInt32
@[extern "mmap"] opaque _root_.Posix.mmap (addr len : USize) (prot flags fd : UInt32) (off : UInt64) : BaseIO USize
@[extern "munmap"] opaque _root_.Posix.munmap (addr len : USize) : BaseIO UInt32
@[extern "read"] opaque _root_.Posix.read (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "write"] opaque _root_.Posix.write (fd : UInt32) (buf n : USize) : BaseIO USize
@[extern "memfd_create"] opaque _root_.Posix.memfd (name : USize) (flags : UInt32) : BaseIO UInt32
@[extern "syscall"] opaque _root_.Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize

def narrowFailed (r : UInt32) : Bool := r == 0xFFFFFFFF

def failed (r : USize) : Bool := r.toUInt64 ≥ 0xFFFFFFFFFFFFF000

def errno (r : USize) : Nat := if failed r then (0 - r).toNat else 0

def call (nr : USize) (a b c d : USize := 0) : IO USize := Posix.syscall6 nr a b c d 0 0

def pageSize : Nat := 65536

def withPage {α : Type} (act : USize → IO α) : IO α := do
  let page ← Posix.mmap 0 (USize.ofNat pageSize) 3 34 0xFFFFFFFF 0
  if failed page then throw (IO.userError "mmap failed")
  try act page
  finally
    let _ ← Posix.munmap page (USize.ofNat pageSize)

def closeFd (fd : UInt32) : IO Unit := do
  let _ ← Posix.close fd

def withMem {α : Type} (act : UInt32 → String → IO α) : IO α := do
  let fd ← withPage fun page => Posix.memfd page 1
  if narrowFailed fd then throw (IO.userError "memfd_create failed")
  try act fd s!"/proc/self/fd/{fd}"
  finally closeFd fd

def peek (addr : USize) (n : Nat) : IO ByteArray := do
  if n == 0 then return ByteArray.empty
  withMem fun fd path => do
    let _ ← Posix.write fd addr (USize.ofNat n)
    let got ← IO.FS.readBinFile path
    if got.size != n then throw (IO.userError "reading memory failed")
    pure got

def poke (addr : USize) (data : ByteArray) : IO Unit := do
  if data.isEmpty then return ()
  withMem fun fd path => do
    let h ← IO.FS.Handle.mk path .write
    h.write data
    h.flush
    if (← Posix.read fd addr (USize.ofNat data.size)).toNat != data.size then throw (IO.userError "writing memory failed")

def le (width n : Nat) : ByteArray :=
  (List.range width).foldl (fun b i => b.push (UInt8.ofNat (n >>> (8 * i)))) ByteArray.empty

def readLe (b : ByteArray) (at_ width : Nat) : Nat :=
  (List.range width).foldl (fun n i => n ||| ((b.get! (at_ + i)).toNat <<< (8 * i))) 0

def zeros (n : Nat) : ByteArray := le n 0

inductive Chunk where
  | data (bytes : ByteArray)
  | closed
  | later

def readSome (fd : UInt32) : IO Chunk := withPage fun page => do
  let got ← Posix.read fd page (USize.ofNat pageSize)
  if failed got then
    let e := errno got
    pure (if e == 4 || e == 11 then .later else .closed)
  else if got == 0 then pure .closed
  else pure (.data (← peek page got.toNat))

def writeLoop (fd : UInt32) (page : USize) (size : Nat) : Nat → Nat → IO Bool
  | 0, _ => pure false
  | fuel + 1, sent => do
    if sent ≥ size then return true
    let k ← Posix.write fd (page + USize.ofNat sent) (USize.ofNat (size - sent))
    if failed k || k == 0 then return false
    writeLoop fd page size fuel (sent + k.toNat)

def writePages (fd : UInt32) (page : USize) (data : ByteArray) : Nat → Nat → IO Bool
  | 0, _ => pure true
  | fuel + 1, at_ => do
    if at_ ≥ data.size then return true
    let part := data.extract at_ (at_ + pageSize)
    poke page part
    if ← writeLoop fd page part.size (part.size + 1) 0 then
      writePages fd page data fuel (at_ + pageSize)
    else pure false

def writeAll (fd : UInt32) (data : ByteArray) : IO Bool := withPage fun page =>
  writePages fd page data (data.size / pageSize + 2) 0

structure Ready where
  fd : UInt32
  readable : Bool
  closed : Bool

def poll (fds : List UInt32) (timeout : Option Nat) : IO (List Ready) := withPage fun page => do
  poke page (fds.foldl (fun b fd => b ++ le 4 fd.toNat ++ le 4 1) ByteArray.empty)
  let wait : USize := match timeout with
    | some ms => USize.ofNat (min ms 0x7FFFFFFF)
    | none => 0xFFFFFFFFFFFFFFFF
  let r ← call 7 page (USize.ofNat fds.length) wait
  if failed r then
    if errno r == 4 then return []
    throw (IO.userError s!"poll failed: errno {errno r}")
  if r == 0 then return []
  let out ← peek page (8 * fds.length)
  pure <| (fds.zipIdx.map fun (fd, i) =>
    let got := readLe out (8 * i + 6) 2
    { fd, readable := got &&& 1 != 0, closed := got &&& 0x38 != 0 : Ready }).filter
      fun r => r.readable || r.closed

def isTty (fd : UInt32) : IO Bool := withPage fun page => do
  pure !(failed (← call 16 (USize.ofNat fd.toNat) 0x5401 page))

def rawByte (i b : Nat) : Nat :=
  match i with
  | 0 => b &&& 0xCD
  | 1 => b &&& 0xFA
  | 8 => b ||| 0x30
  | 9 => b &&& 0xFE
  | 12 => b &&& 0xF4
  | 13 => b &&& 0x7F
  | 22 => 0
  | 23 => 1
  | _ => b

def rawMode (saved : ByteArray) : ByteArray :=
  (List.range saved.size).foldl
    (fun b i => b.push (UInt8.ofNat (rawByte i (saved.get! i).toNat))) ByteArray.empty

def setTermios (fd : UInt32) (mode : ByteArray) : IO Unit := withPage fun page => do
  poke page mode
  let _ ← call 16 (USize.ofNat fd.toNat) 0x5402 page

def enterRaw (fd : UInt32) : IO (Option ByteArray) := withPage fun page => do
  if failed (← call 16 (USize.ofNat fd.toNat) 0x5401 page) then return none
  let saved ← peek page 36
  setTermios fd (rawMode saved)
  pure (some saved)

def endSignals : ByteArray := le 8 0x4001

def maskSignals (block : Bool) : IO ByteArray := withPage fun page => do
  poke page endSignals
  let _ ← call 14 (if block then 0 else 1) page (page + 8) 8
  peek (page + 8) 8

def setMask (mask : ByteArray) : IO Unit := withPage fun page => do
  poke page mask
  let _ ← call 14 2 page 0 8

def signalFd : IO UInt32 := do
  let _ ← maskSignals true
  let fd ← withPage fun page => do
    poke page endSignals
    call 289 0xFFFFFFFFFFFFFFFF page 8 0x80800
  if failed fd then throw (IO.userError "signalfd failed")
  pure fd.toUInt32

def openAt (path : String) (flags : USize) : IO (Option UInt32) := withPage fun page => do
  poke page (path.toUTF8.push 0)
  let fd ← call 257 0xFFFFFFFFFFFFFF9C page flags
  pure (if failed fd then none else some fd.toUInt32)

def openRead (path : String) : IO (Option UInt32) := openAt path 0x80000

def readAt (fd : UInt32) (at_ size : Nat) : IO ByteArray := withPage fun page => do
  let n ← call 17 fd.toUSize page (USize.ofNat (min size pageSize)) (USize.ofNat at_)
  if failed n then throw (IO.userError "read failed")
  peek page n.toNat

def connectUnix (path : String) : IO (Except Nat UInt32) := do
  let name := path.toUTF8
  if name.size ≥ 108 || name.isEmpty then return .error 36
  let fd ← call 41 1 0x80001 0
  if failed fd then return .error (errno fd)
  let r ← withPage fun page => do
    poke page (le 2 1 ++ name ++ zeros (108 - name.size))
    call 42 fd page 110
  if failed r then
    closeFd fd.toUInt32
    return .error (errno r)
  pure (.ok fd.toUInt32)

structure Proc where
  fd : UInt32
  child : IO.Process.Child { stdin := .piped, stdout := .inherit, stderr := .null }

def start (cmd : String) (args : Array String) : IO Proc := do
  let (rd, wr) ← withPage fun page => do
    if failed (← call 293 page 0x80000) then throw (IO.userError "pipe2 failed")
    let b ← peek page 8
    pure (UInt32.ofNat (readLe b 0 4), UInt32.ofNat (readLe b 4 4))
  let keep ← call 72 1 1030 10
  let _ ← call 33 (USize.ofNat wr.toNat) 1
  let mask ← maskSignals false
  try
    let child ← IO.Process.spawn
      { cmd, args, stdin := .piped, stdout := .inherit, stderr := .null }
    pure { fd := rd, child }
  catch e =>
    closeFd rd
    throw e
  finally
    setMask mask
    let _ ← call 33 keep 1
    closeFd keep.toUInt32
    closeFd wr

def Proc.finish (p : Proc) : IO UInt32 := do
  closeFd p.fd
  p.child.wait

end Tsp.Sys
