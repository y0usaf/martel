import Cleanker.Batch
import Cleanker.Sys

namespace Cleanker.Kernel

open Cleanker.Save

@[extern "syscall"] opaque _root_.Posix.syscall6 (nr a b c d e f : USize) : BaseIO USize
@[extern "mmap"] opaque _root_.Posix.mmap (addr len : USize) (prot flags fd : UInt32) (off : UInt64) : BaseIO USize

def failed (r : USize) : Bool := r.toUInt64 > 0xFFFFFFFFFFFFF000

def errno (r : USize) : Nat := (0 - r).toNat

def sys (nr : USize) (a b c d e : USize := 0) : BaseIO USize := Posix.syscall6 nr a b c d e 0

def plain (r : USize) : Except Nat Unit := if failed r then .error (errno r) else .ok ()

structure Kit where
  page : USize
  sink : USize
  source : USize
  writer : IO.FS.Handle
  reader : IO.FS.Handle
  run : Name
  count : IO.Ref Nat
  last : IO.Ref (String × Home)
  recent : IO.Ref (Home × USize)
  folders : IO.Ref (List (Home × USize))
  watches : IO.Ref (List (Nat × USize))
  hand : IO.Ref (Option USize)
  broken : IO.Ref Bool
  list : IO.Ref (Option USize)
  left : IO.Ref Bool

def room : Nat := 65536

def half : USize := 32768

def stuck : IO.Error := .userError "the pipe to the kernel's memory failed"

def fillPage (k : Kit) (size got : Nat) : Nat → IO Unit
  | 0 => throw stuck
  | fuel + 1 => if got ≥ size then pure () else do
    let n ← sys 0 k.source (k.page + USize.ofNat got) (USize.ofNat (size - got))
    if failed n || n == 0 then throw stuck
    fillPage k size (got + n.toNat) fuel

def put (k : Kit) (text : ByteArray) : IO Unit := do
  k.writer.write text
  k.writer.flush
  fillPage k text.size 0 64

def drain (k : Kit) (size : Nat) (got : ByteArray) : Nat → IO ByteArray
  | 0 => throw stuck
  | fuel + 1 => if got.size ≥ size then pure got else do
    let more ← k.reader.read (USize.ofNat (size - got.size))
    if more.isEmpty then throw stuck
    drain k size (if got.isEmpty then more else got ++ more) fuel

def get (k : Kit) (from_ : USize) (size : Nat) : IO ByteArray := do
  let n ← sys 1 k.sink (k.page + from_) (USize.ofNat size)
  if n.toNat != size then throw stuck
  drain k size .empty 64

def folderOf (k : Kit) (h : Home) : IO USize := do
  let (home, fd) ← k.recent.get
  if home = h then return fd
  match (← k.folders.get).find? (·.1 = h) with
  | some found => k.recent.set found; return found.2
  | none => throw stuck

def number (b : ByteArray) (start : Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => (number b (start + 1) n <<< 8) ||| (b.get! start).toUInt64

def kindOf (mode : UInt64) : Kind :=
  if mode &&& 0o170000 = 0o100000 then .regular else if mode &&& 0o170000 = 0o120000 then .link else .other

def statRights (b : ByteArray) : Rights := ⟨(number b 28 4).toNat, (number b 32 4).toNat, (number b 24 4 &&& 0o7777).toNat⟩

def extrasOf (r : USize) : Except Nat Bool := if failed r then (if errno r = 95 then .ok false else .error (errno r)) else .ok (r != 0)

def nameText (n : Name) : ByteArray := n.1.toUTF8.push 0

def extrasAt (k : Kit) (dir : USize) (n : Name) : IO (Except Nat Bool) := do
  let r ← sys 465 dir k.page 0x100
  if failed r && errno r = 38 then
    put k (s!"/proc/self/fd/{dir}/".toUTF8 ++ nameText n)
    return extrasOf (← sys 195 k.page)
  return extrasOf r

def factsOf (stat : ByteArray) (extras : Bool) : Facts := ⟨kindOf (number stat 24 4), statRights stat, extras, (number stat 16 8).toNat⟩

def peek (k : Kit) (p : Place) : IO (Except Nat Facts) := do
  let dir ← folderOf k p.home
  put k (nameText p.name)
  let r ← sys 262 dir k.page (k.page + half) 0x100
  if failed r then return .error (errno r)
  match ← extrasAt k dir p.name with
  | .error e => return .error e
  | .ok extras => return .ok (factsOf (← get k half 56) extras)

def readRest (k : Kit) (fd : USize) (got : ByteArray) : Nat → IO (Except Nat ByteArray)
  | 0 => return .error 27
  | fuel + 1 => do
    let n ← sys 0 fd k.page (USize.ofNat room)
    if failed n then return .error (errno n)
    if n == 0 then return .ok got
    let more ← get k 0 n.toNat
    readRest k fd (if got.isEmpty then more else got ++ more) fuel

def lookAt (k : Kit) (fd : USize) : IO (Except Nat Seen) := do
  let r ← sys 5 fd k.page
  if failed r then return .error (errno r)
  match extrasOf (← sys 196 fd) with
  | .error e => return .error e
  | .ok extras =>
    let facts := factsOf (← get k 0 56) extras
    if facts.kind ≠ .regular then return .ok ⟨facts, .empty⟩
    return (← readRest k fd .empty 65536).map fun bytes => ⟨facts, bytes⟩

def look (k : Kit) (p : Place) : IO (Except Nat Seen) := do
  put k (nameText p.name)
  let fd ← sys 257 (← folderOf k p.home) k.page 0o2404000
  if failed fd then return .error (errno fd)
  try lookAt k fd finally let _ ← sys 3 fd

def create (k : Kit) (p : Place) (new : Bool) : IO (Except Nat Unit) := do
  if (← k.hand.get).isSome then return .error 24
  put k (nameText p.name)
  let fd ← sys 257 (← folderOf k p.home) k.page (0o2400101 ||| if new then 0o200 else 0o1000) (USize.ofNat privateMode)
  if failed fd then return .error (errno fd)
  k.hand.set (some fd)
  return .ok ()

def writeFrom (k : Kit) (fd : USize) (b : ByteArray) (sent : Nat) : Nat → IO (Except Nat Nat)
  | 0 => return .ok sent
  | fuel + 1 => if sent ≥ b.size then return .ok sent else do
    let part := if b.size ≤ room then b else b.extract sent (sent + room)
    put k part
    let n ← sys 1 fd k.page (USize.ofNat part.size)
    if failed n || n == 0 then return if sent = 0 then .error (if n == 0 then 5 else errno n) else .ok sent
    if n.toNat < part.size then return .ok (sent + n.toNat)
    writeFrom k fd b (sent + n.toNat) fuel

def onHand {α : Type} (k : Kit) (act : USize → IO (Except Nat α)) : IO (Except Nat α) := do
  match ← k.hand.get with
  | none => return .error 9
  | some fd => act fd

def onWatch (k : Kit) (drive : Nat) (act : USize → IO USize) : IO (Except Nat Unit) := do
  match (← k.watches.get).find? (·.1 = drive) with
  | none => return .error 9
  | some (_, fd) => return plain (← act fd)

def perform (k : Kit) : (c : Call) → IO (Answer c)
  | .look p => look k p
  | .peek p => peek k p
  | .create p new => create k p new
  | .write b => onHand k fun fd => writeFrom k fd b 0 (b.size / room + 1)
  | .own o g => onHand k fun fd => return plain (← sys 93 fd (USize.ofNat o) (USize.ofNat g))
  | .mode m => onHand k fun fd => return plain (← sys 91 fd (USize.ofNat m))
  | .fsync => onHand k fun fd => return plain (← sys 74 fd)
  | .close => onHand k fun fd => do
    k.hand.set none
    return plain (← sys 3 fd)
  | .watch h => do
    put k ".\x00".toUTF8
    let fd ← sys 257 (← folderOf k h) k.page 0o2200000
    if failed fd then return .error (errno fd)
    k.watches.modify ((h.drive, fd) :: ·)
    return .ok ()
  | .syncfs v => onWatch k v fun fd => sys 306 fd
  | .unwatch v => onWatch k v fun fd => do
    k.watches.modify (·.filter (·.1 ≠ v))
    sys 3 fd
  | .rename a b => do
    let first := nameText a.name
    put k (first ++ nameText b.name)
    return plain (← sys 264 (← folderOf k a.home) k.page (← folderOf k b.home) (k.page + USize.ofNat first.size))
  | .remove p => do
    put k (nameText p.name)
    return plain (← sys 263 (← folderOf k p.home) k.page)

def openFolder (k : Kit) (folder : String) : IO (Except Nat Home) := do
  let path := folder.toUTF8.push 0
  if path.size > room then return .error 36
  put k path
  let fd ← sys 257 (0 - 100) k.page 0o2200000
  if failed fd then return .error (errno fd)
  let r ← sys 5 fd k.page
  if failed r then
    let _ ← sys 3 fd
    return .error (errno r)
  let stat ← get k 0 56
  let home : Home := ⟨(number stat 0 8).toNat, (number stat 8 8).toNat⟩
  match (← k.folders.get).find? (·.1 = home) with
  | some found =>
    let _ ← sys 3 fd
    k.recent.set found
  | none =>
    k.folders.modify ((home, fd) :: ·)
    k.recent.set (home, fd)
  k.last.set (folder, home)
  return .ok home

def guarded {α : Type} (k : Kit) (act : IO (Except Nat α)) : BaseIO (Except Nat α) := do
  if ← k.broken.get then return .error 5
  match ← act.toBaseIO with
  | .ok r => return r
  | .error _ =>
    k.broken.set true
    return .error 5

def enter (k : Kit) (folder : String) : BaseIO (Except Nat Home) := do
  let (last, home) ← k.last.get
  if last = folder then return .ok home
  guarded k (openFolder k folder)

def closeFolders : List (Home × USize) → BaseIO Unit
  | [] => pure ()
  | (_, fd) :: rest => do
    let _ ← sys 3 fd
    closeFolders rest

def letGo (k : Kit) : BaseIO Unit := do
  closeFolders (← k.folders.get)
  k.folders.set []
  k.recent.set (⟨0, 0⟩, 0)
  k.last.set ("", ⟨0, 0⟩)

def named (run : Name) (n : Nat) : Name := ⟨run.1 ++ ("-" ++ n.repr), by
  have dash : '-' ∈ (run.1 ++ ("-" ++ n.repr)).toList := by simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun c hc => ?_⟩
  · simp [h] at dash
  · simp [h] at dash
  · simp [h] at dash
  · simp only [String.toList_append, List.mem_append, Nat.toList_repr] at hc
    rcases hc with hc | hc | hc
    · exact run.2.2.2.2 c hc
    · have : c = '-' := by simpa using hc
      exact this ▸ by decide
    · have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
      constructor
      · rintro rfl; revert this; decide
      · intro z
        simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le] at this
        have : 48 ≤ c.toNat := this.1
        omega⟩

def hands (k : Kit) : Hands where
  enter := enter k
  fresh := do return named k.run (← k.count.modifyGet fun n => (n, n + 1))
  call := fun c => guarded k (perform k c)
  letGo := letGo k

def bytesAt (page : USize) (size : Nat) : IO ByteArray := do
  let m ← sys 319 (page + half) 1
  let n ← sys 1 m page (USize.ofNat size)
  try
    if failed m || n.toNat != size then throw stuck
    IO.FS.readBinFile s!"/proc/self/fd/{m}"
  finally let _ ← sys 3 m

def nameOf (s : String) : Option Name := if h : s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ ∀ c ∈ s.toList, c ≠ '/' ∧ c.toNat ≠ 0 then some ⟨s, h⟩ else none

def editOf (path : String) (old new : ByteArray) : Option Edit :=
  (nameOf (Policy.baseName path)).map fun name => ⟨Sys.dirName path, name, old, new⟩

def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

def openKit : IO Kit := do
  let page ← Posix.mmap 0 (USize.ofNat room) 3 34 0xFFFFFFFF 0
  if failed page then throw stuck
  if (← sys 318 page 16) != 16 then throw stuck
  let some run := nameOf (".cleanker-" ++ hex (← bytesAt page 16)) | throw stuck
  if failed (← sys 293 page 0o2000000) then throw stuck
  let fds ← bytesAt page 8
  let source := (number fds 0 4).toUSize
  let sink := (number fds 4 4).toUSize
  if (← sys 72 sink 1032).toNat < room then throw stuck
  let writer ← IO.FS.Handle.mk s!"/proc/self/fd/{sink}" .write
  let reader ← IO.FS.Handle.mk s!"/proc/self/fd/{source}" .read
  let nowhere : Home := ⟨0, 0⟩
  return ⟨page, sink, source, writer, reader, run, ← IO.mkRef 0, ← IO.mkRef ("", nowhere), ← IO.mkRef (nowhere, 0), ← IO.mkRef [], ← IO.mkRef [],
    ← IO.mkRef none, ← IO.mkRef false, ← IO.mkRef none, ← IO.mkRef false⟩

structure Desk where
  hands : Hands
  limit : Limit
  kit : Option Kit

def openPath (k : Kit) (path : String) (flags : USize) : IO USize := do
  let text := path.toUTF8.push 0
  if text.size > room then throw stuck
  put k text
  sys 257 (0 - 100) k.page flags 0o600

def listFolder : IO String := do
  let home := Sys.joinPath (← Sys.home) ".local/state"
  let state := (← IO.getEnv "XDG_STATE_HOME").getD ""
  return Sys.joinPath (if state.isEmpty then home else state) "cleanker"

def isRun (s : String) : Bool :=
  let cs := s.toList
  cs.length = 42 && cs.take 10 == ".cleanker-".toList && (cs.drop 10).all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

def madeBy (run s : String) : Bool :=
  let mark := run.toList ++ ['-']
  let count := s.toList.drop mark.length
  s.toList.take mark.length == mark && !count.isEmpty && count.all Char.isDigit

def noteFolders (k : Kit) (edits : List Edit) : IO Unit := do
  let fd ← match ← k.list.get with
    | some fd => pure fd
    | none =>
      let dir ← listFolder
      IO.FS.createDirAll dir
      let fd ← openPath k (Sys.joinPath dir k.run.1) 0o2400302
      if failed fd then throw stuck
      k.list.set (some fd)
      if failed (← sys 73 fd 2) then throw stuck
      pure fd
  let folders := edits.foldl (fun acc e => if acc.head? == some e.folder then acc else e.folder :: acc) []
  let text := folders.foldl (fun b f => b ++ f.toUTF8.push 0) .empty
  if let .ok n ← writeFrom k fd text 0 (text.size / room + 1) then
    if n = text.size then return
  throw stuck

def dropList (k : Kit) : IO Unit := do
  if (← k.list.get).isSome && !(← k.left.get) then let _ ← Sys.removeFile (Sys.joinPath (← listFolder) k.run.1)

def sweepFolder (k : Kit) (run folder : String) : IO (Nat × Bool) := do
  match ← openFolder k folder with
  | .error e => return (0, e = 2)
  | .ok home =>
    let me := (← sys 107).toNat
    let mut gone := 0
    let mut done := true
    for entry in ← (System.FilePath.mk s!"/proc/self/fd/{← folderOf k home}").readDir do
      if !madeBy run entry.fileName then continue
      let some name := nameOf entry.fileName | continue
      let .ok facts ← peek k ⟨home, name⟩ | done := false; continue
      if facts.kind ≠ .regular || facts.rights.owner ≠ me then continue
      match ← perform k (.remove ⟨home, name⟩) with
      | .ok _ => gone := gone + 1
      | .error _ => done := false
    return (gone, done)

def sweepList (k : Kit) (path run : String) (fd : USize) : IO Nat := do
  if failed (← sys 73 fd 6) then return 0
  let .ok text ← readRest k fd .empty 65536 | return 0
  if text.isEmpty then return 0
  let mut gone := 0
  let mut done := true
  for folder in Sys.splitNul (Sys.utf8 text) do
    let (n, ok) ← try sweepFolder k run folder catch _ => pure (0, false)
    letGo k
    gone := gone + n
    done := done && ok
  if done then let _ ← Sys.removeFile path
  return gone

def sweep (k : Kit) : IO Nat := do
  let dir ← listFolder
  let mut gone := 0
  for entry in ← (try (System.FilePath.mk dir).readDir catch _ => pure #[]) do
    if !isRun entry.fileName then continue
    let path := Sys.joinPath dir entry.fileName
    let fd ← openPath k path 0o2400002
    if failed fd then continue
    gone := gone + (← try sweepList k path entry.fileName fd finally let _ ← sys 3 fd)
  return gone

def closed (code : Nat) : Hands where
  enter _ := pure (.error code)
  fresh := pure ⟨".cleanker", by decide⟩
  call _ := pure (.error code)
  letGo := pure ()

def openDesk : BaseIO Desk := do
  let opened ← EIO.toBaseIO do
    let kit ← openKit
    if failed (← sys 302 0 7 0 kit.page) then throw stuck
    return Desk.mk (hands kit) ⟨16384, (number (← get kit 0 8) 0 8).toNat / 4, 134217728⟩ (some kit)
  match opened with
  | .ok desk => return desk
  | .error _ => return ⟨closed 5, ⟨16384, 1, 134217728⟩, none⟩

end Cleanker.Kernel
