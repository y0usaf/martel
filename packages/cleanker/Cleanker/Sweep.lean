import Cleanker.Kernel

namespace Cleanker.Sweep

open Cleanker.Save
open Cleanker.Kernel

def sweepFolder (k : Kit) (run folder : String) : IO (Nat × Bool) := do
  match ← openFolder k folder with
  | .error e => return (0, e = 2)
  | .ok home => do
    let me := (← Posix.syscall6 107 0 0 0 0 0 0).toNat
    let mut gone := 0
    let mut done := true
    for entry in ← (System.FilePath.mk s!"/proc/self/fd/{← folderOf k home}").readDir do
      if !madeBy run entry.fileName then continue
      let some name := (nameOf entry.fileName).1 | continue
      let .ok facts ← peek k ⟨home, name⟩ | done := false; continue
      if facts.kind ≠ .regular || facts.rights.owner ≠ me then continue
      match ← perform k (.remove ⟨home, name⟩) with
      | .ok _ => gone := gone + 1
      | .error _ => done := false
    return (gone, done)

def sweepList (k : Kit) (path run : String) (fd : USize) : IO Nat := do
  if !(← lockRun fd) then return 0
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
    let fd ← openPath k (0 - 100) path 0o2400002
    if failed fd then continue
    gone := gone + (← try sweepList k path entry.fileName fd finally let _ ← Posix.syscall6 3 fd 0 0 0 0 0)
  return gone

end Cleanker.Sweep
