import Cleanker.Policy

namespace Cleanker.Sys

open Cleanker.Policy

def readChunks (rd : IO ByteArray) : IO ByteArray := do
  let mut parts : Array ByteArray := #[]
  repeat
    let chunk ← rd
    if chunk.isEmpty then break
    parts := parts.push chunk
  let total := parts.foldl (fun n p => n + p.size) 0
  return parts.foldl (fun acc p => p.copySlice 0 acc acc.size p.size false) (ByteArray.emptyWithCapacity total)

def readAll (h : IO.FS.Handle) : IO ByteArray := readChunks (h.read 65536)

def utf8 (b : ByteArray) : String := (String.fromUTF8? b).getD (String.ofList (b.toList.map (fun c => Char.ofNat c.toNat)))

def readStdin : IO ByteArray := do readChunks ((← IO.getStdin).read 65536)

def runB (cmd : String) (args : Array String) (cwd : Option String := none) (input : Option ByteArray := none) :
    IO (UInt32 × ByteArray) := do
  try
    let wd := cwd.map System.FilePath.mk
    match input with
    | some inp =>
      let child ← IO.Process.spawn { cmd := cmd, args := args, cwd := wd, stdin := .piped, stdout := .piped, stderr := .null }
      let (stdin, child) ← child.takeStdin
      stdin.write inp
      stdin.flush
      let out ← readAll child.stdout
      return (← child.wait, out)
    | none =>
      let child ← IO.Process.spawn { cmd := cmd, args := args, cwd := wd, stdin := .null, stdout := .piped, stderr := .null }
      let out ← readAll child.stdout
      return (← child.wait, out)
  catch _ => return (127, ByteArray.empty)

def run (cmd : String) (args : Array String) (cwd : Option String := none) : IO (UInt32 × String) := do
  let (rc, out) ← runB cmd args cwd
  return (rc, utf8 out)

def git (repo : String) (args : Array String) : IO (UInt32 × String) := do
  let (rc, out) ← run "git" (#["-C", repo] ++ args)
  if rc == 127 || rc == 255 then throw (.userError "git could not be started")
  return (rc, out)

def gitOut (repo : String) (args : Array String) : IO String := return (← git repo args).2

def isWsC (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c.toNat == 11 || c.toNat == 12

def strip (s : String) : String := String.ofList ((s.toList.dropWhile isWsC).reverse.dropWhile isWsC).reverse

def splitNul (s : String) : List String := (splitOn (Char.ofNat 0) s).filter (!·.isEmpty)

def lines (s : String) : List String :=
  let ls := (splitOn '\n' s).map (fun l => if l.toList.getLast? == some '\r' then String.ofList l.toList.dropLast else l)
  match ls.reverse with
  | "" :: rest => rest.reverse
  | _ => ls

def home : IO String := return (← IO.getEnv "HOME").getD "/"

def normPath (p : String) : String :=
  let abs := p.toList.head? == some '/'
  let parts := (splitOn '/' p).filter (fun x => !x.isEmpty && x != ".")
  let st := parts.foldl (fun (acc : List String) x =>
    if x == ".." then (match acc with
      | a :: r => if a == ".." then x :: acc else r
      | [] => if abs then [] else [x])
    else x :: acc) []
  let body := String.intercalate "/" st.reverse
  if abs then "/" ++ body else (if body.isEmpty then "." else body)

def joinPath (a b : String) : String :=
  if b.toList.head? == some '/' then b
  else if a.isEmpty then b
  else if a.toList.getLast? == some '/' then a ++ b else a ++ "/" ++ b

def cwd : IO String := return (← IO.currentDir).toString

def absPath (p : String) : IO String := do
  if p.toList.head? == some '/' then return normPath p
  return normPath (joinPath (← cwd) p)

def expandUser (p : String) : IO String := do
  let cs := p.toList
  if cs == ['~'] then return (← home)
  if startsWithL ['~', '/'] cs then
    let h ← home
    let h := if h.toList.getLast? == some '/' then String.ofList h.toList.dropLast else h
    return h ++ String.ofList (cs.drop 1)
  return p

def relPath (p start : String) : String :=
  let a := (splitOn '/' (normPath p)).filter (!·.isEmpty)
  let s := (splitOn '/' (normPath start)).filter (!·.isEmpty)
  let rec common : List String → List String → Nat
    | x :: xs, y :: ys => if x == y then common xs ys + 1 else 0
    | _, _ => 0
  let k := common a s
  let rest := List.replicate (s.length - k) ".." ++ a.drop k
  if rest.isEmpty then "." else String.intercalate "/" rest

def dirName (p : String) : String :=
  let cs := p.toList
  let i := cs.length - (cs.reverse.takeWhile (· != '/')).length
  if i == 0 then "" else
    let d := cs.take (i - 1)
    if d.isEmpty then "/" else String.ofList d

def realPath (p : String) : IO String := do
  try return (← IO.FS.realPath p).toString catch _ => return normPath p

def isDir (p : String) : IO Bool := do
  try return (← System.FilePath.metadata p).type == .dir catch _ => return false

def isFile (p : String) : IO Bool := do
  try return (← System.FilePath.metadata p).type == .file catch _ => return false

def exists' (p : String) : IO Bool := do
  try let _ ← System.FilePath.metadata p; return true catch _ => return false

def isLink (p : String) : IO Bool := do
  try return (← System.FilePath.symlinkMetadata p).type == .symlink catch _ => return false

def fileSize (p : String) : IO (Option Nat) := do
  try return some (← System.FilePath.metadata p).byteSize.toNat catch _ => return none

def isExec (p : String) : IO Bool := do
  if !(← isFile p) then return false
  return (← runB "test" #["-x", p]).1 == 0

def readBytes (p : String) : IO (Option ByteArray) := do
  try return some (← IO.FS.readBinFile p) catch _ => return none

def writeBytes (p : String) (d : ByteArray) : IO Bool := do
  try
    let h ← IO.FS.Handle.mk p .write
    h.write d
    h.flush
    return true
  catch _ => return false

def removeFile (p : String) : IO Bool := do
  try IO.FS.removeFile p; return true catch _ => return false

def eprint (s : String) : IO Unit := do
  let e ← IO.getStderr
  e.putStr (s ++ "\n")
  e.flush

def say (s : String) : IO Unit := do
  (← IO.getStdout).putStr (s ++ "\n")

def padR (s : String) (w : Nat) : String :=
  let n := s.length
  if n ≥ w then s else s ++ String.ofList (List.replicate (w - n) ' ')

def truthy (v : String) : Bool := Arr.inWords " true 1 yes on " (lowerStr (strip v))

end Cleanker.Sys
