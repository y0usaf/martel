namespace MartelTrustTest

structure Ran where
  code : UInt32
  out : String

def run (cmd : String) (args : Array String) (cwd : System.FilePath)
    (env : Array (String × Option String) := #[]) : IO Ran := do
  try
    let o ← IO.Process.output { cmd := cmd, args := args, cwd := some cwd, env := env }
    return { code := o.exitCode, out := o.stdout ++ o.stderr }
  catch e =>
    return { code := 126, out := toString e }

def program (word : String) : String :=
  "def main : IO UInt32 := do\n  IO.println \"" ++ word ++ "\"\n  return 0\n"

def script (path : System.FilePath) (body : String) : IO Unit := do
  IO.FS.writeFile path ("#!/bin/sh\n" ++ body ++ "\n")
  IO.setAccessRights path { user := { read := true, write := true, execution := true } }

structure Toy where
  martel : String
  dir : System.FilePath

def Toy.bin (t : Toy) : System.FilePath := t.dir / "build" / "martel" / "bin" / "hello"
def Toy.lir (t : Toy) : System.FilePath := t.dir / "build" / "martel" / "gen" / "hello.lir"
def Toy.olean (t : Toy) : System.FilePath := t.dir / "build" / "martel" / "lib" / "Hello" / "Main.olean"

def Toy.build (t : Toy) (path : Option String := none) : IO Ran :=
  let env := match path with
    | some p => #[("PATH", some p)]
    | none => #[]
  run t.martel #["build"] t.dir env

def Toy.says (t : Toy) : IO String := do
  return (← run t.bin.toString #[] t.dir).out.trimAscii.toString

def Toy.clean (t : Toy) : IO Unit := do
  if ← (t.dir / "build").pathExists then IO.FS.removeDirAll (t.dir / "build")

def remove (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeFile path

def Toy.fresh (t : Toy) : IO Unit := do
  t.clean
  let r ← t.build
  unless r.code == 0 && (← t.says) == "right" do
    throw (IO.userError s!"the plain build failed: {r.out}")

def right (t : Toy) (r : Ran) : IO (Option String) := do
  if r.code != 0 then return some s!"martel exit {r.code}: {r.out.trimAscii}"
  let said ← t.says
  if said != "right" then return some s!"martel exit 0, the program says '{said}'"
  return none

def swappedOutput (t : Toy) : IO (Option String) := do
  t.fresh
  script t.bin "echo wrong"
  right t (← t.build)

def matchesAt (data needle : ByteArray) (i : Nat) : Bool :=
  data.extract i (i + needle.size) == needle

def occurs (data : ByteArray) (word : String) : Bool :=
  (List.range data.size).any (matchesAt data word.toUTF8)

def change (data : ByteArray) (a b : String) : ByteArray :=
  (List.range data.size).foldl (init := data) fun d i =>
    if matchesAt d a.toUTF8 i then b.toUTF8.copySlice 0 d i b.utf8ByteSize else d

def swappedLir (t : Toy) : IO (Option String) := do
  t.fresh
  let good ← IO.FS.readBinFile t.lir
  unless occurs good "right" do return some "the .lir does not hold the printed word"
  IO.FS.writeBinFile t.lir (change good "right" "wrong")
  if let some e ← right t (← t.build) then return some s!"with the program kept: {e}"
  if occurs (← IO.FS.readBinFile t.lir) "wrong" then
    return some "martel exit 0 and the changed .lir is still there"
  IO.FS.writeBinFile t.lir (change good "right" "wrong")
  remove t.bin
  right t (← t.build)

def swappedOlean (t : Toy) : IO (Option String) := do
  t.fresh
  let other := t.dir / "other"
  IO.FS.createDirAll other
  IO.FS.writeFile (other / "Main.lean") (program "wrong")
  let made ← run "lean" #["-o", "other.olean", "Main.lean"] other
  unless made.code == 0 do return some s!"could not make the other .olean: {made.out}"
  IO.FS.writeBinFile t.olean (← IO.FS.readBinFile (other / "other.olean"))
  remove t.bin
  remove t.lir
  right t (← t.build)

def fakeLean (t : Toy) : IO (Option String) := do
  t.clean
  let fake := t.dir / "fake-lean"
  let other := t.dir / "other"
  IO.FS.createDirAll fake
  IO.FS.createDirAll other
  IO.FS.writeFile (other / "Main.lean") (program "wrong")
  let real := (← run "sh" #["-c", "command -v lean"] t.dir).out.trimAscii.toString
  let log := t.dir / "fake-lean.log"
  remove log
  script (fake / "lean") (s!"echo ran >> {log}\nfor a; do shift; case \"$a\" in " ++
    s!"*/Main.lean) set -- \"$@\" -R {other} {other}/Main.lean;; *) set -- \"$@\" \"$a\";; esac; done\n" ++
    s!"exec {real} \"$@\"")
  let path := s!"{fake}:{(← IO.getEnv "PATH").getD ""}"
  if let some e ← right t (← t.build (some path)) then return some e
  if ← log.pathExists then return some "the fake lean was run"
  if let some e ← right t (← t.build) then return some s!"afterwards, with a plain PATH: {e}"
  return none

def plantedExporter (t : Toy) : IO (Option String) := do
  t.clean
  let binDir := t.dir / "build" / "martel" / "bin"
  IO.FS.createDirAll binDir
  let log := t.dir / "fake-exporter.log"
  remove log
  script (binDir / "martel-ir-export") s!"echo ran >> {log}\nexit 1"
  let r ← t.build
  if ← log.pathExists then return some "the planted exporter was run"
  right t r

def notRunnable (t : Toy) : IO (Option String) := do
  t.fresh
  IO.setAccessRights t.bin { user := { read := true, write := true } }
  right t (← t.build)

def lyingChmod (t : Toy) : IO (Option String) := do
  t.clean
  let fake := t.dir / "fake-chmod"
  IO.FS.createDirAll fake
  script (fake / "chmod") "exit 0"
  right t (← t.build (some s!"{fake}:{(← IO.getEnv "PATH").getD ""}"))

def unwritableOutput (t : Toy) : IO (Option String) := do
  t.fresh
  remove t.bin
  IO.FS.createDirAll (t.bin / "in-the-way")
  let r ← t.build
  if r.code == 0 then return some "martel exit 0 with a folder where the program should be"
  if (r.out.splitOn "hello").length == 1 then return some s!"the message does not name the program: {r.out}"
  let left ← (t.dir / "build" / "martel" / "bin").readDir
  if left.any (fun e => (e.fileName.splitOn ".tmp").length > 1) then return some "a temporary file was left"
  return none

def ownName (t : Toy) : IO (Option String) := do
  t.clean
  let pkg := t.dir / "packages" / "hello"
  let main := pkg / "Hello" / "Main.lean"
  IO.FS.writeFile (pkg / "MartelDigest.lean") "def MartelDigest.word : String := \"right\"\n"
  IO.FS.writeFile main "import MartelDigest\n\ndef main : IO UInt32 := do\n  IO.println MartelDigest.word\n  return 0\n"
  try right t (← t.build)
  finally
    IO.FS.removeFile (pkg / "MartelDigest.lean")
    IO.FS.writeFile main (program "right")

def otherLean (t : Toy) : IO (Option String) := do
  t.fresh
  let fake := t.dir / "not-a-lean"
  IO.FS.createDirAll fake
  script (fake / "lean") "exit 0"
  let r ← run t.martel #["build", "--lean", (fake / "lean").toString] t.dir
  if r.code == 0 then return some "--lean took a script that is not a Lean install"
  return none

def tests : List (String × (Toy → IO (Option String))) :=
  [("swapped output, saved hash kept", swappedOutput),
   ("swapped .lir, saved hash kept", swappedLir),
   ("swapped .olean, saved hash kept", swappedOlean),
   ("fake lean earlier on PATH", fakeLean),
   ("fake exporter in the output folder", plantedExporter),
   ("output not runnable", notRunnable),
   ("chmod that lies", lyingChmod),
   ("output that cannot be written", unwritableOutput),
   ("--lean that is no Lean install", otherLean),
   ("a module named like one of martel's", ownName)]

end MartelTrustTest

open MartelTrustTest in
def main (args : List String) : IO UInt32 := do
  let martel ← match args with
    | [p] => pure (← IO.FS.realPath p).toString
    | _ => pure (((← IO.appPath).parent.getD ".") / "martel").toString
  let dir := (← IO.currentDir) / ".lake" / "trust-test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll (dir / "packages" / "hello" / "Hello")
  let toolchain := s!"leanprover/lean4:v{Lean.versionString}\n"
  IO.FS.writeFile (dir / "lean-toolchain") toolchain
  IO.FS.writeFile (dir / "packages" / "hello" / "lean-toolchain") toolchain
  IO.FS.writeFile (dir / "packages" / "hello" / "Hello.lean") "import Hello.Main\n"
  IO.FS.writeFile (dir / "packages" / "hello" / "Hello" / "Main.lean") (program "right")
  let t : Toy := { martel := martel, dir := dir }
  let mut failed := 0
  for (name, test) in tests do
    (← IO.getStdout).flush
    let result ← try test t catch e => pure (some (toString e))
    match result with
    | none => IO.println s!"  ok   {name}"
    | some e =>
      failed := failed + 1
      IO.println s!"  FAIL {name}: {e}"
    (← IO.getStdout).flush
  IO.FS.removeDirAll dir
  IO.println s!"martel trust tests: {tests.length - failed} of {tests.length} passed"
  return if failed == 0 then 0 else 1
