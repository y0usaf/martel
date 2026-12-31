namespace LoadStoreTest

def peakLimitKiB : Nat := 32768

def timeLimitSeconds : Nat := 60

def expectedBytes : String := ".01234567..abcd..EF..Z.."

structure Tools where
  martel : String
  exporter : String
  dir : System.FilePath

def run (t : Tools) (cmd : String) (args : Array String) (stdin : ByteArray := ByteArray.empty) :
    IO IO.Process.Output := do
  let child ← IO.Process.spawn
    { cmd := cmd, args := args, cwd := some t.dir, env := #[("LEAN_PATH", some t.dir.toString)],
      stdin := .piped, stdout := .piped, stderr := .piped }
  let (input, child) ← child.takeStdin
  input.write stdin
  input.flush
  let errors ← IO.asTask child.stderr.readToEnd .dedicated
  let stdout ← child.stdout.readToEnd
  let stderr ← IO.ofExcept errors.get
  return { exitCode := ← child.wait, stdout, stderr }

def build (t : Tools) (name source : String) : IO (Except String Unit) := do
  IO.FS.writeFile (t.dir / s!"{name}.lean") source
  let lean ← run t "lean" #[s!"{name}.lean", "-o", s!"{name}.olean"]
  if lean.exitCode != 0 then return .error s!"lean: {lean.stdout}{lean.stderr}"
  let export_ ← run t t.exporter #["--module", name, "--entry", "main", "-o", s!"{name}.lir"]
  if export_.exitCode != 0 then return .error s!"export: {export_.stdout}{export_.stderr}"
  let martel ← run t t.martel #["lean-build", s!"{name}.lir", "-o", name]
  if martel.exitCode != 0 then return .error s!"martel: {martel.stdout}{martel.stderr}"
  return .ok ()

def refused (t : Tools) (name extern_ : String) : IO (Option String) := do
  let source := s!"@[extern \"w\"] opaque {extern_} (addr : USize) : BaseIO UInt64\n\
    def main : IO Unit := do IO.println s!\"\{← {extern_} 0}\"\n"
  match ← build t name source with
  | .ok () => return some s!"{extern_} compiled"
  | .error e =>
    return if e.startsWith "martel:" && e.contains s!"unsupported Lean extern: {extern_}" then none else some e

def unusedLoad (t : Tools) : IO (Option String) := do
  let source := "@[extern \"w\"] opaque Posix.load8 (addr : USize) : BaseIO UInt64\n\
    def main : IO Unit := do\n  let _ ← Posix.load8 0\n  IO.println \"skipped\"\n"
  if let .error e ← build t "Unused" source then return some e
  let out ← run t (t.dir / "Unused").toString #[]
  return if out.exitCode != 0 && !out.stdout.contains "skipped" then none
    else some s!"a load of address 0 did not happen: exit {out.exitCode} {out.stdout}"

def program (t : Tools) (source : String) : IO (Option String) := do
  if let .error e ← build t "LoadStore" source then return some e
  let input := ByteArray.mk ((Array.range 48).map fun i => UInt8.ofNat (0x81 + 5 * i))
  let out ← run t "timeout" #["-k", "1", toString timeLimitSeconds, (t.dir / "LoadStore").toString] input
  IO.print out.stdout
  if out.exitCode != 0 then return some s!"exit {out.exitCode} {out.stderr}"
  let lines := out.stdout.splitOn "\n"
  unless lines.contains expectedBytes do return some s!"the bytes written are not {expectedBytes}"
  let some peak := lines.findSome? fun l => match l.splitOn " " with
      | ["peak", n, "KiB"] => n.toNat?
      | _ => none
    | return some "no peak memory reported"
  if peak == 0 || peak > peakLimitKiB then return some s!"peak memory {peak} KiB, limit {peakLimitKiB} KiB"
  return none

end LoadStoreTest

open LoadStoreTest in
def main (args : List String) : IO UInt32 := do
  let [given] := args
    | IO.eprintln "usage: lean --run LoadStoreTest.lean <martel bin directory>"
      return 2
  let bin ← IO.FS.realPath given
  let here ← IO.currentDir
  let dir := here / ".lake" / "load-store-test"
  if ← dir.pathExists then IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let source ← IO.FS.readFile (here / "packages" / "martel" / "scripts" / "loadstore" / "LoadStore.lean")
  let t : Tools := { martel := (bin / "martel").toString, exporter := (bin / "martel-ir-export").toString, dir }
  let tests : List (String × IO (Option String)) :=
    [("program", program t source), ("a load whose value is unused still reads", unusedLoad t),
      ("width 3 does not compile", refused t "Three" "Posix.load3"),
      ("a width chosen at run time does not compile", refused t "Dynamic" "Posix.load")]
  let mut failed := 0
  for (name, test) in tests do
    match ← test with
    | none => IO.println s!"  ok   {name}"
    | some e =>
      failed := failed + 1
      IO.println s!"  FAIL {name}: {e}"
  IO.FS.removeDirAll dir
  IO.println s!"martel load/store tests: {tests.length - failed} of {tests.length} passed"
  return if failed == 0 then 0 else 1
