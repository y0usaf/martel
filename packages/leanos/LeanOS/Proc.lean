namespace LeanOS.Proc

structure Result where
  code : UInt32
  out : String
  err : String
  wallMs : Nat := 0
  timedOut : Bool := false

def render (cmd : String) (args : Array String) : String :=
  String.intercalate " " (cmd :: args.toList)

def run (cmd : String) (args : Array String) (cwd : Option System.FilePath := none)
    (input : Option String := none) (env : Array (String × Option String) := #[]) : IO Result := do
  let o ← IO.Process.output { cmd := cmd, args := args, cwd := cwd, env := env } input
  return { code := o.exitCode, out := o.stdout, err := o.stderr }

def runChecked (cmd : String) (args : Array String) (cwd : Option System.FilePath := none) : IO Result := do
  IO.println s!"+ {render cmd args}"
  let r ← run cmd args cwd
  unless r.out.isEmpty do IO.print r.out
  unless r.err.isEmpty do IO.eprint r.err
  if r.code != 0 then
    throw <| IO.userError s!"command failed (rc={r.code}): {render cmd args}"
  return r

partial def waitUntil {cfg : IO.Process.StdioConfig} (child : IO.Process.Child cfg) (deadline : Nat) :
    IO (Option UInt32) := do
  match ← child.tryWait with
  | some rc => return some rc
  | none =>
    if (← IO.monoMsNow) ≥ deadline then
      return none
    IO.sleep 5
    waitUntil child deadline

def runTimed (cmd : String) (args : Array String) (timeoutMs : Nat) : IO Result := do
  let t0 ← IO.monoMsNow
  let child ← IO.Process.spawn
    { cmd := cmd, args := args, stdin := .null, stdout := .piped, stderr := .piped }
  let outTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let errTask ← IO.asTask child.stderr.readToEnd Task.Priority.dedicated
  let rc? ← waitUntil child (t0 + timeoutMs)
  let (rc, timedOut) ← match rc? with
    | some rc => pure (rc, false)
    | none => do
      child.kill
      let rc ← child.wait
      pure (rc, true)
  let t1 ← IO.monoMsNow
  let out ← IO.ofExcept (← IO.wait outTask)
  let err ← IO.ofExcept (← IO.wait errTask)
  return { code := rc, out := out, err := err, wallMs := t1 - t0, timedOut := timedOut }

def contains (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

def lines (s : String) : List String :=
  let parts := s.splitOn "\n"
  match parts.reverse with
  | "" :: rest => rest.reverse
  | _ => parts

def execRights : IO.FileRight :=
  { user := { read := true, write := true, execution := true },
    group := { read := true, execution := true },
    other := { read := true, execution := true } }

def chmodExec (p : System.FilePath) : IO Unit :=
  IO.setAccessRights p execRights

def removeIfExists (p : System.FilePath) : IO Unit := do
  if ← p.isDir then
    IO.FS.removeDirAll p
  else if ← p.pathExists then
    IO.FS.removeFile p

def fmtMs (ms : Nat) : String :=
  let frac := ms % 1000
  let fracStr := if frac < 10 then s!"00{frac}" else if frac < 100 then s!"0{frac}" else s!"{frac}"
  s!"{ms / 1000}.{fracStr}s"

end LeanOS.Proc
