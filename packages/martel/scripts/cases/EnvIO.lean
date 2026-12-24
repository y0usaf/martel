def out (env : Array (String × Option String)) (inheritEnv : Bool := true) : IO String := do
  let o ← IO.Process.output { cmd := "cat", args := #["/proc/self/environ"], env, inheritEnv }
  return s!"{o.exitCode} [{o.stdout.replace "\x00" "|"}] [{o.stderr}]\n"
def run (_ : Nat) : IO String := do
  let path := ("PATH", ← IO.getEnv "PATH")
  let mut r := ← out #[("Y", some "1"), ("Y", none), ("LC_ALL", some "C"), ("B", some "b")]
  r := r ++ (← out #[("DT_KEEP", none), ("DT_KEEP", some "last"), ("DT_EMPTY", some "x"), ("DT_EMPTY", some "y")])
  r := r ++ (← out #[("", some "x"), ("", none), ("DT_KEEP=", some "x"), ("A=1", some "x"), ("A=1", none)])
  r := r ++ (← out #[("DT_KEEP", some ""), ("NEW", some ""), ("NONE", none), ("DT", some "a=b"), ("DT_KEEPS", none)])
  r := r ++ (← out #[("A", some "1"), path, ("B", some "2"), ("A", some "3"), ("B", none)] false)
  r := r ++ (← out #[("PATH", some "/none"), path])
  return r
