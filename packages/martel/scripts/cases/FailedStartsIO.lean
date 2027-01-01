def run (_ : Nat) : IO String := do
  if (← IO.getEnv "INNER").isSome then return (← IO.Process.output { cmd := "nosuch" }).stderr
  let cmd := String.ofList (List.replicate 200000 'n')
  let one : IO String := do let o ← IO.Process.output { cmd }; return s!"{o.exitCode} {o.stderr.length}\n"
  let other ← IO.asTask one .dedicated
  let both := (← one) ++ (← IO.ofExcept other.get)
  let arg := ((← IO.FS.readFile "/proc/self/cmdline").splitOn "\x00").getD 1 ""
  let args := #["-c", "exec \"$0\" \"$1\" <&- 2>&-", (← IO.appPath).toString, arg]
  return both ++ (← IO.Process.output { cmd := "sh", args, env := #[("INNER", some "1")] }).stdout
