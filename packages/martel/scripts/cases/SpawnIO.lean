def out (a : IO.Process.SpawnArgs) : IO String := do
  let o ← IO.Process.output a
  return s!"{o.exitCode} [{o.stdout}] [{o.stderr}]\n"
def run (_ : Nat) : IO String := do
  let mut r := ← out { cmd := "no-such-command" }
  r := r ++ (← out { cmd := "./no-such-command", args := #["x"] })
  r := r ++ (← out { cmd := "ls", cwd := some "no-such-directory" })
  IO.FS.writeFile "f" "x"
  let h ← IO.FS.Handle.mk "f" .read
  r := r ++ (← out { cmd := "bash", args := #["-c", "for i in 3 4 5 6 7 8 9; do [ -f /proc/$$/fd/$i ] && echo leaked; done; true"] })
  r := r ++ toString (← h.read 10).size
  let c ← IO.Process.spawn { cmd := "bash", args := #["-c", "sleep 7 & echo $! >pid; wait"], setsid := true }
  IO.sleep 300
  let pid ← IO.FS.readFile "pid"
  c.kill
  r := r ++ s!" {← c.wait}"
  IO.sleep 50
  r := r ++ s!" {← System.FilePath.pathExists s!"/proc/{pid.trimAscii}/exe"}\n"
  return r
