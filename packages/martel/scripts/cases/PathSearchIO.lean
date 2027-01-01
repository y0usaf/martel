def long (n : Nat) : String := String.ofList (List.replicate n 'a')
def out (cmd : String) (paths : List String) (args : Array String := #[]) : IO String := do
  let o ← IO.Process.output { cmd, args, env := (paths.map (("PATH", some ·))).toArray }
  return s!"{o.exitCode} [{o.stdout}] {o.stderr.length}\n"
def run (_ : Nat) : IO String := do
  IO.FS.writeFile "tool" "echo here\n"
  IO.setAccessRights "tool" { user := { read := true, execution := true } }
  let path := (← IO.getEnv "PATH").getD ""
  let mut r := ← out "tool" ["/none", "/none:"]
  r := r ++ (← out "tool" ["/none", ""])
  r := r ++ (← out "tool" ["/none", s!"/{long 5000}:"])
  for n in [4000, 4100, 4200, 8000] do
    r := r ++ (← out "echo" [s!"/{long n}:{path}"] #["hi"])
  let here := (← IO.currentDir).toString
  for n in [4095, 4096] do
    r := r ++ (← out "tool" ["".pushn '/' (n - here.length - 5) ++ here])
  r := r ++ (← out (long 5000) [path])
  r := r ++ (← out s!"./{long 100000}" [path])
  return r
