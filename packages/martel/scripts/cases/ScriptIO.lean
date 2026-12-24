def out (cmd : String) (args : Array String := #[]) (env : Array (String × Option String) := #[]) : IO String := do
  let o ← IO.Process.output { cmd, args, env }
  return s!"{o.exitCode} [{o.stdout}] [{o.stderr}]\n"
def script (name : String) (body : ByteArray) : IO Unit := do
  IO.FS.writeBinFile name body
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights name { user := rwx }
def run (_ : Nat) : IO String := do
  let some path ← IO.getEnv "PATH" | return "no PATH"
  let env := #[("PATH", some s!"none:d:{path}"), ("GIVEN", some "g")]
  for d in ["d", "folder", "d/sub"] do
    IO.FS.createDirAll d
  script "d/plain" "echo ran $0 $# \"$@\" $GIVEN; exit 3\n".toUTF8
  script "d/empty" .empty
  script "d/bytes" ⟨#[0, 1, 2, 255, 10, 7, 0, 200]⟩
  script "d/elf" ⟨#[127, 69, 76, 70, 1, 2, 3]⟩
  script "d/lost" "#!/no/such/shell\n".toUTF8
  IO.FS.writeFile "d/closed" "echo closed\n"
  let mut r := ""
  for c in ["plain", "empty", "bytes", "elf", "lost", "closed", "sub", "none"] do
    for args in [#[], #["a b", "", "-c"]] do
      r := r ++ (← out s!"d/{c}" args env) ++ (← out c args env)
  return r ++ (← out "./folder") ++ (← out "folder")
