def run (_ : Nat) : IO String := do
  IO.FS.removeFile "missing"
  return "unreachable"
