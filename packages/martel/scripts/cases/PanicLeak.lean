def run (z : Nat) : IO String := do
  let b := ByteArray.mk #[1, 2]
  return s!"{b[oq (5 + z)]!} {b[oq (1 + z)]!}"
