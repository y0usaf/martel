def run (z : Nat) : IO String :=
  return toString (Int.negSucc (oq (2 ^ 64 + z)))
