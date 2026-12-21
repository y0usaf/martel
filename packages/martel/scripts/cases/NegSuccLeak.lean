def run (z : Nat) : IO String := do
  let mut r := ""
  for i in [0:20] do r := r ++ toString (Int.negSucc (oq (2 ^ 64 + z + i)))
  return r
