def run (z : Nat) : IO String := do
  let a := Array.replicate (oq 3 + z) (oq (2 ^ 70))
  return s!"{a[oq 5]!} {a[oq (2 ^ 65)]!} {a[oq 1]!} {a.set! (oq 9) 5}"
