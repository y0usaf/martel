structure S where
  a : String
  b : String
  u : USize
  c : UInt8
@[noinline] def mk (n : Nat) : S := ⟨toString n, "b", n.toUSize, 7⟩
@[noinline] def sh (s : S) : String := s!"{s.a} {s.b} {s.u} {s.c}"
def run (z : Nat) : IO String := return sh (mk z)
