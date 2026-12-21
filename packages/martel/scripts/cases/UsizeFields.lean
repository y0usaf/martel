inductive U where
  | a (s : String) (n : Nat) (u : USize) (c : UInt8) (v : USize) (w : UInt64)
  | b
@[noinline] def mk (n : Nat) : U := .a (toString n) n (USize.ofNat (n + 11)) 7 (USize.ofNat (n + 22)) 99
@[noinline] def sh : U → String
  | .a s n u c v w => s!"{s} {n} {u} {c} {v} {w}"
  | .b => "b"
def run (z : Nat) : IO String := return sh (mk z)
