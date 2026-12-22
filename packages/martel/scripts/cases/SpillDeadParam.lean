abbrev F := UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
@[noinline] def next (x y : UInt64) : UInt64 := x * 3 + y
@[noinline] def apply (f : F) (n : UInt64) : UInt64 :=
  f (n + 1) (n + 2) (n + 3) (n + 4) (n + 5) (n + 6) (n + 7) (n + 8) (n + 9) (n + 10) (n + 11)
def run (z : Nat) : IO String := do
  return toString (apply (fun a b c d _ _ _ _ _ _ _ =>
    let p := b * 5
    let q := next p c
    let r := q * 7
    let s := next r d
    next (next (next (next (next (next s q) r) p) b) c) d + a) z.toUInt64)
