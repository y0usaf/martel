def run (z : Nat) : IO String := do
  let b := ByteArray.mk #[1, 2, 3, 4, 5]
  let mut r := ""
  for p in [0, 1, 4, 5, 6, 2 ^ 62] do
    for q in [0, 2, 3, 4] do
      for l in [0, 1, 5, 9] do
        r := r ++ toString (b.copySlice (oq (p + z)) (ByteArray.mk #[9, 8, 7]) (oq q) (oq l)).toList
  return r
