def run (z : Nat) : IO String := do
  let mut r := ""
  for s in ["", "abc", "aé日z", "日本"] do
    for p in [0, 1, 2, 3, 4, 5, 6, 7, 9, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, 2 ^ 64, 2 ^ 66] do
      let q : String.Pos.Raw := ⟨oq (p + z)⟩
      r := r ++ s!"{(q.get s).toNat} {(q.next s).byteIdx} {q.atEnd s} {q.set s 'x'}|"
      for e in [0, 1, 2, 3, 4, 5, 6, 9, 2 ^ 63, 2 ^ 65] do
        r := r ++ String.Pos.Raw.extract s q ⟨oq e⟩ ++ "|"
    r := r ++ "\n"
  return r
