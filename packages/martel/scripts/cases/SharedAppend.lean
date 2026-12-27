def keepAll (steps : Nat) (piece : ByteArray) : Array ByteArray := Id.run do
  let mut kept := #[ByteArray.empty]
  for _ in [0:steps] do kept := kept.push (kept.back! ++ piece)
  return kept
def run (_ : Nat) : IO String := do
  let piece := "0123456789".toUTF8
  let kept := keepAll 200 piece
  let mut own := ByteArray.empty
  for _ in [0:100000] do own := own ++ piece
  return s!"{kept.size} {kept.foldl (fun n b => n + b.size) 0} {kept.back!.size} {own.size}\n"
