def t (s : String) (a : IO String) : IO String := do
  try return s!"{s}: {← a}\n" catch e => return s!"{s}: {e}\n"
def run (_ : Nat) : IO String := do
  let mut r := ""
  IO.FS.writeFile "f" "0123456789"
  r := r ++ (← t "not a directory" do IO.FS.createDir "f/x"; return "")
  r := r ++ (← t "is a directory" do IO.FS.writeFile "." "x"; return "")
  r := r ++ (← t "read directory" do IO.FS.readFile ".")
  r := r ++ (← t "name too long" do IO.FS.writeFile ("".pushn 'a' 300) "x"; return "")
  r := r ++ (← t "bad descriptor" do let h ← IO.FS.Handle.mk "f" .read; h.putStr "abc"; h.flush; return "")
  r := r ++ (← t "readWrite creates nothing" do let _ ← IO.FS.Handle.mk "none" .readWrite; return "")
  r := r ++ (← t "readWrite keeps contents" do
    let h ← IO.FS.Handle.mk "f" .readWrite
    h.putStr "ab"
    h.flush
    IO.FS.readFile "f")
  return r
