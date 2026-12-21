import LeanGrep

open LeanGrep

def main (args : List String) : IO UInt32 := do
  match args with
  | [pat, file] =>
    let p := pat.toUTF8
    let h ← IO.FS.readBinFile file
    if hp : 0 < p.size then
      let out ← IO.getStdout
      let ls := grepLines h p (choosePlan p hp)
      for (t, e) in ls do
        out.write (h.extract t e)
        out.write (ByteArray.mk #[10])
      return (if ls.isEmpty then 1 else 0)
    else
      return 2
  | _ => IO.eprintln "usage: lean-grep-ref PATTERN FILE"; return 2
