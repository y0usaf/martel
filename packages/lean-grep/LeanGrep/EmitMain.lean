import LeanGrep.Codegen

def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    IO.FS.writeFile out LeanGrep.Codegen.emitStandaloneC
    return 0
  | _ =>
    IO.eprintln "usage: lean-grep-emit OUT.c"
    return 2
