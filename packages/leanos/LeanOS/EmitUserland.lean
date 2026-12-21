import LeanOS.SwitchCodegen
import LeanOS.StatCodegen

open LeanOS.InitCodegen
open LeanOS.SwitchCodegen
open LeanOS.StatCodegen

def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def no_comments_spec (csrc : String) : Bool :=
  !(containsSubstr csrc "//") && !(containsSubstr csrc "/*")

def emitTarget (outDir fileName content : String) : IO Unit := do
  if !no_comments_spec content then
    throw <| IO.userError s!"comment detected in emitted file {fileName}"
  let path := System.FilePath.mk outDir / fileName
  IO.FS.writeFile path content
  IO.println s!"emitted {path} ({content.length} bytes)"

def main (args : List String) : IO Unit := do
  let outDir := args.headD ".lake/build/gen"
  IO.FS.createDirAll (System.FilePath.mk outDir)
  emitTarget outDir "lean_init.c" emitInitC
  emitTarget outDir "lean_svc.c" emitSvcC
  emitTarget outDir "lean_switch.c" emitSwitchC
  emitTarget outDir "lean_stat.c" emitStatC
