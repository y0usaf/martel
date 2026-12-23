import MartelDigest

def main (args : List String) : IO UInt32 := do
  match args with
  | [sysroot, exporter] =>
    IO.println s!"sysroot={sysroot}"
    IO.println s!"version={Lean.versionString}"
    IO.println s!"lean={← MartelDigest.ofToolchain sysroot}"
    if ← (System.FilePath.mk exporter).pathExists then
      IO.println s!"exporter={exporter}"
      IO.println s!"exporterDigest={← MartelDigest.ofFile exporter}"
    return 0
  | _ =>
    IO.eprintln "usage: martel-pin <lean sysroot> <martel-ir-export>"
    return 1
