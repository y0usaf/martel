import Martel

namespace Martel.Cli

structure CliArgs where
  lirPath : String := ""
  outPath : String := ""
  entry : Option String := none
  optimize : Bool := true
  avx512 : Bool := true
  shellJobctl : Bool := false
  keepSigpipe : Bool := false
  deepStack : Bool := false
  autoHooks : Bool := false
  overrides : Array Martel.LeanIr.NativeOverrideDesc := Martel.LeanIr.defaultNativeOverrides
  pins : Array String := #[]
  mapPath : String := ""

def parseArgs (cur : CliArgs) : List String → Except String CliArgs
  | [] => .ok cur
  | "-o" :: p :: rest => parseArgs { cur with outPath := p } rest
  | "--entry" :: e :: rest => parseArgs { cur with entry := some e } rest
  | "--no-opt" :: rest => parseArgs { cur with optimize := false } rest
  | "--no-avx512" :: rest => parseArgs { cur with avx512 := false } rest
  | "--shell-jobctl" :: rest => parseArgs { cur with shellJobctl := true } rest
  | "--keep-sigpipe" :: rest => parseArgs { cur with keepSigpipe := true } rest
  | "--deep-stack" :: rest => parseArgs { cur with deepStack := true } rest
  | "--auto-hooks" :: rest => parseArgs { cur with autoHooks := true } rest
  | "--override" :: spec :: rest =>
    match Martel.LeanIr.parseNativeOverride spec with
    | .ok ov => parseArgs { cur with overrides := cur.overrides.push ov } rest
    | .error e => .error e
  | "--pin" :: sym :: rest => parseArgs { cur with pins := cur.pins.push sym } rest
  | "--map" :: p :: rest => parseArgs { cur with mapPath := p } rest
  | flag :: rest =>
    if strStartsWith flag "-" then .error s!"unknown flag: {flag}"
    else if strIsEmpty cur.lirPath then parseArgs { cur with lirPath := flag } rest
    else .error s!"unexpected argument: {flag}"

def compileLirFile (a : CliArgs) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile a.lirPath
  match Martel.Lir.decodeLir bytes with
  | .error e =>
    IO.eprintln s!"error: {e}"
    return 1
  | .ok m0 =>
    let m := if a.autoHooks then Martel.Build.patchLirExterns m0 else m0
    let (shellJobctl, overrides, pins) :=
      if a.autoHooks then
        let (sj, ovs, ps) := Martel.Build.detectAutoHooks m
        (a.shellJobctl || sj, ovs, a.pins ++ ps)
      else
        (a.shellJobctl, a.overrides, a.pins)
    let opts : Martel.LeanIr.CompileOpts := {
      entry := a.entry
      optimize := a.optimize
      avx512 := a.avx512
      shellJobctl := shellJobctl
      keepSigpipe := a.keepSigpipe
      deepStack := a.deepStack
      overrides := overrides
      pins := pins
    }
    match Martel.LeanIr.lowerModule m opts with
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
    | .ok lm =>
      match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
      | .error e =>
        IO.eprintln s!"error: {e}"
        return 1
      | .ok (code, entryOff, stats) =>
        try
          Martel.Elf.writeElf64 a.outPath code entryOff lm.rodata lm.bssLen
        catch e =>
          IO.eprintln s!"error: {e}"
          return 1
        unless Martel.strIsEmpty a.mapPath do
          IO.FS.writeFile a.mapPath (String.intercalate "\n" (stats.toList.map fun st =>
            s!"{st.start} {st.size} {st.fidx} {lm.names.getD st.fidx ""}"))
        return 0

def analyzeFile (path : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  match Martel.Lir.decodeLir bytes with
  | .error e =>
    IO.eprintln s!"error: {e}"
    return 1
  | .ok m =>
    let sizes : HMap String Nat :=
      match Martel.LeanIr.lowerModule m {} with
      | .error _ => {}
      | .ok lm =>
        match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
        | .error _ => {}
        | .ok (_, _, stats) => stats.foldl (fun h st => h.insert (lm.names.getD st.fidx "") st.size) {}
    IO.print (Martel.Analyze.report m sizes)
    return 0

end Martel.Cli

def main (args : List String) : IO UInt32 := do
  match args with
  | "build" :: rest => Martel.Build.runBuild rest
  | "check" :: rest => Martel.Build.runCheck rest
  | "env" :: rest => Martel.Build.runEnv rest
  | "lean-build" :: rest =>
    match Martel.Cli.parseArgs {} rest with
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 1
    | .ok a =>
      if Martel.strIsEmpty a.lirPath || Martel.strIsEmpty a.outPath then
        IO.eprintln "usage: martel lean-build <in.lir> -o <out.elf> [--entry main]"
        return 1
      Martel.Cli.compileLirFile a
  | ["analyze", path] => Martel.Cli.analyzeFile path
  | _ =>
    IO.eprintln "usage: martel <build|check|env|lean-build|analyze> [args...]"
    return 1
