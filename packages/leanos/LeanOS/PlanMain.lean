import LeanOS.Hosts.Gen2
import LeanOS.Hosts.ExampleDesktop

open LeanOS

private def joinComma (xs : List String) : String :=
  match xs with
  | [] => "-"
  | _ => String.intercalate "," xs

private def formatAdapter : SourceAdapter → String
  | .url uri sha => s!"url\t{uri}\t{sha}"
  | .git repo rev sha => s!"git\t{repo}\t{rev}\t{sha}"
  | .steamDepot app depot manifest sha gcKeep =>
    s!"steamDepot\t{app}\t{depot}\t{manifest}\t{sha}\t{gcKeep}"
  | .magnet infoHash sha => s!"magnet\t{infoHash}\t{sha}"

private def formatOctal (n : Nat) : String :=
  String.ofList (Nat.toDigits 8 n)

private def stripEtcPrefix (p : String) : String :=
  if p.startsWith "/etc/" then
    (p.drop 5).toString
  else if p.startsWith "/" then
    (p.drop 1).toString
  else
    p

private def renderLines (xs : List String) : String :=
  match xs with
  | [] => ""
  | _ => String.intercalate "\n" xs ++ "\n"

private def renderManifest (h : HostConfig) (ordered : List Service) : String :=
  let header :=
    [ s!"hostname={h.hostname}"
    , s!"generation={h.generation}"
    , s!"valid=true"
    , s!"packages_count={h.packages.length}"
    , s!"mounts_count={h.mounts.length}"
    , s!"cells_count={h.cells.length}"
    , s!"services_count={ordered.length}"
    , s!"mutable_dirs_count={h.mutableDirs.length}"
    , s!"mutable_files_count={h.mutableFiles.length}"
    , s!"etc_files_count={h.etcFiles.length}"
    , s!"kernel_modules_count={h.kernelModules.length}"
    , s!"kernel_params_count={h.kernelParams.length}"
    , s!"persist_paths_count={h.persistPaths.length}"
    , s!"gc_keep_gens={h.gc.keepGens}"
    , s!"gc_keep_tagged={h.gc.keepTagged}" ]
  let pkgLines := h.packages.map fun p =>
    s!"package={p.name}\t{p.version}\t{p.gcKeep}\t{formatAdapter p.source}"
  let cellLines := h.cells.map fun c =>
    s!"cell={c.name}\t{c.root}\t{c.allowNet}\t{joinComma c.allowPaths}"
  let paramLines := h.kernelParams.map fun kp =>
    s!"kernel_param={kp}"
  renderLines (header ++ pkgLines ++ cellLines ++ paramLines)

private def renderServicesOrder (ordered : List Service) : String :=
  renderLines <| ordered.map fun s =>
    let portStr := match s.ports with | p :: _ => toString p | [] => "0"
    s!"{s.name}|{s.exec}|{s.readyFile}|{portStr}|{String.intercalate "," s.deps}"

private def renderMounts (h : HostConfig) : String :=
  renderLines <| h.mounts.map fun m =>
    s!"{m.target}\t{m.fsType}\t{if m.readOnly then "ro" else "rw"}"

private def renderMutable (h : HostConfig) : String :=
  renderLines <| h.mutableDirs.map (fun d => s!"dir {d.path} {formatOctal d.mode}") ++
    h.mutableFiles.map (fun f => s!"file {f.path} {formatOctal f.mode}")

private def selectHost (gen : String) : Option HostConfig :=
  match gen with
  | "1" => some Gen1.host
  | "2" => some Gen2.host
  | "desktop-1" => some ExampleDesktop.host
  | "desktop-2" => some ExampleDesktop.hostGen2
  | _ => none

private def dumpHost (h : HostConfig) (outDir : System.FilePath) : IO UInt32 := do
  if !HostValid h then
    IO.eprintln s!"error: host generation {h.generation} failed HostValid check"
    return 1
  match topoSort h.services with
  | none =>
    IO.eprintln s!"error: host generation {h.generation} failed topoSort"
    return 1
  | some ordered =>
    IO.FS.createDirAll outDir
    IO.FS.createDirAll (outDir / "etc")
    IO.FS.writeFile (outDir / "manifest") (renderManifest h ordered)
    IO.FS.writeFile (outDir / "services.order") (renderServicesOrder ordered)
    IO.FS.writeFile (outDir / "mounts.spec") (renderMounts h)
    IO.FS.writeFile (outDir / "mutable.spec") (renderMutable h)
    IO.FS.writeFile (outDir / "kernel-modules.spec") (renderLines h.kernelModules)
    IO.FS.writeFile (outDir / "persist.spec") (renderLines h.persistPaths)
    for ef in h.etcFiles do
      let rel := stripEtcPrefix ef.path
      let dest := outDir / "etc" / rel
      if let some parent := dest.parent then
        IO.FS.createDirAll parent
      IO.FS.writeFile dest ef.content
    IO.println s!"dumped generation {h.generation} ({h.hostname}) to {outDir}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["dump", gen, outDir] =>
    match selectHost gen with
    | none =>
      IO.eprintln s!"error: unknown generation '{gen}' (expected 1, 2, desktop-1, or desktop-2)"
      return 1
    | some h =>
      dumpHost h outDir
  | _ =>
    IO.eprintln "usage: leanos-plan dump <1|2|desktop-1|desktop-2> <outdir>"
    return 2
