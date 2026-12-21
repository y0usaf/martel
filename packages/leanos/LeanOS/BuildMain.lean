import LeanOS.MkImage

open LeanOS.Proc

def pkgBin (pkg name : String) : String := s!"packages/{pkg}/.lake/build/bin/{name}"

def workspacePackages : List String :=
  ["martel", "leash", "cleanker", "lean-grep", "tsp", "leanos"]

def userlandSources : List String := ["lean_init", "lean_svc", "lean_switch", "lean_stat"]

def planDumps : List (String × String) :=
  [("1", "build/gen1"), ("2", "build/gen2"),
   ("desktop-1", "build/desktop-gen1"), ("desktop-2", "build/desktop-gen2")]

def shippedBins : List String :=
  ["lean-init", "lean-svc", "lean-switch", "lean-stat", "lean-grep", "leash", "leash-core"] ++ LeanOS.MkImage.x86Names

def leashBuildFlags : Array String :=
  #[ "--shell-jobctl"
   , "--override", "Leash.Tty.nativeTermCols=tty.termCols"
   , "--override", "Leash.Tty.nativePollWinch=tty.pollWinch"
   , "--override", "Leash.Tty.nativeReadByte=tty.readByte"
   , "--pin", "Leash.Eval.evalExternalState" ]

def buildAll : IO Unit := do
  unless (← System.FilePath.pathExists "lakefile.lean") && (← System.FilePath.isDir "packages") do
    throw <| IO.userError "leanos-build must run from the repository root"
  for pkg in workspacePackages do
    let _ ← runChecked "lake" #["-d", s!"packages/{pkg}", "build"]
  let _ ← runChecked "lake" #["build"]
  IO.FS.createDirAll "build/bin"
  IO.FS.createDirAll "build/gen"
  let _ ← runChecked (pkgBin "leanos" "leanos-emit") #["build/gen"]
  for src in userlandSources do
    let out := "build/bin/" ++ src.replace "_" "-"
    let _ ← runChecked "gcc" #["-O2", "-Wall", "-Wextra", "-Werror", "-o", out, s!"build/gen/{src}.c"]
  let _ ← runChecked (pkgBin "lean-grep" "lean-grep-emit") #["build/gen/lean_grep_gen.c"]
  let _ ← runChecked "gcc"
    #["-O3", "-march=native", "-flto", "-fno-plt", "-pthread", "-o", "build/bin/lean-grep",
      "build/gen/lean_grep_gen.c"]
  let _ ← runChecked (pkgBin "leanos" "leanos-x86-emit") #["build/bin"]
  for b in LeanOS.MkImage.x86Names do
    chmodExec (System.FilePath.mk "build/bin" / b)
  let martel := (← IO.getEnv "LEANOS_MARTEL").getD (pkgBin "martel" "martel")
  let _ ← runChecked "lake"
    #["env", pkgBin "martel" "martel-ir-export", "--module", "Leash.Main", "--entry", "main", "-o", "build/gen/leash.lir"]
  let _ ← runChecked martel (#["lean-build", "build/gen/leash.lir", "-o", "build/bin/leash"] ++ leashBuildFlags)
  chmodExec "build/bin/leash"
  removeIfExists "build/bin/leash-core"
  let _ ← runChecked "ln" #["-s", "leash", "build/bin/leash-core"]
  for (gen, dir) in planDumps do
    removeIfExists dir
    let _ ← runChecked (pkgBin "leanos" "leanos-plan") #["dump", gen, dir]
  for stale in ["build/initramfs_stage", "build/initramfs_desktop_stage",
                "build/leanos-initrd.cpio.gz", "build/leanos-desktop-initrd.cpio.gz"] do
    removeIfExists stale
  let vm ← LeanOS.MkImage.build (LeanOS.MkImage.minimalProfile "build") "build/bin"
  let desk ← LeanOS.MkImage.build (LeanOS.MkImage.desktopProfile "build") "build/bin"
  IO.println "=== leanos-build artifacts ==="
  for b in shippedBins do
    let md ← (System.FilePath.mk "build/bin" / b).metadata
    IO.println s!"  build/bin/{b}: {md.byteSize} bytes"
  IO.println s!"  {vm.output}: {vm.rawBytes} bytes ({vm.entries} entries, {vm.libs} libs)"
  IO.println s!"  {desk.output}: {desk.rawBytes} bytes ({desk.entries} entries, {desk.libs} libs, {desk.svcs} svcs, x86={desk.x86Verified.length}/4 executable)"
  IO.println "LEANOS_BUILD_OK"

def main : IO UInt32 := do
  try
    buildAll
    return 0
  catch e =>
    IO.eprintln s!"leanos-build: {e}"
    return 1
