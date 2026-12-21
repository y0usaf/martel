import LeanOS.Sha256
import LeanOS.Proc
import LeanOS.VmScripts

namespace LeanOS.MkImage

open LeanOS.Proc

def modeDir : Nat := 0o040000
def modeReg : Nat := 0o100000
def modeLnk : Nat := 0o120000

inductive Node where
  | dir (perm : Nat)
  | file (perm : Nat) (data : ByteArray)
  | link (target : String)

def Node.mode : Node → Nat
  | .dir p => modeDir + p
  | .file p _ => modeReg + p
  | .link _ => modeLnk + 0o777

def Node.payload : Node → ByteArray
  | .dir _ => ByteArray.empty
  | .file _ d => d
  | .link t => t.toUTF8

def Node.nlink : Node → Nat
  | .dir _ => 2
  | _ => 1

def hex8 (n : Nat) : String :=
  let ds := Nat.toDigits 16 n
  String.ofList (List.replicate (8 - ds.length) '0' ++ ds)

def padLen (n : Nat) : Nat := (4 - n % 4) % 4

def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

def header (nameSize mode nlink fileSize : Nat) : String :=
  "070701" ++ hex8 0 ++ hex8 mode ++ hex8 0 ++ hex8 0 ++ hex8 nlink ++ hex8 0 ++
  hex8 fileSize ++ hex8 0 ++ hex8 0 ++ hex8 0 ++ hex8 0 ++ hex8 nameSize ++ hex8 0

def writeEntry (h : IO.FS.Handle) (name : String) (mode nlink : Nat) (data : ByteArray) : IO Nat := do
  let nameB := name.toUTF8.push 0
  let hdr := (header nameB.size mode nlink data.size).toUTF8
  let headLen := hdr.size + nameB.size
  let p1 := padLen headLen
  let p2 := padLen (headLen + p1 + data.size)
  h.write hdr
  h.write nameB
  h.write (zeros p1)
  h.write data
  h.write (zeros p2)
  return headLen + p1 + data.size + p2

structure Tree where
  nodes : Array (String × Node) := #[]

def Tree.find? (t : Tree) (path : String) : Option Node :=
  (t.nodes.find? (fun e => e.1 == path)).map (·.2)

def Tree.has (t : Tree) (path : String) : Bool := (t.find? path).isSome

def Tree.put (t : Tree) (path : String) (n : Node) : Tree :=
  match t.nodes.findIdx? (fun e => e.1 == path) with
  | some i => { nodes := t.nodes.set! i (path, n) }
  | none => { nodes := t.nodes.push (path, n) }

def parents (path : String) : List String :=
  let comps := (path.splitOn "/").filter (· ≠ "")
  let rec go (acc : List String) (pre : String) : List String → List String
    | [] => acc.reverse
    | [_] => acc.reverse
    | c :: rest =>
      let p := if pre.isEmpty then c else pre ++ "/" ++ c
      go (p :: acc) p rest
  go [] "" comps

def Tree.ensureDirs (t : Tree) (paths : List String) : Tree :=
  paths.foldl (fun acc p => if acc.has p then acc else acc.put p (.dir 0o755)) t

def Tree.mkdirs (t : Tree) (path : String) : Tree :=
  t.ensureDirs (parents path ++ [path])

def Tree.finalize (t : Tree) : Array (String × Node) :=
  (t.nodes.foldl (fun acc e => acc.ensureDirs (parents e.1)) t).nodes.qsort (fun a b => a.1 < b.1)

def writeCpio (entries : Array (String × Node)) (out : System.FilePath) : IO Nat := do
  let tmp : System.FilePath := out.toString ++ ".tmp"
  let total ← IO.FS.withFile tmp .write fun h => do
    let mut n := 0
    for (name, node) in entries do
      n := n + (← writeEntry h name node.mode node.nlink node.payload)
    n := n + (← writeEntry h "TRAILER!!!" 0 1 ByteArray.empty)
    return n
  IO.FS.rename tmp out
  return total

def addDiskDir (t : Tree) (src : System.FilePath) (dst : String) : IO Tree := do
  let mut acc := t
  let mut todo := [(src, dst)]
  repeat
    match todo with
    | [] => break
    | (s, d) :: rest =>
      todo := rest
      acc := acc.mkdirs d
      for e in ← s.readDir do
        let rel := d ++ "/" ++ e.fileName
        match (← e.path.symlinkMetadata).type with
        | .dir => todo := (e.path, rel) :: todo
        | .file => acc := acc.put rel (.file 0o644 (← IO.FS.readBinFile e.path))
        | _ => throw <| IO.userError s!"mkimage: unsupported entry {e.path}"
  return acc

def pathEntries : IO (List String) := do
  match ← IO.getEnv "PATH" with
  | some p => return (p.splitOn ":").filter (· ≠ "")
  | none => return []

def findBusybox : IO System.FilePath := do
  if let some envBb ← IO.getEnv "LEANOS_BUSYBOX" then
    let p := System.FilePath.mk envBb
    if ← p.pathExists then
      return p
  for d in ← pathEntries do
    let cand : System.FilePath := System.FilePath.mk d / "busybox"
    if ← cand.pathExists then
      return cand
  throw <| IO.userError "busybox not found (set LEANOS_BUSYBOX or add busybox to PATH)"

def lddPaths (out : String) : List String :=
  (lines out).filterMap fun line =>
    match line.splitOn "(0x" with
    | before :: _ :: _ =>
      match ((before.splitOn " ").filter (· ≠ "")).reverse with
      | tok :: _ =>
        let tok := tok.trimAscii.toString
        if tok.startsWith "/" then some tok else none
      | [] => none
    | _ => none

def interpPaths (out : String) : List String :=
  (lines out).filterMap fun line =>
    match line.splitOn "program interpreter:" with
    | [_, rest] =>
      let p := ((rest.splitOn "]").headD "").trimAscii.toString
      if p.startsWith "/" then some p else none
    | _ => none

def collectLibs (bins : List System.FilePath) : IO (Array String) := do
  let mut libs : Array String := #[]
  for b in bins do
    let l ← run "ldd" #[b.toString]
    let r ← run "readelf" #["-l", b.toString]
    for p in lddPaths l.out ++ interpPaths r.out do
      if !libs.contains p && (← System.FilePath.pathExists p) then
        libs := libs.push p
  return libs

def x86Names : List String :=
  [ "lean-x86-hello", "lean-x86-arith", "lean-x86-stat", "lean-x86-grep" ]

def binNames : List String :=
  [ "lean-init", "lean-svc", "lean-switch", "lean-stat", "lean-grep", "leash-core" ] ++ x86Names

def busyboxApplets : List String :=
  [ "sh", "cat", "rm", "mkdir", "sleep", "ls", "grep", "echo", "chmod", "touch",
    "head", "wc", "test", "[", "true", "false" ]

structure Profile where
  label : String
  output : System.FilePath
  dirs : List String
  gens : List (String × System.FilePath)
  osRelease : String → String
  hostnameLink : Bool
  fixedSvcs : List String
  svcsFromOrder : Bool
  persistDirs : Bool
  e2eStoreName : String
  e2eLinks : List String
  script : String

structure Report where
  output : System.FilePath
  entries : Nat
  rawBytes : Nat
  libs : Nat
  svcs : Nat
  x86Verified : List String

def baseDirs : List String :=
  [ "dev", "proc", "sys", "tmp", "run", "run/svc", "etc", "bin",
    "var/lib/leanos", "var/log/leanos", "var/cells/sandbox",
    "leanos/store", "leanos/bin", "leanos/generations" ]

def minimalProfile (build : System.FilePath) : Profile :=
  { label := "mkimage"
    output := build / "leanos-initrd.cpio"
    dirs := baseDirs
    gens := [("1", build / "gen1"), ("2", build / "gen2")]
    osRelease := fun g => s!"NAME=LeanOS\nID=leanos\nVERSION_ID=0.1\nGENERATION={g}\n"
    hostnameLink := false
    fixedSvcs := ["klogd", "statd", "healthd", "metricsd"]
    svcsFromOrder := false
    persistDirs := false
    e2eStoreName := "leanos-vm-e2e"
    e2eLinks := ["leanos-vm-e2e"]
    script := LeanOS.VmScripts.vmScript }

def desktopProfile (build : System.FilePath) : Profile :=
  { label := "mkimage(desktop)"
    output := build / "leanos-desktop-initrd.cpio"
    dirs := baseDirs ++ ["btrfs", "persist", "boot", "root"]
    gens := [("1", build / "desktop-gen1"), ("2", build / "desktop-gen2")]
    osRelease := fun g => s!"NAME=LeanOS\nID=leanos\nVERSION_ID=0.2\nPROFILE=desktop\nGENERATION={g}\n"
    hostnameLink := true
    fixedSvcs := []
    svcsFromOrder := true
    persistDirs := true
    e2eStoreName := "leanos-desktop-e2e"
    e2eLinks := ["leanos-desktop-e2e", "leanos-vm-e2e"]
    script := LeanOS.VmScripts.desktopScript }

def isElf (d : ByteArray) : Bool :=
  d.size ≥ 64 && d.get! 0 == 0x7f && d.get! 1 == 0x45 && d.get! 2 == 0x4c && d.get! 3 == 0x46 && d.get! 4 == 2

def resolveExec (t : Tree) (binPath : String) : Option ByteArray :=
  match t.find? binPath with
  | some (.link target) =>
    match t.find? (target.drop 1).toString with
    | some (.file perm d) => if perm % 0o1000 / 0o100 % 2 == 1 then some d else none
    | _ => none
  | _ => none

def verifyX86 (t : Tree) : IO (List String) := do
  let mut ok := []
  for n in x86Names do
    match resolveExec t s!"leanos/bin/{n}" with
    | some d =>
      unless isElf d do
        throw <| IO.userError s!"mkimage: /leanos/bin/{n} is not an ELF64 binary"
      ok := ok ++ [n]
    | none => throw <| IO.userError s!"mkimage: /leanos/bin/{n} missing or not executable"
  return ok

def svcNamesOf (orderText : String) : List String :=
  (lines orderText).filterMap fun l =>
    if l.trimAscii.isEmpty then none else some ((l.splitOn "|").headD l)

def build (p : Profile) (binDir : System.FilePath) : IO Report := do
  let mut t : Tree := {}
  for d in p.dirs do
    t := t.mkdirs d
  let busybox ← findBusybox
  let bins : List (String × System.FilePath) :=
    binNames.map (fun (n : String) => (n, binDir / System.FilePath.mk n)) ++ [("busybox", busybox)]
  for (name, src) in bins do
    unless ← src.pathExists do
      throw <| IO.userError s!"missing binary: {src}"
    let data ← IO.FS.readBinFile src
    let h := (LeanOS.Sha256.hexDigest data).take 16
    let storeDir := s!"leanos/store/{h}-{name}"
    t := (t.mkdirs storeDir).put s!"{storeDir}/{name}" (.file 0o555 data)
    t := t.put s!"leanos/bin/{name}" (.link s!"/{storeDir}/{name}")
  t := t.put "init" (.link "/leanos/bin/lean-init")
  for a in busyboxApplets do
    t := t.put s!"bin/{a}" (.link "/leanos/bin/busybox")
  let mut svcs : List String := p.fixedSvcs
  for (g, src) in p.gens do
    let dst := s!"leanos/generations/{g}"
    t ← addDiskDir t src dst
    t := t.put s!"{dst}/etc/os-release" (.file 0o644 (p.osRelease g).toUTF8)
    if p.svcsFromOrder then
      for s in svcNamesOf (← IO.FS.readFile (src / "services.order")) do
        unless svcs.contains s do svcs := svcs ++ [s]
  let svcsSorted := (svcs.toArray.qsort (· < ·)).toList
  for s in svcsSorted do
    t := t.put s!"leanos/bin/{s}" (.link "/leanos/bin/lean-svc")
  if p.persistDirs then
    match p.gens.head? with
    | some (_, src) =>
      for l in lines (← IO.FS.readFile (src / "persist.spec")) do
        let pp := l.trimAscii.toString
        if pp.startsWith "/" then
          t := t.mkdirs (pp.drop 1).toString
    | none => pure ()
  t := t.put "leanos/current" (.link "/leanos/generations/1")
  if p.hostnameLink then
    t := t.put "etc/hostname" (.link "/leanos/current/etc/hostname")
  t := t.put "etc/leanos-gen" (.link "/leanos/current/etc/leanos-gen")
  t := t.put "etc/motd" (.link "/leanos/current/etc/motd")
  t := t.put "etc/os-release" (.link "/leanos/current/etc/os-release")
  let e2eStore := s!"leanos/store/0000000000000000-e2e/{p.e2eStoreName}"
  t := t.put e2eStore (.file 0o555 p.script.toUTF8)
  for l in p.e2eLinks do
    t := t.put s!"leanos/bin/{l}" (.link s!"/{e2eStore}")
  let libs ← collectLibs ((bins.filter (fun b => !b.1.startsWith "lean-x86-")).map (·.2))
  for lp in libs do
    let rel := (lp.drop 1).toString
    unless t.has rel do
      t := t.put rel (.file 0o555 (← IO.FS.readBinFile lp))
  let x86 ← verifyX86 t
  for l in p.e2eLinks do
    if (resolveExec t s!"leanos/bin/{l}").isNone then
      throw <| IO.userError s!"mkimage: /leanos/bin/{l} missing or not executable"
  let entries := t.finalize
  let raw ← writeCpio entries p.output
  let mib := (raw * 100 / 1048576).toFloat / 100.0
  IO.println s!"{p.label}: {p.output} raw={raw} bytes ({mib} MiB) entries={entries.size} libs={libs.size} svcs={svcsSorted.length} x86={String.intercalate "," x86}"
  return { output := p.output, entries := entries.size, rawBytes := raw, libs := libs.size,
           svcs := svcsSorted.length, x86Verified := x86 }

end LeanOS.MkImage
