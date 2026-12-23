import LeanOS.Json
import LeanOS.LeanLex
import LeanOS.MkImage

open LeanOS.Proc
open LeanOS.Json

abbrev Fails := IO.Ref (Array String × Nat)

def say (r : Fails) (line : String) : IO Unit :=
  r.modify fun (out, n) => (out.push line, n)

def chk (r : Fails) (ok : Bool) (msg : String) : IO Unit :=
  r.modify fun (out, n) => (out.push s!"  {if ok then "ok  " else "FAIL"} {msg}", if ok then n else n + 1)

def parMap (xs : List α) (f : α → IO β) : IO (List β) := do
  let ts ← xs.mapM fun x => IO.asTask (f x) .dedicated
  ts.mapM fun t => do IO.ofExcept (← IO.wait t)

def leanRunPkg (pkgDir file : String) : IO Result :=
  run "lake" #["env", "lean", file] (some pkgDir) none #[("LEAN_PATH", none)]

def allowedNames : List String :=
  ["README.md", "AGENTS.md", "LICENSE", ".gitignore", "lake-manifest.json", "lean-toolchain"]

def baseName (p : String) : String := (p.splitOn "/").getLast!

def allowedTracked (p : String) : Bool :=
  let b := baseName p
  (b.endsWith ".lean" && b != ".lean") || allowedNames.contains b

def pkgSpecs : List (String × List String) :=
  [ ("martel", ["Martel", "MartelKernel", "MartelExport", "MartelDigest", "MartelPins", "Lean", "Std", "Init", "Lake"])
  , ("leash", ["Leash", "Std", "Init", "Lake"])
  , ("cleanker", ["Cleanker", "Std", "Init", "Lake"])
  , ("lean-grep", ["LeanGrep", "Std", "Init", "Lake"])
  , ("tsp", ["Tsp", "Std", "Init", "Lake"])
  , ("leanos", ["LeanOS", "Std", "Init", "Lake"]) ]

def extractImports (src : String) : List String :=
  (lines src).filterMap fun raw =>
    let l := raw.trimAscii.toString
    if l.startsWith "import " then
      let rest := ((l.drop 7).toString.trimAscii.toString.splitOn " ").headD ""
      if rest.isEmpty then none else some rest
    else none

def importAllowed (allowed : List String) (imp : String) : Bool :=
  let top := (imp.splitOn ".").headD imp
  allowed.contains top

def extractLeanOptions (src : String) : Option String :=
  match src.splitOn "  leanOptions := #[" with
  | [_, rest] =>
    match rest.splitOn "\n  ]" with
    | body :: _ :: _ => some body
    | _ => none
  | _ => none

def gitFiles : IO (Result × Array String) := do
  let ls ← run "git" #["ls-files", "-z", "--cached", "--others", "--exclude-standard"]
  let tracked := ((ls.out.splitOn "\x00").filter (fun l => !l.isEmpty)).toArray
  let mut present := #[]
  for f in tracked do
    if ← System.FilePath.pathExists f then present := present.push f
  return (ls, present)

def gate0 (r : Fails) : IO Unit := do
  let (ls, present) ← gitFiles
  chk r (ls.code == 0 && !present.isEmpty) s!"package boundary file inventory ({present.size} files)"
  for (pkg, _) in pkgSpecs do
    let b ← run "lake" #["-d", s!"packages/{pkg}", "build"] none none #[("LEAN_PATH", none)]
    if b.code != 0 then
      say r s!"    standalone build failed for packages/{pkg}: {b.err.trimAscii}"
    chk r (b.code == 0) s!"standalone build: lake -d packages/{pkg} build (rc={b.code})"
  let mut badImports := 0
  for (pkg, allowed) in pkgSpecs do
    let pfx := s!"packages/{pkg}/"
    let pkgFiles := present.filter (fun f => f.startsWith pfx && f.endsWith ".lean")
    for f in pkgFiles do
      let src ← IO.FS.readFile f
      for imp in extractImports src do
        unless importAllowed allowed imp do
          say r s!"    forbidden cross-package import in {f}: import {imp}"
          badImports := badImports + 1
  chk r (badImports == 0) s!"zero cross-package Lean imports across {pkgSpecs.length} packages ({badImports} found)"
  let mut badRefs := 0
  let martelFiles := present.filter (fun f => f.startsWith "packages/martel/" && f.endsWith ".lean")
  for f in martelFiles do
    let src ← IO.FS.readFile f
    if contains src "Leash." || contains src "LeanOS." then
      say r s!"    forbidden sibling reference in {f}"
      badRefs := badRefs + 1
  chk r (badRefs == 0) s!"martel decoupling: zero Leash./LeanOS. references in {martelFiles.size} files ({badRefs} found)"
  let rootTc ← IO.FS.readFile "lean-toolchain"
  let mut tcOk := true
  for (pkg, _) in pkgSpecs do
    let tc ← IO.FS.readFile s!"packages/{pkg}/lean-toolchain"
    if tc != rootTc then
      say r s!"    lean-toolchain mismatch in packages/{pkg}"
      tcOk := false
  chk r tcOk s!"all {pkgSpecs.length + 1} lean-toolchain files identical ({rootTc.trimAscii})"
  let rootOpts := extractLeanOptions (← IO.FS.readFile "lakefile.lean")
  let mut optsOk := rootOpts.isSome
  for (pkg, _) in pkgSpecs do
    let o := extractLeanOptions (← IO.FS.readFile s!"packages/{pkg}/lakefile.lean")
    if o != rootOpts then
      say r s!"    leanOptions mismatch in packages/{pkg}/lakefile.lean"
      optsOk := false
  chk r optsOk "all 6 lakefile.lean strict leanOptions blocks identical"

def gate1 (r : Fails) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let (ls, present) ← gitFiles
  chk r (ls.code == 0) s!"git ls-files succeeded (rc={ls.code})"
  let bad := present.filter (fun f => !allowedTracked f)
  for b in bad do say r s!"    forbidden file: {b}"
  let files : Array System.FilePath := (present.filter (·.endsWith ".lean")).map System.FilePath.mk
  chk r (ls.code == 0 && present.size > 0 && files.size > 0 && bad.isEmpty)
    s!"repo purity: {present.size} files, {files.size} .lean, {bad.size} non-Lean/forbidden ({((← IO.monoNanosNow) - t0) / 1000} µs)"
  let mut nComments := 0
  let mut nTok := 0
  let mut nPartial := 0
  let mut nLeash := 0
  for f in files do
    let src ← IO.FS.readFile f
    let s := LeanOS.LeanLex.scanSource src
    for x in s.findings do
      say r s!"    {f}:{x.line}: {x.kind}"
      if contains x.kind "comment" then nComments := nComments + 1 else nTok := nTok + 1
    if f.toString.startsWith "packages/leash/Leash/" then
      nLeash := nLeash + 1
      let cs := src.toList.toArray
      for (pos, tok) in s.idents do
        if tok == "partial" then
          say r s!"    {f}:{LeanOS.LeanLex.lineAt cs pos}: forbidden partial in leash"
          nPartial := nPartial + 1
  chk r (nComments == 0) s!"zero comments in {files.size} Lean files ({nComments} found)"
  chk r (nTok == 0) s!"zero sorry/admit/native_decide/axiom/unsafe/dbg_trace in {files.size} Lean files ({nTok} found)"
  chk r (nPartial == 0) s!"zero partial defs in {nLeash} leash Lean files ({nPartial} found)"

def axiomFiles : List (String × String) :=
  [ ("packages/leanos", "scripts/AxiomsCore.lean")
  , ("packages/leanos", "scripts/AxiomsUserland.lean")
  , ("packages/leanos", "scripts/AxiomsX86.lean")
  , ("packages/lean-grep", "scripts/Axioms.lean")
  , ("packages/leash", "scripts/Axioms.lean")
  , ("packages/cleanker", "scripts/Axioms.lean")
  , ("packages/tsp", "scripts/Axioms.lean") ]

def stdAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

def axiomsIn (out : String) : List String :=
  ((out.splitOn "depends on axioms: [").drop 1).flatMap fun seg =>
    (((seg.splitOn "]").headD "").splitOn ",").map (fun a => a.trimAscii.toString)

def countOcc (hay needle : String) : Nat := (hay.splitOn needle).length - 1

def gate2 (r : Fails) : IO Unit := do
  let mut total := 0
  let results ← parMap axiomFiles (fun (pkgDir, f) => leanRunPkg pkgDir f)
  for ((pkgDir, f), res) in axiomFiles.zip results do
    let txt := res.out ++ res.err
    let decls := countOcc txt "depends on axioms" + countOcc txt "does not depend on any axioms"
    let axs := axiomsIn txt
    let bad := axs.filter (fun a => !stdAxioms.contains a)
    let used := stdAxioms.filter (fun a => axs.contains a)
    total := total + decls
    chk r (res.code == 0 && decls > 0 && bad.isEmpty && !contains txt ": error")
      s!"{pkgDir}/{f}: rc={res.code} decls={decls} axioms={used} nonstandard={bad.eraseDups}"
  chk r (total > 0) s!"axiom audit covered {total} declarations"

def gate3 (r : Fails) : IO Unit := do
  let files := (← System.FilePath.readDir "packages/leanos/tests/negative").map (·.fileName)
    |>.filter (fun f => f.endsWith ".lean")
    |>.qsort (fun a b => a < b)
  chk r (files.size == 7) s!"found {files.size} negative tests (expected 7)"
  let results ← parMap files.toList (fun f => leanRunPkg "packages/leanos" s!"tests/negative/{f}")
  for (f, res) in files.toList.zip results do
    let txt := res.out ++ res.err
    chk r (res.code != 0 && contains txt "`decide` proved that the proposition" && contains txt "is false")
      s!"tests/negative/{f} rejected by decide (rc={res.code})"

def gate4 (r : Fails) : IO Unit := do
  IO.FS.createDirAll "build/check"
  IO.FS.writeFile "build/check/sample.txt" "hello
LeanOS proved kernel
world
"
  IO.FS.writeFile "build/check/stat.txt" "1234567"
  for b in LeanOS.MkImage.x86Names do
    let p := System.FilePath.mk "build/bin" / b
    let d ← IO.FS.readBinFile p
    let s := String.fromUTF8! (ByteArray.mk (d.data.map (fun c => if c < 128 then c else 63)))
    chk r (LeanOS.MkImage.isElf d && !contains s "ld-linux" && !contains s "libc.so")
      s!"{p}: static ELF64, {d.size} bytes, no interp/libc"
  let trust ← run "lean" #["--run", "packages/martel/scripts/TrustTest.lean", "packages/martel/.lake/build/bin/martel"]
  unless trust.code == 0 do
    say r s!"{trust.out}{trust.err}"
  chk r (trust.code == 0) s!"martel cache, toolchain and output tests (rc={trust.code})"
  let h ← run "build/bin/lean-x86-hello" #[]
  chk r (h.code == 0 && h.out.trimAscii.toString == "LEANOS_X86_ELF_VERIFIED: 0_C 0_GCC 0_LIBC") s!"lean-x86-hello rc={h.code} out={h.out.trimAscii}"
  let a ← run "build/bin/lean-x86-arith" #[]
  chk r (a.code == 0 && a.out.trimAscii.toString == "LEANOS_X86_ARITH_OK") s!"lean-x86-arith rc={a.code} out={a.out.trimAscii}"
  let sm ← run "build/bin/lean-x86-stat" #["build/check/no-such-file"]
  chk r (sm.code == 1) s!"lean-x86-stat missing -> rc={sm.code} (expected 1)"
  let st ← run "build/bin/lean-x86-stat" #["build/check/stat.txt"]
  let stl := lines st.out
  chk r (st.code == 0 && stl.contains "type=file" && stl.contains "size=7") s!"lean-x86-stat regular file rc={st.code} [{String.intercalate " " stl}]"
  let sd ← run "build/bin/lean-x86-stat" #["build/check"]
  chk r (sd.code == 0 && (lines sd.out).contains "type=dir") s!"lean-x86-stat dir rc={sd.code}"
  let g ← run "build/bin/lean-x86-grep" #["proved", "build/check/sample.txt"]
  chk r (g.code == 0 && g.out == "LeanOS proved kernel\n") s!"lean-x86-grep match -> rc={g.code} out={g.out.trimAscii}"
  let gn ← run "build/bin/lean-x86-grep" #["zzz_absent", "build/check/sample.txt"]
  chk r (gn.code == 1 && gn.out.isEmpty) s!"lean-x86-grep no-match -> rc={gn.code}"
  let gu ← run "build/bin/lean-x86-grep" #[]
  chk r (gu.code == 2) s!"lean-x86-grep usage -> rc={gu.code} (expected 2)"

def frame (code : String) (reset : Bool := false) : String :=
  "{\"code\":" ++ quote code ++ ",\"reset\":" ++ (if reset then "true" else "false") ++ "}"

def writeSampleFile (path : System.FilePath) (tag : String) (count lineBytes : Nat) : IO Unit := do
  let pad := String.ofList (List.replicate lineBytes 'x')
  let h ← IO.FS.Handle.mk path .write
  for i in [0:count] do
    h.putStr s!"sample {tag} {i} {pad}\n"
  h.flush

def vmHwmKb (out : String) : Nat :=
  match (lines out).reverse with
  | l :: _ => if l.startsWith "VmHWM:" then (String.ofList ((l.toList.drop 6).filter Char.isDigit)).toNat! else 0
  | [] => 0

def withoutLast (out : String) : String :=
  String.intercalate "" ((lines out).dropLast.map (· ++ "\n"))

def timedRun (cmd : String) (args : Array String) (cwd : System.FilePath) (input : Option String := none) :
    IO (LeanOS.Proc.Result × Nat) := do
  let t0 ← IO.monoNanosNow
  let res ← run cmd args (some cwd) input
  let t1 ← IO.monoNanosNow
  return (res, (t1 - t0) / 1000)

def gate5Stream (r : Fails) (bin : String) : IO Unit := do
  let dir := System.FilePath.mk "build/check/pipe-stream"
  removeIfExists dir
  IO.FS.createDirAll (dir / "logs")
  IO.FS.createDirAll (dir / "data")
  let dirAbs ← IO.FS.realPath dir
  let n := 33000
  writeSampleFile (dirAbs / "data" / "big.jsonl") "data" n 2048
  writeSampleFile (dirAbs / "logs" / "archive.tmp.jsonl") "tmp" 4000 2048
  writeSampleFile (dirAbs / "data" / "mid.txt") "mid" 512 2048
  let inBytes := (← (dirAbs / "data" / "big.jsonl").metadata).byteSize.toNat
  let inKb := inBytes / 1024
  let pad := String.ofList (List.replicate 2048 'x')
  let tailOf := fun (pre : String) =>
    String.join ((List.range 15).map fun k =>
      String.ofList ((pre ++ s!"sample data {n - 15 + k} {pad}").toList.take 240) ++ "\n")
  let hwmCmd := "grep VmHWM /proc/$$/status"
  let catCmd := "cat data/big.jsonl 2>/dev/null | grep -v '\\.tmp\\.jsonl' | tail -n 15 | cut -c1-240"
  let (c, cUs) ← timedRun bin #["-c", catCmd ++ "; " ++ hwmCmd] dirAbs
  let cKb := vmHwmKb c.out
  chk r (c.code == 0 && withoutLast c.out == tailOf "" && cKb > 0 && cKb < inKb)
    s!"-c {inBytes} B `cat 2>/dev/null | grep -v | tail -n 15 | cut -c1-240` streams: rc={c.code} {cUs} us leash VmHWM={cKb} KB < input {inKb} KB"
  let trig := "grep -r -H -i 'sample' logs/ data/big.jsonl 2>/dev/null | grep -v '\\.tmp\\.jsonl' | tail -n 15 | cut -c1-240 || true"
  let (t, tUs) ← timedRun bin #["--repl"] dirAbs (some (trig ++ "\n" ++ hwmCmd ++ "\n"))
  let tKb := vmHwmKb t.out
  chk r (t.code == 0 && withoutLast t.out == tailOf "data/big.jsonl:" && tKb > 0 && tKb < inKb)
    s!"--repl pipeline (2>/dev/null | grep -v | tail -n 15 | cut -c1-240 || true): rc={t.code} {tUs} us leash VmHWM={tKb} KB < input {inKb} KB"
  let midBytes := (← (dirAbs / "data" / "mid.txt").metadata).byteSize.toNat
  let (x, xUs) ← timedRun bin #["-c", "x=$(cat data/mid.txt); y=${x:1000:30000}; echo ${#x} ${#y}"] dirAbs
  chk r (x.code == 0 && x.out == s!"{midBytes - 1} 30000\n")
    s!"-c x=$(cat {midBytes} B) + $\{x:1000:30000} frees deep List Char without SIGSEGV: rc={x.code} {xUs} us"
  let (w, wUs) ← timedRun bin #["-c", "wc -l < data/mid.txt"] dirAbs
  chk r (w.code == 0 && w.out.trimAscii.toString == "512")
    s!"-c wc -l < {midBytes} B builtin without SIGSEGV: rc={w.code} {wUs} us"
  removeIfExists dir

def gate5 (r : Fails) : IO Unit := do
  let bin ← IO.FS.realPath "build/bin/leash-core"
  let v ← run bin.toString #["--version"]
  chk r (v.code == 0 && v.out.startsWith "leash ") s!"--version rc={v.code} {v.out.trimAscii}"
  let bf ← run bin.toString #["--bogus-flag"]
  chk r (bf.code == 2) s!"--bogus-flag -> rc={bf.code} (expected 2)"
  let c1 ← run bin.toString #["-c", "echo hello world"]
  chk r (c1.code == 0 && c1.out == "hello world\n") s!"-c echo -> rc={c1.code}"
  let c7 ← run bin.toString #["-c", "exit 7"]
  chk r (c7.code == 7) s!"-c exit 7 -> rc={c7.code}"
  let cp ← run bin.toString #["-c", "printf 'a\\nb\\nc\\n' | wc -l"]
  chk r (cp.code == 0 && cp.out.trimAscii.toString == "3") s!"-c pipeline -> {cp.out.trimAscii}"
  gate5Stream r bin.toString
  let outer := System.FilePath.mk "build/check/repl"
  removeIfExists outer
  IO.FS.createDirAll (outer / "sandbox" / "work")
  let outerAbs ← IO.FS.realPath outer
  let sb ← IO.FS.realPath (outer / "sandbox")
  IO.FS.writeFile (outerAbs / "escape.txt") "secret\n"
  let ln ← run "ln" #["-s", outerAbs.toString, (sb / "link_out").toString]
  chk r (ln.code == 0) "created symlink escape probe"
  let bad ← run bin.toString #["--sandbox", (outerAbs / "does-not-exist").toString, "-c", "pwd"]
  chk r (bad.code == 2) s!"--sandbox missing dir -> rc={bad.code} (expected 2)"
  let child ← IO.Process.spawn
    { cmd := bin.toString, args := #["--json", "--sandbox", sb.toString], cwd := sb,
      stdin := .piped, stdout := .piped, stderr := .null }
  let sendRaw := fun (line : String) => do
    child.stdin.putStr (line ++ "\n")
    child.stdin.flush
    let raw ← child.stdout.getLine
    let single := raw.endsWith "\n" && !contains (raw.dropEnd 1).toString "\n" && !contains raw "\r"
    match parse (raw.dropEnd 1).toString with
    | .ok val => return (single, val)
    | .error e => return (false, Val.obj #[("parse_error", .str e)])
  let send := fun (code : String) (reset : Bool) => sendRaw (frame code reset)
  let okOf := fun (v : Val) => v.bool? "ok" == some true
  let failOf := fun (v : Val) => v.bool? "ok" == some false
  let (s1, v1) ← send "pwd" false
  chk r (s1 && okOf v1 && v1.int? "exit_code" == some 0 && v1.str? "cwd" == some sb.toString &&
    (v1.str? "stdout").map (·.trimAscii.toString) == some sb.toString && v1.bool? "reset" == some false &&
    (v1.int? "duration_ms").isSome) "NDJSON pwd frame: single-line, ok, cwd, duration_ms"
  let (s2, v2) ← send "sh -c 'echo $AGENT_TAG && exit 5'" false
  chk r (s2 && failOf v2 && v2.int? "exit_code" == some 5) s!"command exit code propagated ({(v2.int? "exit_code").getD (-1)})"
  let (_, v3) ← send "export AGENT_TAG=\"alpha beta\"" false
  let (_, v4) ← send "sh -c 'printf \"%s\" \"$AGENT_TAG\"'" false
  chk r (okOf v3 && v4.str? "stdout" == some "alpha beta") "env persistence across frames"
  let (s5, v5) ← send "printf 'q\"b\\\\l1\\nl2\\tt\\001\\010\\014'" false
  chk r (s5 && v5.str? "stdout" == some "q\"b\\l1\nl2\tt\x01\x08\x0c") "NDJSON escape roundtrip (quote, backslash, newline, tab, control)"
  let (s6, v6) ← sendRaw "{not json"
  chk r (s6 && failOf v6 && v6.int? "exit_code" == some 2) "malformed frame -> ok=false exit_code=2"
  let (_, v7) ← send "cd work" false
  let (_, v8) ← send "pwd" true
  chk r ((v7.str? "cwd") == some (sb / "work").toString && v8.bool? "reset" == some true &&
    v8.str? "cwd" == some sb.toString) "cd persistence and reset"
  let (_, w1) ← send "write ok.txt \"allowed\"" false
  chk r (okOf w1 && (← IO.FS.readFile (sb / "ok.txt")) == "allowed") "write inside sandbox"
  let (_, p1) ← send "patch ok.txt \"allowed\" \"patched\"" false
  chk r (okOf p1 && (← IO.FS.readFile (sb / "ok.txt")) == "patched") "patch unique match applied"
  let (_, w2) ← send "write dup.txt \"aaa\"" false
  let (_, p2) ← send "patch dup.txt \"aa\" \"b\"" false
  chk r (okOf w2 && failOf p2 && (← IO.FS.readFile (sb / "dup.txt")) == "aaa") "patch ambiguous match rejected, file unchanged"
  let (_, p3) ← send "patch dup.txt \"NONEXISTENT\" \"x\"" false
  let (_, p4) ← send "patch dup.txt \"\" \"x\"" false
  chk r (failOf p3 && failOf p4) "patch missing/empty needle rejected"
  let (_, w3) ← send "write meta.txt \"x > y && z | w\"" false
  let (_, p5) ← send "patch meta.txt \"x > y\" \"x >= y\"" false
  chk r (okOf w3 && okOf p5 && (← IO.FS.readFile (sb / "meta.txt")) == "x >= y && z | w") "patch with shell metacharacters"
  let escapes : List (String × System.FilePath) :=
    [ ("write ../nope.txt \"evil\"", outerAbs / "nope.txt"),
      ("write sub/../../nope2.txt \"evil\"", outerAbs / "nope2.txt"),
      (s!"write {outerAbs / "abs_nope.txt"} \"evil\"", outerAbs / "abs_nope.txt"),
      ("write link_out/sym_nope.txt \"evil\"", outerAbs / "sym_nope.txt") ]
  for (cmd, target) in escapes do
    let (_, e) ← send cmd false
    let msg := ((e.str? "stderr").getD "").toLower
    chk r (failOf e && contains msg "sandbox" && !(← target.pathExists)) s!"path escape rejected: {cmd}"
  let (_, pe) ← send "patch ../escape.txt \"secret\" \"pwned\"" false
  chk r (failOf pe && (← IO.FS.readFile (outerAbs / "escape.txt")) == "secret\n") "patch escape rejected, outside file intact"
  let (_, ex) ← send "exit 0" false
  let rc ← child.wait
  chk r (okOf ex && rc == 0) s!"exit 0 closes session rc={rc}"

def x86Markers : List String :=
  [ "X86_BINS_PRESENT_OK=1", "X86_HELLO=LEANOS_X86_ELF_VERIFIED: 0_C 0_GCC 0_LIBC",
    "X86_ARITH=LEANOS_X86_ARITH_OK", "X86_STAT_MISSING_RC=1", "X86_STAT_OK=1",
    "X86_GREP_OUT=LeanOS proved kernel", "X86_GREP_RC=0/1/2", "X86_GREP_OK=1" ]

def minimalMarkers : List String :=
  [ "[lean-init] LeanOS PID 1 starting", "DAG_GEN1_OK=1", "RO_STORE_ENFORCED=1", "MUTABLE_DIR_OK=1",
    "LEAN_GREP_OUT=LeanOS proved kernel", "LEAN_REPL_OK=1", "SWITCH_GEN2_OK=1",
    "ROLLBACK_GEN1_ZERO_RESIDUE_OK=1", "LEANOS_E2E_PASS" ] ++ x86Markers

def desktopEdges : List (String × String) :=
  [ ("udev", "persist-binds"), ("udev", "dbus"),
    ("persist-binds", "nftables"), ("persist-binds", "sshd"), ("persist-binds", "sandbox-worker"),
    ("nftables", "wireguard-wg0"), ("nftables", "networkmanager"),
    ("dbus", "pipewire"), ("dbus", "networkmanager"), ("dbus", "display-session"),
    ("pipewire", "display-session"), ("networkmanager", "sshd"), ("sshd", "sandbox-worker") ]

def desktopMarkers : List String :=
  [ "[lean-init] LeanOS PID 1 starting", "HOSTNAME_LIVE=martel-desktop", "HOSTNAME_ETC=martel-desktop",
    "HOSTNAME_OK=1", "SPECS_PRESENT_OK=1", "DESKTOP_DAG_GEN1_OK=1", "RO_STORE_ENFORCED=1",
    "MUTABLE_PATHS_OK=1", "PERSIST_ALLOWLIST_OK=1", "DESKTOP_SWITCH_GEN2_OK=1",
    "DESKTOP_ROLLBACK_GEN1_ZERO_RESIDUE_OK=1", "LEANOS_DESKTOP_E2E_PASS" ] ++ x86Markers

def resolveKernelPath : IO (Option String) := do
  if let some k ← IO.getEnv "LEANOS_KERNEL" then
    if !k.isEmpty && (← System.FilePath.pathExists k) then
      return some k
  for cand in ["/boot/vmlinuz", "/boot/vmlinuz-linux", "/boot/bzImage"] do
    if ← System.FilePath.pathExists cand then
      return some cand
  return none

def readyOrder (log : String) : List String :=
  let rows := (lines log).filterMap fun l =>
    if contains l "[lean-init] service " && contains l " READY (" then
      let name := (((l.splitOn "[lean-init] service ").getD 1 "").splitOn " READY").headD ""
      let ord := ((((l.splitOn "order=").getD 1 "").splitOn ")").headD "").toNat?
      ord.map (fun o => (o, name))
    else none
  (rows.toArray.qsort (fun a b => a.1 < b.1)).toList.map (·.2)

def bootVm (r : Fails) (label initrd logPath : String) (markers : List String) (res : Result) : IO String := do
  let log := res.out ++ res.err
  IO.FS.writeFile logPath log
  let miss := markers.filter (fun m => !contains log m)
  chk r (!res.timedOut && miss.isEmpty)
    s!"{label}: {markers.length - miss.length}/{markers.length} markers in {fmtMs res.wallMs} (rc={res.code}, timeout={res.timedOut}, log={logPath}, initrd={initrd})"
  for m in miss do say r s!"    missing marker: {m}"
  for l in lines log do
    if contains l "E2E_PASS" || contains l "GEN_AFTER" || contains l "X86_GREP_RC" || contains l "RO_STORE_ENFORCED" then
      say r s!"    | {l.trimAscii}"
  return log

def gate6 (r : Fails) : IO Unit := do
  let some kernel ← resolveKernelPath
    | do
      chk r false "kernel image not found (set LEANOS_KERNEL=/path/to/bzImage)"
      return
  let qemu := fun (initrd : String) => runTimed "qemu-system-x86_64"
    #["-enable-kvm", "-cpu", "host", "-smp", "2", "-m", "1024M", "-nographic", "-no-reboot",
      "-kernel", kernel, "-initrd", initrd, "-append", "console=ttyS0 quiet panic=1 leanos.e2e=1"]
    30000
  let mini := "build/leanos-initrd.cpio"
  let desk := "build/leanos-desktop-initrd.cpio"
  let mt ← IO.asTask (qemu mini) .dedicated
  let d ← qemu desk
  let m ← IO.ofExcept (← IO.wait mt)
  let _ ← bootVm r "minimal" mini "build/qemu_e2e.log" minimalMarkers m
  let log ← bootVm r "desktop" desk "build/qemu_desktop_e2e.log" desktopMarkers d
  let expected := (lines (← IO.FS.readFile "build/desktop-gen1/services.order")).filterMap fun l =>
    if l.trimAscii.isEmpty then none else some ((l.splitOn "|").headD l)
  let actual := readyOrder log
  say r s!"    expected order: {expected}"
  say r s!"    actual order:   {actual}"
  chk r (actual.length == 10 && actual == expected) s!"desktop: {actual.length} services READY in proved DAG order"
  let pos := fun (n : String) => actual.idxOf n
  let edgeFails := desktopEdges.filter fun (a, b) =>
    !(actual.contains a && actual.contains b && pos a < pos b)
  chk r edgeFails.isEmpty s!"desktop: {desktopEdges.length - edgeFails.length}/{desktopEdges.length} dependency edges respected"

def parGates : List (String × (Fails → IO Unit)) :=
  [ ("1. HARD REPO PURITY (git ls-files + zero comments + zero sorry/admit/native_decide/axiom/unsafe/dbg_trace)", gate1),
    ("2. AXIOM AUDIT (propext, Classical.choice, Quot.sound only)", gate2),
    ("3. NEGATIVE COMPILE-TIME LAW TESTS", gate3),
    ("4. PHASE 3 ZERO-C ELF64 HOST EXECUTION", gate4),
    ("5. PURE-LEAN leash E2E", gate5),
    ("6. HEADLESS KVM QEMU E2E (minimal + desktop)", gate6) ]

def main : IO UInt32 := do
  unless (← System.FilePath.pathExists "lakefile.lean") && (← System.FilePath.isDir "packages") do
    IO.eprintln "leanos-check must run from the repository root"
    return 2
  let t0 ← IO.monoMsNow
  let r0 ← IO.mkRef (#[], 0)
  let g0 ← IO.monoMsNow
  try gate0 r0 catch e => chk r0 false s!"gate raised: {e}"
  let (out0, n0) ← r0.get
  let s0 := ("0. PACKAGE BOUNDARIES (standalone builds + zero cross-package imports + decoupling + strict toolchain)", out0, n0, (← IO.monoMsNow) - g0)
  let rest ← parMap parGates fun (name, g) => do
    let r ← IO.mkRef (#[], 0)
    let gs ← IO.monoMsNow
    try g r catch e => chk r false s!"gate raised: {e}"
    let (out, n) ← r.get
    return (name, out, n, (← IO.monoMsNow) - gs)
  let summary := s0 :: rest
  for (name, out, _, _) in summary do
    IO.println s!"=== {name} ==="
    out.forM IO.println
  IO.println "=== SUMMARY ==="
  for (name, _, n, ms) in summary do
    IO.println s!"  {if n == 0 then "PASS" else "FAIL"} [{fmtMs ms}] {name}{if n == 0 then "" else s!" ({n} failures)"}"
  let failed := summary.filter (·.2.2.1 > 0)
  IO.println s!"total {fmtMs ((← IO.monoMsNow) - t0)}"
  if failed.isEmpty then
    IO.println "ALL 7 LEANOS GATES PASSED"
    return 0
  else
    IO.println s!"LEANOS CHECK FAILED: {failed.length}/7 gates"
    return 1
