import Martel.Compat
import Martel.LirParse
import Martel.Lower
import Martel.Emit
import Martel.Elf
import Martel.BuildCache
import Martel.BuildGraph
import Martel.BuildCheck
import Martel.Frozen

namespace Martel.Build

open Martel
open Martel.BuildCache
open Martel.BuildGraph
open Martel.BuildCheck
open Martel.Frozen

structure CmdResult where
  rc : UInt32
  out : String
  err : String
  deriving Inhabited

structure LeanEnv where
  shortVersion : String
  libDir : String
  sysroot : String
  deriving Inhabited

structure BuildConfig where
  rootDir : String := "."
  outDir : String := "build/martel"
  cacheDir : String := "build/martel-cache"
  jobs : Option Nat := none
  force : Bool := false
  quiet : Bool := false
  targets : Array String := #[]
  deriving Inhabited

structure ModCompileRes where
  idx : Nat
  modName : String
  filePath : String
  rc : UInt32
  out : String
  err : String
  us : Nat
  deriving Inhabited

structure BinBuildRes where
  name : String
  outPath : String
  skipped : Bool
  exportUs : Nat
  compileUs : Nat
  bytes : Nat
  err : Option String
  deriving Inhabited

@[inline] def elapsedUs (t0 t1 : Nat) : Nat :=
  if t1 ≥ t0 then (t1 - t0) / 1000 else 0

def runCmdCapture (cmd : String) (args : Array String)
    (cwd : Option String := none) (env : Array (String × Option String) := #[]) : IO CmdResult := do
  try
    let child ← IO.Process.spawn {
      cmd := cmd
      args := args
      cwd := cwd.map System.FilePath.mk
      env := env
      stdin := .null
      stdout := .piped
      stderr := .piped
    }
    let errTask ← IO.asTask child.stderr.readToEnd .dedicated
    let out ← child.stdout.readToEnd
    let err ← IO.ofExcept (← IO.wait errTask)
    let rc ← child.wait
    return { rc := rc, out := out, err := err }
  catch e =>
    return { rc := 127, out := "", err := s!"spawn {cmd}: {e}" }

def runCmdInherit (cmd : String) (args : Array String)
    (cwd : Option String := none) (env : Array (String × Option String) := #[]) : IO UInt32 := do
  try
    let child ← IO.Process.spawn {
      cmd := cmd
      args := args
      cwd := cwd.map System.FilePath.mk
      env := env
      stdin := .inherit
      stdout := .inherit
      stderr := .inherit
    }
    child.wait
  catch e =>
    IO.eprintln s!"martel env: spawn {cmd}: {e}"
    return 127

def probeLeanEnv : IO (Except String LeanEnv) := do
  let tVer ← IO.asTask (runCmdCapture "lean" #["--short-version"]) .dedicated
  let tLib ← IO.asTask (runCmdCapture "lean" #["--print-libdir"]) .dedicated
  let tPfx ← IO.asTask (runCmdCapture "lean" #["--print-prefix"]) .dedicated
  let rVer ← IO.ofExcept (← IO.wait tVer)
  let rLib ← IO.ofExcept (← IO.wait tLib)
  let rPfx ← IO.ofExcept (← IO.wait tPfx)
  if rVer.rc != 0 then
    return .error s!"failed to run lean --short-version (rc={rVer.rc}): {rVer.err}"
  if rLib.rc != 0 then
    return .error s!"failed to run lean --print-libdir (rc={rLib.rc}): {rLib.err}"
  if rPfx.rc != 0 then
    return .error s!"failed to run lean --print-prefix (rc={rPfx.rc}): {rPfx.err}"
  return .ok {
    shortVersion := rVer.out.trimAscii.toString
    libDir := rLib.out.trimAscii.toString
    sysroot := rPfx.out.trimAscii.toString
  }

def detectCpuCount : IO Nat := do
  try
    let txt ← IO.FS.readFile "/proc/cpuinfo"
    let mut n : Nat := 0
    for line in txt.splitOn "\n" do
      if strStartsWith line "processor" then
        n := n + 1
    if n == 0 then return 8
    else if n > 64 then return 64
    else return n
  catch _ =>
    return 8

def resolveAbsPath (p : String) : IO String := do
  if strStartsWith p "/" then
    return p
  else
    let cwd ← IO.currentDir
    let base := cwd.toString
    if p == "." || strIsEmpty p then return base
    else return joinPath base p

def makeLeanPath (absLibDir : String) (leanEnv : LeanEnv) : String :=
  absLibDir ++ ":" ++ leanEnv.libDir

def compileOneModule (m : ModInfo) (idx : Nat) (oleanPath : String)
    (leanPath : String) (sysroot : String) (leanThreads : Nat) : IO ModCompileRes := do
  let t0 ← IO.monoNanosNow
  ensureParentDir oleanPath
  let mut args : Array String := #["-R", m.pkgDir, "-j", toString leanThreads, "-o", oleanPath]
  args := args ++ strictLeanFlagArgs
  args := args.push m.filePath
  let env : Array (String × Option String) := #[
    ("LEAN_PATH", some leanPath),
    ("LEAN_SYSROOT", some sysroot)
  ]
  let res ← runCmdCapture "lean" args none env
  let t1 ← IO.monoNanosNow
  return {
    idx := idx
    modName := m.name
    filePath := m.filePath
    rc := res.rc
    out := res.out
    err := res.err
    us := elapsedUs t0 t1
  }

def computeAllModHashes (dag : ModDag) (leanVersion : String) : Array String := Id.run do
  let n := dag.mods.size
  let mut hashes : Array String := arrReplicate n ""
  for u in dag.topoOrder do
    let m := arrGetD dag.mods u default
    let deps := arrGetD dag.localDeps u #[]
    let mut depPairs : Array (String × String) := Array.mkEmpty deps.size
    for d in deps do
      let dm := arrGetD dag.mods d default
      depPairs := depPairs.push (dm.name, arrGetD hashes d "")
    let h := computeModuleHash leanVersion m.pkgName m.name depPairs m.srcBytes
    hashes := arrSet hashes u h
  return hashes

def popBestReady (ready : Array Nat) (critHeight : Array Nat) : Nat × Array Nat := Id.run do
  let mut bestPos : Nat := 0
  let mut bestVal : Nat := 0
  for i in [0:ready.size] do
    let idx := arrGetD ready i 0
    let w := arrGetD critHeight idx 0
    if i == 0 || w > bestVal then
      bestPos := i
      bestVal := w
  let chosen := arrGetD ready bestPos 0
  let mut next : Array Nat := Array.mkEmpty (ready.size - 1)
  for i in [0:ready.size] do
    if i != bestPos then
      next := next.push (arrGetD ready i 0)
  return (chosen, next)

def drainTasks (active : Array (Nat × Task (Except IO.Error ModCompileRes))) : IO Unit := do
  for (_, task) in active do
    let _ ← IO.wait task

def compileModules (dag : ModDag) (selected : Array Bool) (modHashes : Array String)
    (libDir cacheDir leanPath sysroot : String) (maxJobs : Nat) (force quiet : Bool) :
    IO (Except String (Nat × Nat)) := do
  let n := dag.mods.size
  let mut done : Array Bool := arrReplicate n false
  let mut skipped : Nat := 0
  let mut toBuild : Nat := 0
  for i in [0:n] do
    if arrGetD selected i false then
      let m := arrGetD dag.mods i default
      let oleanPath := joinPath libDir m.oleanRel
      let h := arrGetD modHashes i ""
      let hit ←
        if force then pure false
        else
          match ← readCacheHash (modCachePath cacheDir m.name) with
          | some prev =>
            if prev == h then fileExistsNonEmpty oleanPath
            else pure false
          | none => pure false
      if hit then
        done := arrSet done i true
        skipped := skipped + 1
      else
        toBuild := toBuild + 1
  if toBuild == 0 then
    return .ok (0, skipped)
  let mut remDeps : Array Nat := arrReplicate n 0
  let mut ready : Array Nat := #[]
  for i in [0:n] do
    if arrGetD selected i false && !(arrGetD done i false) then
      let mut cnt : Nat := 0
      for d in arrGetD dag.localDeps i #[] do
        if arrGetD selected d false && !(arrGetD done d false) then
          cnt := cnt + 1
      remDeps := arrSet remDeps i cnt
      if cnt == 0 then
        ready := ready.push i
  let jobs := if maxJobs == 0 then 1 else maxJobs
  let mut active : Array (Nat × Task (Except IO.Error ModCompileRes)) := #[]
  let mut compiled : Nat := 0
  let mut failMsg : Option String := none
  let maxSteps := toBuild * 600000 + 10000
  for _ in [0:maxSteps] do
    if failMsg.isNone then
      for _ in [0:jobs] do
        if active.size < jobs && !ready.isEmpty then
          let inFlight := active.size + ready.size
          let rawThreads := if inFlight == 0 then 1 else jobs / inFlight
          let leanThreads :=
            if rawThreads ≤ 1 then 1
            else if rawThreads > 8 then 8
            else rawThreads
          let (idx, ready') := popBestReady ready dag.critHeight
          ready := ready'
          let m := arrGetD dag.mods idx default
          let oleanPath := joinPath libDir m.oleanRel
          let t ← IO.asTask (compileOneModule m idx oleanPath leanPath sysroot leanThreads) .dedicated
          active := active.push (idx, t)
        else break
    if active.isEmpty then break
    let mut stillRunning : Array (Nat × Task (Except IO.Error ModCompileRes)) := #[]
    let mut finished : Array (Nat × Task (Except IO.Error ModCompileRes)) := #[]
    for item in active do
      let st ← IO.getTaskState item.2
      if st == .finished then
        finished := finished.push item
      else
        stillRunning := stillRunning.push item
    active := stillRunning
    if finished.isEmpty then
      IO.sleep 1
    else
      for (_, task) in finished do
        let res ← IO.ofExcept (← IO.wait task)
        if res.rc != 0 then
          let detail := (res.err ++ res.out).trimAscii.toString
          let msg := s!"lean failed on {res.modName} ({res.filePath}, rc={res.rc}):\n{detail}"
          if failMsg.isNone then
            failMsg := some msg
        else
          let h := arrGetD modHashes res.idx ""
          writeCacheHash (modCachePath cacheDir res.modName) h
          done := arrSet done res.idx true
          compiled := compiled + 1
          unless quiet do
            IO.println s!"  [lean] {res.modName} ({res.us} µs)"
          for v in arrGetD dag.rdeps res.idx #[] do
            if arrGetD selected v false && !(arrGetD done v false) then
              let d := arrGetD remDeps v 0
              if d > 0 then
                let d' := d - 1
                remDeps := arrSet remDeps v d'
                if d' == 0 then
                  ready := ready.push v
    if failMsg.isSome then
      drainTasks active
      break
  match failMsg with
  | some msg => return .error msg
  | none =>
    if compiled != toBuild then
      return .error s!"scheduler incomplete: compiled {compiled}/{toBuild} modules"
    return .ok (compiled, skipped)

def synthesizeByteArrayData (ps : Array Martel.Lir.Param) : Martel.Lir.Decl :=
  let p0 : Martel.Lir.Param := arrGetD ps 0 { var := 1, borrow := true, ty := .object }
  let ba := p0.var
  let base : UInt32 := ba + 10
  let vN := base
  let vArr0 := base + 1
  let vZero := base + 2
  let jp := base + 3
  let vI := base + 4
  let vArr := base + 5
  let vCond := base + 6
  let vByte := base + 7
  let vBox := base + 8
  let vArr1 := base + 9
  let vOne := base + 10
  let vI1 := base + 11
  let falseRet : Martel.Lir.FnBody :=
    let r0 := Martel.Lir.FnBody.ret (.var vArr)
    let r1 := Martel.Lir.FnBody.dec vI 1 true false r0
    let r2 := Martel.Lir.FnBody.dec vN 1 true false r1
    if p0.borrow then r2 else Martel.Lir.FnBody.dec ba 1 true false r2
  let trueBranch : Martel.Lir.FnBody :=
    .vdecl vByte .uint8 (.fap "ByteArray.get!" #[.var ba, .var vI]) (
    .vdecl vBox .object (.box .uint8 vByte) (
    .vdecl vArr1 .object (.fap "Array.push" #[.erased, .var vArr, .var vBox]) (
    .vdecl vOne .object (.litNum 1 0) (
    .vdecl vI1 .object (.fap "Nat.add" #[.var vI, .var vOne]) (
    .dec vI 1 true false (
    .jmp jp #[.var vI1, .var vArr1]))))))
  let jpBody : Martel.Lir.FnBody :=
    .vdecl vCond .uint8 (.fap "Nat.decLt" #[.var vI, .var vN]) (
    .case "Bool" vCond .uint8 #[
      .ctor { name := "Bool.false", cidx := 0, size := 0, usizeCnt := 0, ssize := 0 } falseRet,
      .ctor { name := "Bool.true", cidx := 1, size := 0, usizeCnt := 0, ssize := 0 } trueBranch
    ])
  let body : Martel.Lir.FnBody :=
    .vdecl vN .object (.fap "ByteArray.size" #[.var ba]) (
    .vdecl vArr0 .object (.fap "Array.emptyWithCapacity" #[.erased, .var vN]) (
    .vdecl vZero .object (.litNum 0 0) (
    .jdecl jp #[{ var := vI, borrow := false, ty := .object }, { var := vArr, borrow := false, ty := .object }] jpBody (
    .jmp jp #[.var vZero, .var vArr0]))))
  .fdecl "ByteArray.data" #[p0] .object body

def synthesizeUintComplement (fnName xorName : String) (ty : Martel.Lir.IrType) (mask : UInt64)
    (ps : Array Martel.Lir.Param) : Martel.Lir.Decl :=
  let p0 : Martel.Lir.Param := arrGetD ps 0 { var := 1, borrow := false, ty := ty }
  let vMask := p0.var + 10
  let vRes := p0.var + 11
  let body : Martel.Lir.FnBody :=
    .vdecl vMask ty (.litNum mask 0) (
    .vdecl vRes ty (.fap xorName #[.var p0.var, .var vMask]) (
    .ret (.var vRes)))
  .fdecl fnName #[p0] ty body

mutual
def scanUsizeCtorsAlt (acc : Array (UInt16 × UInt16)) : Martel.Lir.Alt → Array (UInt16 × UInt16)
  | .ctor _ b => scanUsizeCtorsBody acc b
  | .dflt b => scanUsizeCtorsBody acc b
  termination_by a => sizeOf a

def scanUsizeCtorsBody (acc : Array (UInt16 × UInt16)) : Martel.Lir.FnBody → Array (UInt16 × UInt16)
  | .vdecl _ _ e r =>
    let acc1 := match e with
      | .ctor info _ => if info.usizeCnt > 0 then acc.push (info.size, info.ssize) else acc
      | .reuse _ info _ _ => if info.usizeCnt > 0 then acc.push (info.size, info.ssize) else acc
      | _ => acc
    scanUsizeCtorsBody acc1 r
  | .jdecl _ _ v r => scanUsizeCtorsBody (scanUsizeCtorsBody acc v) r
  | .set _ _ _ r | .setTag _ _ r | .uset _ _ _ r | .sset _ _ _ _ _ r
  | .inc _ _ _ _ r | .dec _ _ _ _ r | .del _ r => scanUsizeCtorsBody acc r
  | .case _ _ _ alts => alts.foldl scanUsizeCtorsAlt acc
  | _ => acc
  termination_by b => sizeOf b
end

mutual
def adjustUsizeAlt (sub : UInt16) : Martel.Lir.Alt → Martel.Lir.Alt
  | .ctor info b => .ctor info (adjustUsizeBody sub b)
  | .dflt b => .dflt (adjustUsizeBody sub b)
  termination_by a => sizeOf a

def adjustUsizeBody (sub : UInt16) : Martel.Lir.FnBody → Martel.Lir.FnBody
  | .vdecl v ty e r =>
    let e' := match e with
      | .uproj idx x => .uproj (if idx ≥ sub then (idx.toNat - sub.toNat).toUInt16 else idx) x
      | other => other
    .vdecl v ty e' (adjustUsizeBody sub r)
  | .jdecl jp ps v r => .jdecl jp ps (adjustUsizeBody sub v) (adjustUsizeBody sub r)
  | .set v idx a r => .set v idx a (adjustUsizeBody sub r)
  | .setTag v c r => .setTag v c (adjustUsizeBody sub r)
  | .uset v idx y r => .uset v (if idx ≥ sub then (idx.toNat - sub.toNat).toUInt16 else idx) y (adjustUsizeBody sub r)
  | .sset v n off y ty r => .sset v n off y ty (adjustUsizeBody sub r)
  | .inc v n c p r => .inc v n c p (adjustUsizeBody sub r)
  | .dec v n c p r => .dec v n c p (adjustUsizeBody sub r)
  | .del v r => .del v (adjustUsizeBody sub r)
  | .case tid v ty alts => .case tid v ty (alts.map (adjustUsizeAlt sub))
  | other => other
  termination_by b => sizeOf b
end

def uniqueUsizeScalarObjCount (decls : Array Martel.Lir.Decl) : Option UInt16 := Id.run do
  let mut infos : Array (UInt16 × UInt16) := #[]
  for d in decls do
    match d with
    | .fdecl _ _ _ b => infos := scanUsizeCtorsBody infos b
    | _ => pure ()
  if infos.isEmpty then return none
  let mut objCnt : Option UInt16 := none
  let mut hasScalar : Bool := false
  for (sz, ssz) in infos do
    if ssz > 0 then hasScalar := true
    match objCnt with
    | none => objCnt := some sz
    | some prev => if prev != sz then return none
  match objCnt with
  | some sz => if hasScalar && sz > 0 then some sz else none
  | none => none

def patchLirExterns (m : Martel.Lir.Module) : Martel.Lir.Module := Id.run do
  let mut existing : HSet String := {}
  let mut needExtra : Array Martel.Lir.Decl := #[]
  let mut changed := false
  for d in m.decls do
    existing := existing.insert d.name
  let usizeAdj := uniqueUsizeScalarObjCount m.decls
  let mut newDecls : Array Martel.Lir.Decl := Array.mkEmpty (m.decls.size + 10)
  for d in m.decls do
    match d with
    | .extern "ByteArray.data" ps _ =>
      changed := true
      newDecls := newDecls.push (synthesizeByteArrayData ps)
      needExtra := needExtra ++ #[
        .extern "ByteArray.size" #[{ var := 1, borrow := true, ty := .object }] .object,
        .extern "ByteArray.get!" #[{ var := 1, borrow := true, ty := .object }, { var := 2, borrow := true, ty := .object }] .uint8,
        .extern "Array.emptyWithCapacity" #[{ var := 1, borrow := false, ty := .erased }, { var := 2, borrow := true, ty := .object }] .object,
        .extern "Array.push" #[{ var := 1, borrow := false, ty := .erased }, { var := 2, borrow := false, ty := .object }, { var := 3, borrow := false, ty := .object }] .object,
        .extern "Nat.decLt" #[{ var := 1, borrow := true, ty := .object }, { var := 2, borrow := true, ty := .object }] .uint8,
        .extern "Nat.add" #[{ var := 1, borrow := true, ty := .object }, { var := 2, borrow := true, ty := .object }] .object
      ]
    | .extern "UInt64.complement" ps _ =>
      changed := true
      newDecls := newDecls.push (synthesizeUintComplement "UInt64.complement" "UInt64.xor" .uint64 0xffffffffffffffff ps)
      needExtra := needExtra.push (.extern "UInt64.xor" #[{ var := 1, borrow := false, ty := .uint64 }, { var := 2, borrow := false, ty := .uint64 }] .uint64)
    | .extern "UInt32.complement" ps _ =>
      changed := true
      newDecls := newDecls.push (synthesizeUintComplement "UInt32.complement" "UInt32.xor" .uint32 0xffffffff ps)
      needExtra := needExtra.push (.extern "UInt32.xor" #[{ var := 1, borrow := false, ty := .uint32 }, { var := 2, borrow := false, ty := .uint32 }] .uint32)
    | .extern "UInt16.complement" ps _ =>
      changed := true
      newDecls := newDecls.push (synthesizeUintComplement "UInt16.complement" "UInt16.xor" .uint16 0xffff ps)
      needExtra := needExtra.push (.extern "UInt16.xor" #[{ var := 1, borrow := false, ty := .uint16 }, { var := 2, borrow := false, ty := .uint16 }] .uint16)
    | .extern "UInt8.complement" ps _ =>
      changed := true
      newDecls := newDecls.push (synthesizeUintComplement "UInt8.complement" "UInt8.xor" .uint8 0xff ps)
      needExtra := needExtra.push (.extern "UInt8.xor" #[{ var := 1, borrow := false, ty := .uint8 }, { var := 2, borrow := false, ty := .uint8 }] .uint8)
    | .fdecl fn ps rt b =>
      match usizeAdj with
      | some sub =>
        changed := true
        newDecls := newDecls.push (.fdecl fn ps rt (adjustUsizeBody sub b))
      | none =>
        newDecls := newDecls.push d
    | _ =>
      newDecls := newDecls.push d
  if !changed then return m
  for ext in needExtra do
    unless existing.contains ext.name do
      existing := existing.insert ext.name
      newDecls := newDecls.push ext
  return { m with decls := newDecls }

def detectAutoHooks (m : Martel.Lir.Module) : Bool × Array Martel.LeanIr.NativeOverrideDesc × Array String := Id.run do
  let mut overrides := Martel.LeanIr.defaultNativeOverrides
  let mut pins : Array String := #[]
  let mut shellJobctl : Bool := false
  for d in m.decls do
    let n := d.name
    if strEndsWith n ".Tty.nativeTermCols" then
      match Martel.LeanIr.parseNativeOverride (n ++ "=tty.termCols") with
      | .ok ov => overrides := overrides.push ov
      | .error _ => pure ()
    else if strEndsWith n ".Tty.nativePollWinch" then
      match Martel.LeanIr.parseNativeOverride (n ++ "=tty.pollWinch") with
      | .ok ov => overrides := overrides.push ov
      | .error _ => pure ()
    else if strEndsWith n ".Tty.nativeReadByte" then
      shellJobctl := true
      match Martel.LeanIr.parseNativeOverride (n ++ "=tty.readByte") with
      | .ok ov => overrides := overrides.push ov
      | .error _ => pure ()
    else if strEndsWith n ".Eval.evalExternalState" then
      pins := pins.push n
  return (shellJobctl, overrides, pins)

def compileLirAuto (lirPath outPath : String) (entry : Option String := none) : IO (Except String Nat) := do
  let bytes ← IO.FS.readBinFile lirPath
  match Martel.Lir.decodeLir bytes with
  | .error e => return .error s!"decode {lirPath}: {e}"
  | .ok m0 =>
    let m := patchLirExterns m0
    let (shellJobctl, overrides, pins) := detectAutoHooks m
    let opts : Martel.LeanIr.CompileOpts := {
      entry := entry
      optimize := true
      avx512 := true
      shellJobctl := shellJobctl
      overrides := overrides
      pins := pins
    }
    match Martel.LeanIr.lowerModule m opts with
    | .error e => return .error s!"lower {lirPath}: {e}"
    | .ok lm =>
      match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
      | .error e => return .error s!"emit {lirPath}: {e}"
      | .ok (code, entryOff, _) =>
        ensureParentDir outPath
        try IO.FS.removeFile outPath catch _ => pure ()
        Martel.Elf.writeElf64 outPath code entryOff lm.rodata lm.bssLen
        let md ← (System.FilePath.mk outPath).metadata
        return .ok md.byteSize.toNat

def exportLirWith (exporterCmd : String) (exporterPrefixArgs : Array String)
    (target : TargetSpec) (lirPath leanPath sysroot : String) : IO (Except String Nat) := do
  let t0 ← IO.monoNanosNow
  ensureParentDir lirPath
  let mut args := exporterPrefixArgs
  for em in target.entryMods do
    args := args.push "--module"
    args := args.push em
  args := args.push "--entry"
  args := args.push target.entryFn
  if target.withInits then
    args := args.push "--with-inits"
  args := args.push "-o"
  args := args.push lirPath
  let env : Array (String × Option String) := #[
    ("LEAN_PATH", some leanPath),
    ("LEAN_SYSROOT", some sysroot)
  ]
  let res ← runCmdCapture exporterCmd args none env
  let t1 ← IO.monoNanosNow
  if res.rc != 0 then
    return .error s!"export {target.name} failed (rc={res.rc}): {(res.err ++ res.out).trimAscii}"
  return .ok (elapsedUs t0 t1)

def findBootstrapExporter (rootDir binDir : String) : IO (String × Array String) := do
  let ownBin := joinPath binDir "martel-ir-export"
  if ← fileExistsNonEmpty ownBin then
    return (ownBin, #[])
  match ← IO.getEnv "MARTEL_IR_EXPORT" with
  | some p =>
    if ← fileExistsNonEmpty p then
      return (p, #[])
  | none => pure ()
  let appP ← IO.appPath
  let appDir := (parentDirOf appP.toString).getD "."
  let siblingBin := joinPath appDir "martel-ir-export"
  if ← fileExistsNonEmpty siblingBin then
    return (siblingBin, #[])
  let scriptPath := joinPath rootDir "packages/martel/MartelExport/IrExport.lean"
  if ← fileExistsNonEmpty scriptPath then
    return ("lean", #["--run", scriptPath])
  let localScript := joinPath rootDir "MartelExport/IrExport.lean"
  return ("lean", #["--run", localScript])

def rootHashPairs (dag : ModDag) (modHashes : Array String) (entryMods : Array String) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := Array.mkEmpty entryMods.size
  for em in entryMods do
    match dag.modIndex.get? em with
    | some idx => out := out.push (em, arrGetD modHashes idx "")
    | none => out := out.push (em, "")
  return out

def compilerContentHash (dag : ModDag) (modHashes : Array String) (leanVersion : String) : String :=
  match dag.modIndex.get? "Martel.Main" with
  | some idx => arrGetD modHashes idx leanVersion
  | none => leanVersion

def exporterContentHash (dag : ModDag) (modHashes : Array String) (leanVersion : String) : String :=
  let h1 := match dag.modIndex.get? "MartelKernel" with
    | some idx => arrGetD modHashes idx ""
    | none => ""
  let h2 := match dag.modIndex.get? "MartelExport.IrExport" with
    | some idx => arrGetD modHashes idx ""
    | none => ""
  sha256Str s!"{leanVersion}|{h1}|{h2}"

def compileLirViaSubproc (martelBin lirPath outPath entryFn : String) : IO (Except String Nat) := do
  ensureParentDir outPath
  let args : Array String := #["lean-build", "--auto-hooks", lirPath, "-o", outPath, "--entry", entryFn]
  let res ← runCmdCapture martelBin args
  if res.rc != 0 then
    return .error s!"martel lean-build {lirPath} failed (rc={res.rc}): {(res.err ++ res.out).trimAscii}"
  let md ← (System.FilePath.mk outPath).metadata
  return .ok md.byteSize.toNat

def buildSingleBinary (target : TargetSpec) (dag : ModDag) (modHashes : Array String)
    (martelBin exporterCmd : String) (exporterPrefixArgs : Array String) (exporterHash compilerHash : String)
    (genDir binDir cacheDir leanPath sysroot : String) (force useSubproc : Bool) : IO BinBuildRes := do
  let outPath := joinPath binDir target.name
  let lirPath := joinPath genDir (target.name ++ ".lir")
  let rp := rootHashPairs dag modHashes target.entryMods
  let lirHash := computeLirHash target.name exporterHash rp target.withInits
  let binHash := computeBinHash target.name compilerHash lirHash
  let binHit ←
    if force then pure false
    else
      match ← readCacheHash (binCachePath cacheDir target.name) with
      | some prev =>
        if prev == binHash then fileExistsNonEmpty outPath
        else pure false
      | none => pure false
  if binHit then
    let md ← (System.FilePath.mk outPath).metadata
    return { name := target.name, outPath := outPath, skipped := true, exportUs := 0, compileUs := 0, bytes := md.byteSize.toNat, err := none }
  let lirHit ←
    if force then pure false
    else
      match ← readCacheHash (lirCachePath cacheDir target.name) with
      | some prev =>
        if prev == lirHash then fileExistsNonEmpty lirPath
        else pure false
      | none => pure false
  let mut expUs : Nat := 0
  if !lirHit then
    match ← exportLirWith exporterCmd exporterPrefixArgs target lirPath leanPath sysroot with
    | .error e =>
      return { name := target.name, outPath := outPath, skipped := false, exportUs := 0, compileUs := 0, bytes := 0, err := some e }
    | .ok us =>
      expUs := us
      writeCacheHash (lirCachePath cacheDir target.name) lirHash
  let tc0 ← IO.monoNanosNow
  let compRes ←
    if useSubproc then compileLirViaSubproc martelBin lirPath outPath target.entryFn
    else compileLirAuto lirPath outPath (some target.entryFn)
  match compRes with
  | .error e =>
    return { name := target.name, outPath := outPath, skipped := false, exportUs := expUs, compileUs := 0, bytes := 0, err := some e }
  | .ok sz =>
    let tc1 ← IO.monoNanosNow
    writeCacheHash (binCachePath cacheDir target.name) binHash
    return { name := target.name, outPath := outPath, skipped := false, exportUs := expUs, compileUs := elapsedUs tc0 tc1, bytes := sz, err := none }

def resolveRequest (ws : Workspace) (dag : ModDag) (reqTargets : Array String) :
    Except String (Array Bool × Array TargetSpec) := Id.run do
  let n := dag.mods.size
  if reqTargets.isEmpty then
    let defBins := ws.targets.filter (·.isDefault)
    let mut rootIdxs : Array Nat := #[]
    for t in defBins do
      for em in t.entryMods do
        match dag.modIndex.get? em with
        | some idx => rootIdxs := rootIdxs.push idx
        | none => pure ()
    let sel := if rootIdxs.isEmpty then arrReplicate n true else transitiveClosure dag rootIdxs
    return .ok (sel, defBins)
  let mut rootIdxs : Array Nat := #[]
  let mut bins : Array TargetSpec := #[]
  let mut seenBins : HSet String := {}
  let mut selectAll := false
  for req in reqTargets do
    if req == "all" then
      selectAll := true
      for t in ws.targets do
        if t.isDefault then
          unless seenBins.contains t.name do
            seenBins := seenBins.insert t.name
            bins := bins.push t
    else
      let mut matched := false
      for t in ws.targets do
        if t.name == req then
          matched := true
          unless seenBins.contains t.name do
            seenBins := seenBins.insert t.name
            bins := bins.push t
          for em in t.entryMods do
            match dag.modIndex.get? em with
            | some idx => rootIdxs := rootIdxs.push idx
            | none => pure ()
      if !matched then
        for pkg in ws.pkgs do
          if pkg.name == req then
            matched := true
            for i in [0:n] do
              if (arrGetD dag.mods i default).pkgName == pkg.name then
                rootIdxs := rootIdxs.push i
            for t in ws.targets do
              if t.pkgName == pkg.name && t.isDefault then
                unless seenBins.contains t.name do
                  seenBins := seenBins.insert t.name
                  bins := bins.push t
      if !matched then
        match dag.modIndex.get? req with
        | some idx =>
          matched := true
          rootIdxs := rootIdxs.push idx
        | none => pure ()
      unless matched do
        let avail := ws.targets.map (·.name)
        return .error s!"unknown build target '{req}' (available targets: {String.intercalate ", " avail.toList}, all)"
  if !bins.isEmpty then
    for t in ws.targets do
      if t.name == "martel-ir-export" then
        for em in t.entryMods do
          match dag.modIndex.get? em with
          | some idx => rootIdxs := rootIdxs.push idx
          | none => pure ()
  let sel := if selectAll then arrReplicate n true else transitiveClosure dag rootIdxs
  return .ok (sel, bins)

def parseBuildConfig (cur : BuildConfig) : List String → Except String BuildConfig
  | [] => .ok cur
  | "-j" :: n :: rest =>
    match n.toNat? with
    | some k => parseBuildConfig { cur with jobs := some k } rest
    | none => .error s!"invalid -j value: {n}"
  | "--jobs" :: n :: rest =>
    match n.toNat? with
    | some k => parseBuildConfig { cur with jobs := some k } rest
    | none => .error s!"invalid --jobs value: {n}"
  | "--root" :: d :: rest => parseBuildConfig { cur with rootDir := d } rest
  | "--out" :: d :: rest => parseBuildConfig { cur with outDir := d } rest
  | "--cache" :: d :: rest => parseBuildConfig { cur with cacheDir := d } rest
  | "--force" :: rest => parseBuildConfig { cur with force := true } rest
  | "-q" :: rest => parseBuildConfig { cur with quiet := true } rest
  | "--quiet" :: rest => parseBuildConfig { cur with quiet := true } rest
  | arg :: rest =>
    if strStartsWith arg "-" then .error s!"unknown build flag: {arg}"
    else parseBuildConfig { cur with targets := cur.targets.push arg } rest

def runBuildWithConfig (cfg : BuildConfig) : IO UInt32 := do
  let tStart ← IO.monoNanosNow
  let envTask ← IO.asTask probeLeanEnv .dedicated
  let ws ← match ← discoverWorkspace cfg.rootDir with
    | .ok w => pure w
    | .error e =>
      IO.eprintln s!"martel build: {e}"
      return 1
  let leanEnv ← match ← IO.ofExcept (← IO.wait envTask) with
    | .ok e => pure e
    | .error e =>
      IO.eprintln s!"martel build: {e}"
      return 1
  let bErrs ← checkBoundaries ws leanEnv.shortVersion
  if !bErrs.isEmpty then
    for e in bErrs do
      IO.eprintln s!"martel build: {e}"
    return 1
  let dag ← match buildDag ws with
    | .ok d => pure d
    | .error e =>
      IO.eprintln s!"martel build: {e}"
      return 1
  let (selected, bins) ← match resolveRequest ws dag cfg.targets with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"martel build: {e}"
      return 1
  let libDir := joinPath cfg.outDir "lib"
  let genDir := joinPath cfg.outDir "gen"
  let binDir := joinPath cfg.outDir "bin"
  ensureDir libDir
  ensureDir genDir
  ensureDir binDir
  let absLibDir ← resolveAbsPath libDir
  let leanPath := makeLeanPath absLibDir leanEnv
  let maxJobs ← match cfg.jobs with
    | some j => pure (if j == 0 then 1 else j)
    | none => detectCpuCount
  let modHashes := computeAllModHashes dag leanEnv.shortVersion
  let tComp0 ← IO.monoNanosNow
  let (compiled, skipped) ← match ← compileModules dag selected modHashes libDir cfg.cacheDir leanPath leanEnv.sysroot maxJobs cfg.force cfg.quiet with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"martel build: {e}"
      return 1
  let tComp1 ← IO.monoNanosNow
  let mut binBuilt : Nat := 0
  let mut binSkipped : Nat := 0
  let tLink0 ← IO.monoNanosNow
  if !bins.isEmpty then
    let appP ← IO.appPath
    let martelBin := appP.toString
    let compilerHash := compilerContentHash dag modHashes leanEnv.shortVersion
    let expContentHash := exporterContentHash dag modHashes leanEnv.shortVersion
    let exporterTarget? := ws.targets.find? (fun t => t.name == "martel-ir-export")
    let exporterBinPath := joinPath binDir "martel-ir-export"
    let wantExporterInBins := bins.any (fun t => t.name == "martel-ir-export")
    match exporterTarget? with
    | some expTarget =>
      let needBuildExporter ←
        if wantExporterInBins then pure true
        else pure !(← fileExistsNonEmpty exporterBinPath)
      if needBuildExporter then
        let (bootCmd, bootArgs) ← findBootstrapExporter cfg.rootDir binDir
        let r ← buildSingleBinary expTarget dag modHashes martelBin bootCmd bootArgs expContentHash compilerHash genDir binDir cfg.cacheDir leanPath leanEnv.sysroot cfg.force true
        match r.err with
        | some e =>
          IO.eprintln s!"martel build: {e}"
          return 1
        | none =>
          if wantExporterInBins then
            if r.skipped then binSkipped := binSkipped + 1
            else
              binBuilt := binBuilt + 1
              unless cfg.quiet do
                IO.println s!"  [elf64] {r.name} -> {r.outPath} ({r.bytes} B, export={r.exportUs} µs, codegen={r.compileUs} µs)"
    | none => pure ()
    let otherBins := bins.filter (fun t => t.name != "martel-ir-export")
    if !otherBins.isEmpty then
      let (expCmd, expArgs) ←
        if ← fileExistsNonEmpty exporterBinPath then
          pure (exporterBinPath, #[])
        else
          findBootstrapExporter cfg.rootDir binDir
      let tasks ← otherBins.mapM fun t =>
        IO.asTask (buildSingleBinary t dag modHashes martelBin expCmd expArgs expContentHash compilerHash genDir binDir cfg.cacheDir leanPath leanEnv.sysroot cfg.force true) .dedicated
      let mut linkErr : Option String := none
      for task in tasks do
        let r ← IO.ofExcept (← IO.wait task)
        match r.err with
        | some e =>
          if linkErr.isNone then linkErr := some e
        | none =>
          if r.skipped then binSkipped := binSkipped + 1
          else
            binBuilt := binBuilt + 1
            unless cfg.quiet do
              IO.println s!"  [elf64] {r.name} -> {r.outPath} ({r.bytes} B, export={r.exportUs} µs, codegen={r.compileUs} µs)"
      match linkErr with
      | some e =>
        IO.eprintln s!"martel build: {e}"
        return 1
      | none => pure ()
  let tEnd ← IO.monoNanosNow
  unless cfg.quiet do
    IO.println s!"martel build ok: mods={compiled} compiled, {skipped} cached ({elapsedUs tComp0 tComp1} µs); bins={binBuilt} built, {binSkipped} cached ({elapsedUs tLink0 tEnd} µs); total={elapsedUs tStart tEnd} µs"
  return 0

def runBuild (args : List String) : IO UInt32 := do
  match parseBuildConfig {} args with
  | .error e =>
    IO.eprintln s!"martel build: {e}"
    return 1
  | .ok cfg => runBuildWithConfig cfg

def parseEnvArgs (rootDir : String) (printPathOnly : Bool) : List String → Except String (String × Bool × List String)
  | [] => .ok (rootDir, printPathOnly, [])
  | "--root" :: d :: rest => parseEnvArgs d printPathOnly rest
  | "--print-path" :: rest => parseEnvArgs rootDir true rest
  | "--" :: cmdArgs => .ok (rootDir, printPathOnly, cmdArgs)
  | cmd :: rest =>
    if strStartsWith cmd "-" then .error s!"unknown env flag: {cmd}"
    else .ok (rootDir, printPathOnly, cmd :: rest)

def runEnv (args : List String) : IO UInt32 := do
  match parseEnvArgs "." false args with
  | .error e =>
    IO.eprintln s!"martel env: {e}"
    return 1
  | .ok (rootDir, printPathOnly, cmdArgs) =>
    let leanEnv ← match ← probeLeanEnv with
      | .ok e => pure e
      | .error e =>
        IO.eprintln s!"martel env: {e}"
        return 1
    let libDir := joinPath (joinPath rootDir "build/martel") "lib"
    let absLibDir ← resolveAbsPath libDir
    let leanPath := makeLeanPath absLibDir leanEnv
    match cmdArgs with
    | [] =>
      if printPathOnly then
        IO.println leanPath
      else
        IO.println s!"LEAN_PATH={leanPath}"
      return 0
    | cmd :: rest =>
      let env : Array (String × Option String) := #[
        ("LEAN_PATH", some leanPath),
        ("LEAN_SYSROOT", some leanEnv.sysroot)
      ]
      runCmdInherit cmd rest.toArray none env

def inventoryWorkspaceFiles (rootDir : String) : IO (Except String (Array String)) := do
  let res ← runCmdCapture "git" #["ls-files", "-z", "--cached", "--others", "--exclude-standard"] (some rootDir)
  if res.rc == 0 then
    let parts := (res.out.splitOn "\x00").filter (fun s => !strIsEmpty s)
    let mut present : Array String := #[]
    for f in parts do
      if ← isFilePath (joinPath rootDir f) then
        present := present.push f
    return .ok present
  else
    let ws ← match ← discoverWorkspace rootDir with
      | .ok w => pure w
      | .error e => return .error e
    return .ok (ws.mods.map (·.filePath))

def promiseSpecs (ws : Workspace) : Array (String × String) :=
  ws.pkgs.filterMap fun pkg =>
    let mains := (ws.targets.filter (·.pkgName == pkg.name)).map (fun t => String.intercalate "+" t.entryMods.toList)
    if mains.isEmpty then none
    else some (pkg.dir, String.intercalate ";"
      [pkg.name, ".", String.intercalate "," pkg.roots.toList, String.intercalate "," mains.toList])

theorem promiseSpecs_skips_no_program (ws : Workspace) (pkg : PkgInfo) (t : TargetSpec)
    (hp : pkg ∈ ws.pkgs) (ht : t ∈ ws.targets) (h : t.pkgName = pkg.name) :
    ∃ spec, (pkg.dir, spec) ∈ promiseSpecs ws := by
  have ne : ((ws.targets.filter (·.pkgName == pkg.name)).map
      (fun t => String.intercalate "+" t.entryMods.toList)).isEmpty = false := by
    exact Array.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, Array.mem_map_of_mem (Array.mem_filter.mpr ⟨ht, by simp [h]⟩)⟩
  exact ⟨_, Array.mem_filterMap.mpr ⟨pkg, hp, by simp only [ne]; rfl⟩⟩

def runCheck (args : List String) : IO UInt32 := do
  let cfg ← match parseBuildConfig {} args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"martel check: {e}"
      return 1
  let tStart ← IO.monoNanosNow
  let mut failures : Nat := 0
  let leanEnv ← match ← probeLeanEnv with
    | .ok e => pure e
    | .error e =>
      IO.eprintln s!"FAIL lean toolchain probe: {e}"
      return 1
  let ws ← match ← discoverWorkspace cfg.rootDir with
    | .ok w => pure w
    | .error e =>
      IO.eprintln s!"FAIL workspace discovery: {e}"
      return 1
  let t1a ← IO.monoNanosNow
  let selfErrs := runInternalSelfTests
  let t1b ← IO.monoNanosNow
  if selfErrs.isEmpty then
    IO.println s!"  ok   internal self-tests (sha256, import parser, DAG cycle, lexer) [{elapsedUs t1a t1b} µs]"
  else
    failures := failures + 1
    IO.println s!"  FAIL internal self-tests [{elapsedUs t1a t1b} µs]"
    for e in selfErrs do IO.eprintln s!"    {e}"
  let t2a ← IO.monoNanosNow
  let bErrs ← checkBoundaries ws leanEnv.shortVersion
  let dErrs := checkDecoupling ws
  let t2b ← IO.monoNanosNow
  if bErrs.isEmpty && dErrs.isEmpty then
    IO.println s!"  ok   package boundaries + toolchain + decoupling ({ws.pkgs.size} pkgs, {ws.mods.size} mods) [{elapsedUs t2a t2b} µs]"
  else
    failures := failures + 1
    IO.println s!"  FAIL package boundaries + decoupling [{elapsedUs t2a t2b} µs]"
    for e in bErrs do IO.eprintln s!"    {e}"
    for e in dErrs do IO.eprintln s!"    {e}"
  let t3a ← IO.monoNanosNow
  match ← inventoryWorkspaceFiles cfg.rootDir with
  | .error e =>
    failures := failures + 1
    IO.eprintln s!"  FAIL file inventory: {e}"
  | .ok files =>
    let (pErrs, badFiles, nComments, nBanned, nPartial) ← checkPurityOnFiles cfg.rootDir files
    let t3b ← IO.monoNanosNow
    if pErrs.isEmpty then
      IO.println s!"  ok   workspace purity ({files.size} files, 0 forbidden, 0 comments, 0 banned, 0 partial) [{elapsedUs t3a t3b} µs]"
    else
      failures := failures + 1
      IO.println s!"  FAIL workspace purity (forbidden={badFiles} comments={nComments} banned={nBanned} partial={nPartial}) [{elapsedUs t3a t3b} µs]"
      for e in pErrs do IO.eprintln s!"    {e}"
  let frozenPkg := ws.pkgs.find? (·.name == "martel")
  if let some pkg := frozenPkg then
    let tfa ← IO.monoNanosNow
    let fErrs ← checkFrozenFiles pkg.dir
    let tfb ← IO.monoNanosNow
    if fErrs.isEmpty then
      IO.println s!"  ok   frozen theorem files ({frozenFiles.size} files match their sha256) [{elapsedUs tfa tfb} µs]"
    else
      failures := failures + 1
      IO.println s!"  FAIL frozen theorem files ({fErrs.size} changed) [{elapsedUs tfa tfb} µs]"
      for e in fErrs do IO.eprintln s!"    {e}"
  if failures > 0 then
    let tEnd ← IO.monoNanosNow
    IO.eprintln s!"MARTEL CHECK FAILED ({failures} gate(s), {elapsedUs tStart tEnd} µs)"
    return 1
  let t4a ← IO.monoNanosNow
  let buildRc ← runBuildWithConfig { cfg with targets := if cfg.targets.isEmpty then #["all"] else cfg.targets, quiet := true }
  let t4b ← IO.monoNanosNow
  if buildRc == 0 then
    IO.println s!"  ok   build all workspace modules & native ELF64 targets (zero lake) [{elapsedUs t4a t4b} µs]"
  else
    failures := failures + 1
    IO.println s!"  FAIL build all workspace targets (rc={buildRc}) [{elapsedUs t4a t4b} µs]"
    let tEnd ← IO.monoNanosNow
    IO.eprintln s!"MARTEL CHECK FAILED ({failures} gate(s), {elapsedUs tStart tEnd} µs)"
    return 1
  let absLibDir ← resolveAbsPath (joinPath cfg.outDir "lib")
  let leanPath := makeLeanPath absLibDir leanEnv
  let env : Array (String × Option String) := #[
    ("LEAN_PATH", some leanPath),
    ("LEAN_SYSROOT", some leanEnv.sysroot)
  ]
  let tpa ← IO.monoNanosNow
  let promiseTasks ←
    if let some pkg := frozenPkg then
      let promiseScript ← resolveAbsPath (joinPath pkg.dir "scripts/Promises.lean")
      (promiseSpecs ws).mapM fun (dir, spec) =>
        IO.asTask (runCmdCapture "lean" #[promiseScript] (some dir) (env.push ("PROMISES", some spec))) .dedicated
    else pure #[]
  if let some pkg := frozenPkg then
    let tca ← IO.monoNanosNow
    let res ← runCmdCapture "lean" #["scripts/FrozenClosure.lean"] (some pkg.dir) env
    let tcb ← IO.monoNanosNow
    if res.rc == 0 && strContains res.out closureOk then
      IO.println s!"  ok   {(res.out.splitOn "\n").headD closureOk} [{elapsedUs tca tcb} µs]"
    else
      failures := failures + 1
      IO.println s!"  FAIL frozen closure (rc={res.rc}) [{elapsedUs tca tcb} µs]"
      IO.eprintln (res.out ++ res.err)
  if !promiseTasks.isEmpty then
    let mut bad : Nat := 0
    let mut lines : Array String := #[]
    for task in promiseTasks do
      let res ← IO.ofExcept (← IO.wait task)
      lines := lines ++ ((res.out ++ res.err).splitOn "\n").toArray.filter (!strIsEmpty ·)
      if res.rc != 0 then bad := bad + 1
    let tpb ← IO.monoNanosNow
    if bad == 0 then
      IO.println s!"  ok   promises on every reached definition ({promiseTasks.size} packages) [{elapsedUs tpa tpb} µs]"
    else
      failures := failures + 1
      IO.println s!"  FAIL promises ({bad} packages) [{elapsedUs tpa tpb} µs]"
    for l in lines do IO.println s!"    {l}"
  let t5a ← IO.monoNanosNow
  let axTasks ← ws.axiomScripts.mapM fun (pkgDir, relScript) =>
    IO.asTask (runCmdCapture "lean" #[relScript] (some pkgDir) env) .dedicated
  let mut axTotal : Nat := 0
  let mut axFail : Nat := 0
  for i in [0:ws.axiomScripts.size] do
    let (pkgDir, relScript) := arrGetD ws.axiomScripts i ("", "")
    let task := arrGetD axTasks i (Task.pure (.ok default))
    let res ← IO.ofExcept (← IO.wait task)
    let txt := res.out ++ res.err
    let (ok, decls, used, bad) := checkAxiomOutput res.rc txt
    axTotal := axTotal + decls
    unless ok do
      axFail := axFail + 1
      IO.eprintln s!"    axiom FAIL {pkgDir}/{relScript}: rc={res.rc} decls={decls} used={used.toList} bad={bad.toList}"
  let t5b ← IO.monoNanosNow
  if axFail == 0 && (ws.axiomScripts.isEmpty || axTotal > 0) then
    IO.println s!"  ok   axiom audits ({ws.axiomScripts.size} scripts, {axTotal} decls, standard axioms only) [{elapsedUs t5a t5b} µs]"
  else
    failures := failures + 1
    IO.println s!"  FAIL axiom audits ({axFail} script failures) [{elapsedUs t5a t5b} µs]"
  let t6a ← IO.monoNanosNow
  let negTasks ← ws.negativeTests.mapM fun (pkgDir, relTest) =>
    IO.asTask (runCmdCapture "lean" #[relTest] (some pkgDir) env) .dedicated
  let mut negFail : Nat := 0
  for i in [0:ws.negativeTests.size] do
    let (pkgDir, relTest) := arrGetD ws.negativeTests i ("", "")
    let task := arrGetD negTasks i (Task.pure (.ok default))
    let res ← IO.ofExcept (← IO.wait task)
    let txt := res.out ++ res.err
    let ok := res.rc != 0 && strContains txt "`decide` proved that the proposition" && strContains txt "is false"
    unless ok do
      negFail := negFail + 1
      IO.eprintln s!"    negative test FAIL {pkgDir}/{relTest}: rc={res.rc}"
  let t6b ← IO.monoNanosNow
  if negFail == 0 then
    IO.println s!"  ok   negative compile-time law tests ({ws.negativeTests.size} rejected by decide) [{elapsedUs t6a t6b} µs]"
  else
    failures := failures + 1
    IO.println s!"  FAIL negative compile-time law tests ({negFail} failures) [{elapsedUs t6a t6b} µs]"
  let tEnd ← IO.monoNanosNow
  if failures == 0 then
    IO.println s!"MARTEL CHECK PASSED ({elapsedUs tStart tEnd} µs)"
    return 0
  else
    IO.eprintln s!"MARTEL CHECK FAILED ({failures} gate(s), {elapsedUs tStart tEnd} µs)"
    return 1

end Martel.Build
