import Martel
import Martel.Semantics.Allocation

namespace Martel.SemanticsRun

open Martel.Ir Martel.Semantics

inductive Node where
  | dir
  | file (id : Nat)
  deriving BEq, Inhabited

structure OpenFile where
  number : Nat
  path : String
  node : Option Node
  offset : Nat
  read : Bool
  write : Bool
  append : Bool
  listed : Bool := false
  deriving Inhabited

structure Kernel where
  paths : Array (String × Node) := #[("/", .dir), ("/work", .dir), ("/proc", .dir), ("/proc/self", .dir)]
  contents : Array ByteArray := #[]
  files : Array OpenFile := #[]
  stdin : ByteArray := ByteArray.empty
  stdinAt : Nat := 0
  stdout : ByteArray := ByteArray.empty
  stderr : ByteArray := ByteArray.empty
  clock : Nat := 1000000000
  mapAt : Nat := 0x7f0000000000
  mapped : Nat := 0
  mapLimit : Nat := 0x1000000000
  unsupported : Option Nat := none

def workDir : String := "/work"

def errno (n : Nat) : Word := 0 - n.toUInt64

def readBytes (m : Memory) (a n : Nat) : Option ByteArray :=
  match m.locate a n with
  | some i =>
    let r := arrGetD m.regions i default
    some (n.fold (fun k _ out => out.push (r.byte (a + k))) (ByteArray.emptyWithCapacity n))
  | none => none

def readCString (m : Memory) (a : Nat) : Nat → ByteArray → Option String
  | 0, _ => none
  | n + 1, out =>
    match m.locate a 1 with
    | some i =>
      let b := (arrGetD m.regions i default).byte a
      if b == 0 then String.fromUTF8? out else readCString m (a + 1) n (out.push b)
    | none => none

def leBytes (n : Nat) (w : Nat) : ByteArray :=
  n.fold (fun k _ out => out.push (w >>> (8 * k)).toUInt8) ByteArray.empty

def resolvePath (p : String) : List String :=
  let parts := (if p.startsWith "/" then p else workDir ++ "/" ++ p).splitOn "/"
  (parts.foldl (fun acc c => if c.isEmpty || c == "." then acc else if c == ".." then acc.drop 1 else c :: acc) []).reverse

def joinParts (parts : List String) : String := "/" ++ "/".intercalate parts

def Kernel.lookup (k : Kernel) (path : String) : Option Node := (k.paths.find? (·.1 == path)).map (·.2)

def Kernel.check (k : Kernel) (p : String) : Except Nat (String × Option Node) := do
  if p.isEmpty then throw 2
  let parts := resolvePath p
  if parts.any (·.utf8ByteSize > 255) then throw 36
  for i in [1:parts.length] do
    match k.lookup (joinParts (parts.take i)) with
    | some .dir => pure ()
    | some (.file _) => throw 20
    | none => throw 2
  let path := joinParts parts
  let node := k.lookup path
  if p.endsWith "/" && node matches some (.file _) then throw 20
  pure (path, node)

def statBytes (k : Kernel) (node : Option Node) : ByteArray :=
  let (mode, size) := match node with
    | some .dir => (0o40755, 4096)
    | some (.file id) => (0o100644, (arrGetD k.contents id ByteArray.empty).size)
    | none => (0o10600, 0)
  leBytes 8 1 ++ leBytes 8 1 ++ leBytes 8 1 ++ leBytes 4 mode ++ leBytes 20 0 ++ leBytes 8 size ++ leBytes 88 0

def Kernel.procStatus : ByteArray := "Name:\tmartel\nVmRSS:\t    1000 kB\n".toUTF8

def freeNumber (files : Array OpenFile) (n : Nat) : Nat → Nat
  | 0 => n
  | f + 1 => if files.any (·.number == n) then freeNumber files (n + 1) f else n

def Kernel.open_ (k : Kernel) (path : String) (flags : Nat) : Word × Kernel :=
  let has (bit : Nat) : Bool := flags &&& bit != 0
  let access := flags &&& 3
  let give (k : Kernel) (path : String) (node : Option Node) : Word × Kernel :=
    let number := freeNumber k.files 3 k.files.size
    (number.toUInt64, { k with files := k.files.push { number, path, node, offset := 0, read := access != 1, write := access != 0, append := has 0o2000 } })
  if path == "/proc/self/status" then
    let id := k.contents.size
    give { k with contents := k.contents.push Kernel.procStatus } path (some (.file id))
  else match k.check path with
    | .error e => (errno e, k)
    | .ok (full, some .dir) =>
      if has 0o100 && has 0o200 then (errno 17, k) else if access != 0 || has 0o100 then (errno 21, k) else give k full (some .dir)
    | .ok (full, some (.file id)) =>
      if has 0o100 && has 0o200 then (errno 17, k)
      else if has 0o200000 then (errno 20, k)
      else if has 0o1000 && access != 0 then give { k with contents := aset k.contents id ByteArray.empty } full (some (.file id))
      else give k full (some (.file id))
    | .ok (full, none) =>
      if path.endsWith "/" && has 0o100 then (errno 21, k)
      else if has 0o100 then
        let id := k.contents.size
        give { k with contents := k.contents.push ByteArray.empty, paths := k.paths.push (full, .file id) } full (some (.file id))
      else (errno 2, k)

def writeAt (old new : ByteArray) (at_ : Nat) : ByteArray :=
  let old := if old.size < at_ then old ++ leBytes (at_ - old.size) 0 else old
  old.extract 0 at_ ++ new ++ old.extract (at_ + new.size) old.size

def childrenOf (k : Kernel) (path : String) : List (String × Node) :=
  let pre := if path == "/" then "/" else path ++ "/"
  k.paths.toList.filterMap fun (p, n) =>
    if p.startsWith pre && p != path && !((p.drop pre.length).toString.contains '/') then some ((p.drop pre.length).toString, n) else none

def direntBytes (name : String) (node : Node) : ByteArray :=
  let raw := name.toUTF8
  let len := (19 + raw.size + 1 + 7) / 8 * 8
  leBytes 8 1 ++ leBytes 8 1 ++ leBytes 2 len ++ leBytes 1 (if node == .dir then 4 else 8) ++ raw ++ leBytes (len - 19 - raw.size) 0

def Kernel.modifyFile (k : Kernel) (fd : Nat) (f : OpenFile → OpenFile) : Kernel :=
  { k with files := k.files.map fun x => if x.number == fd then f x else x }

def Kernel.read (k : Kernel) (fd buf n : Nat) : Reply × Kernel :=
  if fd == 0 then
    let got := k.stdin.extract k.stdinAt (k.stdinAt + n)
    (.returned got.size.toUInt64 (if got.isEmpty then [] else [.write buf.toUInt64 got]), { k with stdinAt := k.stdinAt + got.size })
  else match k.files.find? (·.number == fd) with
    | some f =>
      if !f.read then (.returned (errno 9) [], k)
      else match f.node with
        | some (.file id) =>
          let got := (arrGetD k.contents id ByteArray.empty).extract f.offset (f.offset + n)
          (.returned got.size.toUInt64 (if got.isEmpty then [] else [.write buf.toUInt64 got]),
            k.modifyFile fd fun f => { f with offset := f.offset + got.size })
        | _ => (.returned (errno 21) [], k)
    | none => (.returned (errno 9) [], k)

def Kernel.write (k : Kernel) (m : Memory) (fd buf n : Nat) : Reply × Kernel :=
  match (if n == 0 then some ByteArray.empty else readBytes m buf n) with
  | none => (.returned (errno 14) [], k)
  | some bytes =>
    if fd == 1 then (.returned n.toUInt64 [], { k with stdout := k.stdout ++ bytes })
    else if fd == 2 then (.returned n.toUInt64 [], { k with stderr := k.stderr ++ bytes })
    else match k.files.find? (·.number == fd) with
      | some { write := true, node := some (.file id), append, offset, .. } =>
        let old := arrGetD k.contents id ByteArray.empty
        let at_ := if append then old.size else offset
        (.returned n.toUInt64 [], ({ k with contents := aset k.contents id (writeAt old bytes at_) }).modifyFile fd fun f => { f with offset := at_ + n })
      | _ => (.returned (errno 9) [], k)

def Kernel.syscall (k : Kernel) (m : Memory) (number : Nat) (args : Array Word) : Reply × Kernel :=
  let arg (i : Nat) : Nat := (arrGetD args i 0).toNat
  let plain (w : Word) (k : Kernel) : Reply × Kernel := (.returned w [], k)
  let withPath (a : Nat) (f : String → Reply × Kernel) : Reply × Kernel :=
    match readCString m a 5000 ByteArray.empty with
    | some p => f p
    | none => plain (errno 36) k
  match number with
  | 0 => k.read (arg 0) (arg 1) (arg 2)
  | 1 => k.write m (arg 0) (arg 1) (arg 2)
  | 3 =>
    if arg 0 < 3 then plain 0 k
    else if k.files.any (·.number == arg 0) then plain 0 { k with files := k.files.filter (·.number != arg 0) }
    else plain (errno 9) k
  | 4 | 6 => withPath (arg 0) fun p =>
    match k.check p with
    | .ok (_, some node) => (.returned 0 [.write (arrGetD args 1 0) (statBytes k (some node))], k)
    | .ok (_, none) => plain (errno 2) k
    | .error e => plain (errno e) k
  | 5 =>
    if arg 0 < 3 then (.returned 0 [.write (arrGetD args 1 0) (statBytes k none)], k)
    else match k.files.find? (·.number == arg 0) with
      | some f => (.returned 0 [.write (arrGetD args 1 0) (statBytes k f.node)], k)
      | none => plain (errno 9) k
  | 13 | 14 | 28 => plain 0 k
  | 16 => plain (errno 25) k
  | 35 =>
    match m.load (arrGetD args 0 0) 8, m.load (arrGetD args 0 0 + 8) 8 with
    | some s, some ns => plain 0 { k with clock := k.clock + s.toNat * 1000000000 + ns.toNat }
    | _, _ => plain (errno 14) k
  | 79 => (.returned (workDir.utf8ByteSize + 1).toUInt64 [.write (arrGetD args 0 0) (workDir.toUTF8.push 0)], k)
  | 217 =>
    match k.files.find? (·.number == arg 0) with
    | some { node := some .dir, path, listed, .. } =>
      if listed then plain 0 k
      else
        let out := ((".", Node.dir) :: ("..", .dir) :: childrenOf k path).foldl (fun out (n, d) => out ++ direntBytes n d) ByteArray.empty
        (.returned out.size.toUInt64 [.write (arrGetD args 1 0) out], k.modifyFile (arg 0) fun f => { f with listed := true })
    | some _ => plain (errno 20) k
    | none => plain (errno 9) k
  | 228 =>
    let t := k.clock + 60000000
    (.returned 0 [.write (arrGetD args 1 0) (leBytes 8 (t / 1000000000) ++ leBytes 8 (t % 1000000000))], { k with clock := t })
  | 257 => withPath (arg 1) fun p => let (w, k) := k.open_ p (arg 2); plain w k
  | 258 => withPath (arg 1) fun p =>
    match k.check p with
    | .ok (full, none) => plain 0 { k with paths := k.paths.push (full, .dir) }
    | .ok (_, some _) => plain (errno 17) k
    | .error e => plain (errno e) k
  | 263 => withPath (arg 1) fun p =>
    match k.check p with
    | .ok (full, some (.file _)) => plain 0 { k with paths := k.paths.filter (·.1 != full) }
    | .ok (_, some .dir) => plain (errno 21) k
    | .ok (_, none) => plain (errno 2) k
    | .error e => plain (errno e) k
  | 318 =>
    let n := min (arg 1) 256
    (.returned n.toUInt64 (if n == 0 then [] else [.write (arrGetD args 0 0) (n.fold (fun i _ out => out.push (i * 37 + 11).toUInt8) ByteArray.empty)]), k)
  | n => plain (errno 38) { k with unsupported := some n }

def Kernel.answer (k : Kernel) (m : Memory) : Request → Reply × Kernel
  | .syscall number args => k.syscall m number.toNat args
  | .munmap _ bytes => (.returned 0 [], { k with mapped := k.mapped - bytes.toNat })
  | .mmap bytes =>
    let size := pagesFor bytes.toNat * pageBytes
    if size == 0 || k.mapped + size > k.mapLimit then (.refused, k)
    else (.mapped k.mapAt.toUInt64, { k with mapAt := k.mapAt + size + pageBytes, mapped := k.mapped + size })

def isNaN (w : Word) : Bool := w &&& 0x7fffffffffffffff > 0x7ff0000000000000

def floatResult (a b : Word) (f : Float → Float → Float) : Word :=
  if isNaN a then a ||| 0x0008000000000000
  else if isNaN b then b ||| 0x0008000000000000
  else
    let r := f (Float.ofBits a) (Float.ofBits b)
    if r.isNaN then 0xfff8000000000000 else r.toBits

def hostFloat : FloatOps where
  add a b := floatResult a b (· + ·)
  sub a b := floatResult a b (· - ·)
  mul a b := floatResult a b (· * ·)
  div a b := floatResult a b (· / ·)
  less a b := Float.ofBits a < Float.ofBits b
  ofSigned w := w.toInt64.toFloat.toBits

structure Loaded where
  placement : Placement
  launch : Launch
  names : Array String

def pagesOf (bytes : ByteArray) : Array ByteArray :=
  (Array.range (pagesFor bytes.size)).map fun i =>
    let page := bytes.extract (i * pageBytes) ((i + 1) * pageBytes)
    page ++ leBytes (pageBytes - page.size) 0

def stackHigh : Nat := 0x7e0000000000

def loadArgs (args env : List String) (r : Region) : Region × Nat :=
  let place := fun (acc : Region × Nat × List Nat) (s : String) =>
    let (r, a, out) := acc
    let bytes := s.toUTF8.push 0
    let a := a - bytes.size
    (r.storeBytes a bytes.data.toList, a, out ++ [a])
  let (r, a, argv) := args.foldl place (r, stackHigh, [])
  let (r, a, envp) := env.foldl place (r, a, [])
  let words := args.length :: argv ++ [0] ++ envp ++ [0, 0, 0]
  let sp := (a - 8 * words.length) / 16 * 16
  (words.zipIdx.foldl (fun r (w, i) => r.storeWord (sp + 8 * i) w.toUInt64 8) r, sp)

def load (lm : Martel.LeanIr.LoweredModule) (args env : List String) (stackBytes : Nat) : Except String Loaded := do
  let rc := some lm.rtStubsVal
  let (code, _, stats) ← Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 rc lm.rodata lm.bssLen lm.mainStack lm.names
  let kept := lm.order.foldl (fun out i => aset out i true) (arrReplicate lm.funcs.size false)
  let funcs := lm.funcs.mapIdx fun i f => if arrGetD kept i false then f else {}
  let addresses := stats.foldl (fun out s => aset out s.fidx s.start) (arrReplicate funcs.size 0)
  let codeBase := Martel.Elf.codeVaddr lm.bssLen
  let table := stats.foldl (fun (t : HMap Nat Nat) s => t.insert (codeBase + s.start) s.fidx) {}
  let rodataBase := Martel.Elf.rodataVaddr code.size lm.bssLen
  let bssBase := Martel.Elf.bssVaddr code.size lm.rodata.size
  let program : Program := {
    funcs, labels := funcs.map labelTable, rc
    functionAddress := fun f => (codeBase + arrGetD addresses f.toNat 0).toUInt64
    functionAt := fun a => (table.get? a.toNat).map (·.toUInt32)
    rodataBase := rodataBase.toUInt64, bssBase := bssBase.toUInt64, float := hostFloat }
  let stackBytes := pagesFor (if lm.mainStack > 0 then lm.mainStack else stackBytes) * pageBytes
  let stack : Region := ⟨stackHigh - stackBytes, stackBytes, true, arrReplicate (stackBytes / pageBytes) ByteArray.empty⟩
  let (stack, sp) := loadArgs args env stack
  let memory : Memory := {
    regions := #[stack, ⟨bssBase, lm.bssLen, true, arrReplicate (pagesFor lm.bssLen) ByteArray.empty⟩,
      ⟨rodataBase, lm.rodata.size, false, pagesOf lm.rodata⟩]
    stackLow := stackHigh - stackBytes, stackHigh, frames := [(sp, stackHigh)] }
  pure {
    placement := { program, allocations := funcs.map (allocate rc) }
    launch := { memory, main := lm.mainId, args := #[args.length.toUInt64, (sp + 8).toUInt64, (sp + 8 * (args.length + 2)).toUInt64], stackTop := sp }
    names := lm.names }

def mixWord (seed i : Nat) : Word :=
  let x : Word := (seed * 1000003 + i + 1).toUInt64 * 0x9e3779b97f4a7c15
  let x := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  x ^^^ (x >>> 27)

def frameCost (pl : Placement) (f : FnId) : Nat :=
  let a := pl.alloc f
  a.frameBytes + 8 * a.usedCalleeGprs.size + 16

def choiceFor (pl : Placement) (low seed : Nat) : Choice :=
  let costs := (Array.range pl.program.funcs.size).map fun f => frameCost pl f.toUInt32
  let vec (i : Nat) : Vec512 :=
    ⟨mixWord seed i, mixWord seed (i + 40), mixWord seed (i + 80), mixWord seed (i + 120), mixWord seed (i + 160),
     mixWord seed (i + 200), mixWord seed (i + 240), mixWord seed (i + 280)⟩
  { junk := { gpr := .ofFn fun i => mixWord seed (1000 + i.val), vec := .ofFn fun i => vec (2000 + 400 * i.val),
              mask := .ofFn fun i => mixWord seed (20000 + i.val), slot := fun i => mixWord seed (30000 + i) }
    stack := fun top f =>
      let size := (pl.program.stackSize f)
      let cost := max (arrGetD costs f.toNat 0) size
      if top < low + cost + 8192 then none else some ((top - cost) / 16 * 16)
    stale := fun a => (mixWord seed a).toUInt8 }

instance : Inhabited Choice where
  default := { junk := { gpr := .replicate 16 0, vec := .replicate 32 default, mask := .replicate 8 0, slot := fun _ => 0 }
               stack := fun _ _ => none, stale := fun _ => 0 }

inductive Ending where
  | outcome (o : Outcome)
  | impossible
  | unsupported (number : Nat)
  | running

structure RunResult where
  ending : Ending
  kernel : Kernel
  steps : Nat
  place : String := ""

def describe {R : Type} (l : Loaded) (s : State R) : String :=
  let f := s.thread.current.func
  let pc := s.thread.current.pc
  let where_ := s!"fn {f} {arrGetD l.names f.toNat ""} at {pc}: {repr (arrGetD (l.placement.program.func f).insts pc .fence)}"
  s!"{where_}; callers {(s.thread.callers.take 6).map fun c => s!"{c.func} {arrGetD l.names c.func.toNat ""}@{c.pc}"}"

def runWith {R : Type} (l : Loaded) (files : RegFiles R) (choices : Array Choice) (kernel : Kernel) (limit : Nat) :
    RunResult := Id.run do
  let p := l.placement.program
  let nth (i : Nat) : Choice := arrGetD choices (i % choices.size) default
  let mut k := kernel
  let mut s ← match launch p files (nth 0) l.launch with
    | .next s => pure s
    | .halt o => return { ending := .outcome o, kernel := k, steps := 0 }
    | _ => return { ending := .impossible, kernel := k, steps := 0 }
  for i in [0:limit] do
    match step p files (nth i) s with
    | .next t =>
      s := t
    | .halt o => return { ending := .outcome o, kernel := k, steps := i }
    | .impossible => return { ending := .impossible, kernel := k, steps := i }
    | .wait request t =>
      let (reply, k') := k.answer t.memory request
      k := k'
      match k.unsupported with
      | some n => return { ending := .unsupported n, kernel := k, steps := i }
      | none =>
        match resume p files (nth (i + 3)) t request reply with
        | .next t => s := t
        | .halt o => return { ending := .outcome o, kernel := k, steps := i }
        | _ => return { ending := .impossible, kernel := k, steps := i }
  return { ending := .running, kernel := k, steps := limit }

def replay {R : Type} (l : Loaded) (files : RegFiles R) (choices : Array Choice) (kernel : Kernel) (count : Nat) : String := Id.run do
  let p := l.placement.program
  let nth (i : Nat) : Choice := arrGetD choices (i % choices.size) default
  let mut k := kernel
  let .next s0 := launch p files (nth 0) l.launch | return "at launch"
  let mut s := s0
  for i in [0:count] do
    match step p files (nth i) s with
    | .next t => s := t
    | .wait request t =>
      let (reply, k') := k.answer t.memory request
      k := k'
      match resume p files (nth (i + 3)) t request reply with
      | .next t => s := t
      | _ => return describe l t
    | _ => return describe l s
  return describe l s

structure Options where
  lir : String := ""
  allocated : Bool := false
  seed : Nat := 1
  limit : Nat := 2000000000
  mapLimit : Nat := 0x1000000000
  stackBytes : Nat := 8388608
  env : List String := []
  args : List String := []
  hooks : Bool := false
  optimize : Bool := true
  avx512 : Bool := true
  verbose : Bool := false

def parseOptions (o : Options) : List String → Except String Options
  | "--allocated" :: r => parseOptions { o with allocated := true } r
  | "--auto-hooks" :: r => parseOptions { o with hooks := true } r
  | "--no-opt" :: r => parseOptions { o with optimize := false } r
  | "--no-avx512" :: r => parseOptions { o with avx512 := false } r
  | "--verbose" :: r => parseOptions { o with verbose := true } r
  | "--seed" :: n :: r => parseOptions { o with seed := n.toNat?.getD 1 } r
  | "--steps" :: n :: r => parseOptions { o with limit := n.toNat?.getD 0 } r
  | "--memory" :: n :: r => parseOptions { o with mapLimit := n.toNat?.getD 0 } r
  | "--stack" :: n :: r => parseOptions { o with stackBytes := n.toNat?.getD 0 } r
  | "--env" :: e :: r => parseOptions { o with env := o.env ++ [e] } r
  | "--" :: r => .ok { o with args := r }
  | a :: r => if a.startsWith "--" then .error s!"unknown flag {a}" else parseOptions { o with lir := a } r
  | [] => .ok o

def lowerFile (o : Options) : IO (Except String Martel.LeanIr.LoweredModule) := do
  match Martel.Lir.decodeLir (← IO.FS.readBinFile o.lir) with
  | .error e => return .error e
  | .ok m0 =>
    let base : Martel.LeanIr.CompileOpts := { optimize := o.optimize, avx512 := o.avx512 }
    if o.hooks then
      let m := Martel.Build.patchLirExterns m0
      let (shellJobctl, overrides, pins) := Martel.Build.detectAutoHooks m
      return Martel.LeanIr.lowerModule m { base with shellJobctl, overrides, pins }
    else return Martel.LeanIr.lowerModule m0 base

def execute (o : Options) : IO UInt32 := do
  let lm ← match ← lowerFile o with
    | .ok lm => pure lm
    | .error e => IO.eprintln s!"semantics: {e}"; return 121
  let l ← match load lm ("program" :: o.args) o.env o.stackBytes with
    | .ok l => pure l
    | .error e => IO.eprintln s!"semantics: {e}"; return 121
  let choices := (Array.range 8).map fun i => choiceFor l.placement l.launch.memory.stackLow (o.seed * 8 + i)
  let kernel : Kernel := { stdin := ← (← IO.getStdin).readBinToEnd, mapLimit := o.mapLimit }
  let go {R : Type} (files : RegFiles R) : RunResult × (Unit → String) :=
    let r := runWith l files choices kernel o.limit
    (r, fun _ => replay l files choices kernel r.steps)
  let (r, place) := if o.allocated then go (locatedFiles l.placement) else go (virtualFiles l.placement.program)
  (← IO.getStdout).write r.kernel.stdout
  (← IO.getStdout).flush
  (← IO.getStderr).write r.kernel.stderr
  if o.verbose then IO.eprintln s!"semantics: {r.steps} steps"
  match r.ending with
  | .outcome (.returned (some w)) => return w.toUInt8.toUInt32
  | .outcome (.exited s) => return s.toUInt32
  | .outcome (.exhausted .memory) => IO.eprint Martel.Emit.outOfMemoryMessage; return 1
  | .outcome (.exhausted .stack) => IO.eprintln "semantics: stack exhausted"; return 139
  | .outcome (.trapped .divide) => IO.eprintln "semantics: divide trap"; return 136
  | .outcome (.returned none) => IO.eprintln "semantics: main returned no value"; return 122
  | .outcome .replaced => IO.eprintln "semantics: process replaced"; return 122
  | .outcome (.stuck .thread) => IO.eprintln "semantics: unsupported thread"; return 120
  | .outcome (.stuck why) => IO.eprintln s!"semantics: stuck {repr why} {place ()}"; return 123
  | .impossible => IO.eprintln s!"semantics: impossible reply {place ()}"; return 123
  | .unsupported n => IO.eprintln s!"semantics: unsupported system call {n}"; return 120
  | .running => IO.eprintln s!"semantics: still running after {r.steps} steps"; return 124

end Martel.SemanticsRun

def main (args : List String) : IO UInt32 := do
  match Martel.SemanticsRun.parseOptions {} args with
  | .ok o =>
    if o.lir.isEmpty then
      IO.eprintln "usage: martel-semantics <in.lir> [--allocated] [--auto-hooks] [--seed N] [--steps N] [--memory BYTES] [--stack BYTES] [--env K=V] [--verbose] [-- args...]"
      return 2
    Martel.SemanticsRun.execute o
  | .error e =>
    IO.eprintln e
    return 2
