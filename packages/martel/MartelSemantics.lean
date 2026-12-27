import Martel
import Martel.Semantics.Calls.Runs
import Martel.Semantics.Calls.Words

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
  | 9 =>
    let size := pagesFor (arg 1) * pageBytes
    if arg 0 != 0 || (arg 3 &&& 0x20) == 0 then plain (errno 38) { k with unsupported := some 9 }
    else if size == 0 || k.mapped + size > k.mapLimit then plain (errno 12) k
    else (.returned k.mapAt.toUInt64 [.map k.mapAt.toUInt64 (arg 1) ((arg 2 &&& 2) != 0)],
      { k with mapAt := k.mapAt + size + pageBytes, mapped := k.mapped + size })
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

theorem kept_emitted (funcs : Array IrFunc) (order : Array Nat) :
    (funcs.mapIdx fun i f => if arrGetD (order.foldl (fun out i => aset out i true) (arrReplicate funcs.size false)) i false then f else {}) =
      onlyEmitted funcs order := by
  have step : ∀ (l : List Nat) (kept : Array Bool) (out : Array IrFunc), kept.size = funcs.size → out.size = funcs.size →
      (∀ i, i < funcs.size → arrGetD out i {} = if arrGetD kept i false then arrGetD funcs i {} else {}) →
      (l.foldl (fun out i => arrSet out i (arrGetD funcs i {})) out).size = funcs.size ∧ ∀ i, i < funcs.size →
        arrGetD (l.foldl (fun out i => arrSet out i (arrGetD funcs i {})) out) i {} =
          if arrGetD (l.foldl (fun out i => aset out i true) kept) i false then arrGetD funcs i {} else {} := by
    intro l
    induction l with
    | nil => exact fun _ _ _ size same => ⟨size, same⟩
    | cons j _ ih =>
      intro kept out few size same
      refine ih (aset kept j true) (arrSet out j (arrGetD funcs j {})) (by unfold aset; split <;> simp [few]) (by unfold arrSet; split <;> simp [size]) fun i hi => ?_
      have put : ∀ {α : Type} (xs : Array α) (x d : α), arrGetD (aset xs j x) i d = if j = i ∧ j < xs.size then x else arrGetD xs i d := by
        intro α xs x d; unfold arrGetD aset; grind
      rw [show arrSet out j (arrGetD funcs j {}) = aset out j (arrGetD funcs j {}) from rfl, put, put, few, size]
      by_cases e : j = i
      · subst e; simp [hi]
      · simp only [e, false_and, ite_false]; exact same i hi
  obtain ⟨size, same⟩ := step order.toList (arrReplicate funcs.size false) (arrReplicate funcs.size {}) (by simp [arrReplicate])
    (by simp [arrReplicate]) fun i hi => by simp [arrGetD, arrReplicate, hi]
  rw [Array.foldl_toList, Array.foldl_toList] at same
  rw [Array.foldl_toList] at size
  refine Array.ext (by simpa [onlyEmitted] using size.symm) fun i hi hi' => ?_
  have hi : i < funcs.size := by simpa using hi
  have get : ∀ (xs : Array IrFunc) (h : i < xs.size), xs[i] = arrGetD xs i {} := fun xs h => (dite_eq_left h).symm
  rw [Array.getElem_mapIdx, get _ hi', get _ hi]
  exact (same i hi).symm

theorem loaded_as_emitted {lm : Martel.LeanIr.LoweredModule} {args env : List String} {stackBytes : Nat} {l : Loaded}
    (h : load lm args env stackBytes = .ok l) :
    (∃ out, Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 l.placement.program.rc lm.rodata lm.bssLen lm.mainStack lm.names = .ok out) ∧
      l.placement.program.funcs = onlyEmitted lm.funcs lm.order ∧ l.placement.program.labels = l.placement.program.funcs.map labelTable := by
  unfold load at h
  dsimp only at h
  cases accepted : Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
  | error e => rw [accepted] at h; cases h
  | ok out => rw [accepted] at h; cases h; exact ⟨⟨out, accepted⟩, kept_emitted lm.funcs lm.order, rfl⟩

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

def tabled (p : Program) (code : Code) : Code :=
  let entries := (Array.range p.funcs.size).map fun f => code.entry f.toUInt32
  let sites := p.funcs.mapIdx fun f func => (Array.range func.insts.size).map fun pc => code.site f.toUInt32 pc
  { code with entry := fun f => arrGetD entries f.toNat [], site := fun f pc => arrGetD (arrGetD sites f.toNat #[]) pc none }

def runSystem {S : Type} (sys : System S) (choices : Array Choice) (kernel : Kernel) (limit : Nat) : RunResult × Option S := Id.run do
  let nth (i : Nat) : Choice := arrGetD choices (i % choices.size) default
  let mut k := kernel
  let mut state := sys.start (nth 0)
  let mut last : Option S := none
  for i in [0:limit] do
    match state with
    | .next s =>
      last := some s
      state := sys.step (nth i) s
    | .halt o => return ({ ending := .outcome o, kernel := k, steps := i }, last)
    | .impossible => return ({ ending := .impossible, kernel := k, steps := i }, last)
    | .wait request s =>
      let (reply, k') := k.answer (sys.memory s) request
      k := k'
      if let some n := k.unsupported then return ({ ending := .unsupported n, kernel := k, steps := i }, last)
      state := sys.resume (nth (i + 3)) s request reply
  return ({ ending := .running, kernel := k, steps := limit }, last)

def machineOf (l : Loaded) (code : Code) (words : ReturnWords := placeWords) : System Mach :=
  machine l.placement.program (tabled l.placement.program code) words l.launch

structure Options where
  lir : String := ""
  allocated : Bool := false
  machine : Bool := false
  meaning : Bool := false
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
  | "--machine" :: r => parseOptions { o with machine := true } r
  | "--meaning" :: r => parseOptions { o with meaning := true } r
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
  let (r, place) := if o.machine then
      let (r, last) := runSystem (machineOf l (assemble l.placement.program l.placement.allocations entryOps (siteOps l.placement.program.rc)))
        choices kernel o.limit
      (r, fun _ => s!"{repr (last.map (·.place))}")
    else if o.meaning then
      let (r, last) := runSystem (meaning 8 l.placement.program l.launch) choices kernel o.limit
      (r, fun _ => ((last.map (describe l)).getD "at launch"))
    else if o.allocated then go (locatedFiles l.placement) else go (virtualFiles l.placement.program)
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

def moduleOf (funcs : Array IrFunc) : Martel.LeanIr.LoweredModule :=
  let n := funcs.size.toUInt32
  { funcs, rodata := ByteArray.empty, bssLen := 0, mainId := 0, order := Array.range funcs.size, nRt := 0, mainStack := 0
    rtStubsVal := { inc := n, dec := n + 1, allocCtor := n + 2, mtBss := 0 }
    names := (Array.range funcs.size).map fun i => s!"test{i}" }

def mainOf (body : VReg → Builder → Builder) : IrFunc :=
  let b : Builder := {}
  let (argc, b) := b.param .i64
  let (_, b) := b.param .i64
  let (_, b) := b.param .i64
  (body argc b).finish .i64

def refusedMmap : Array IrFunc := #[mainOf fun argc b =>
  let (bytes, b) := b.ibinImm .shl argc 62
  let (p, b) := b.alloc .i64
  let b := b.emit (.mmapAnon p bytes)
  let b := b.emit (.store .i64 { base := p } argc)
  b.ret argc]

def divideByZero : Array IrFunc := #[mainOf fun argc b =>
  let (zero, b) := b.ibinImm .sub argc 1
  let (q, b) := b.ibin .div argc zero
  b.ret q]

def endlessLoop : Array IrFunc := #[mainOf fun argc b =>
  let (top, b) := b.newLabel
  let b := b.emit (.label top)
  let b := b.emit (.ibinImm argc .add argc 1)
  let b := b.emit (.jmp top)
  b.ret argc]

def endlessRecursion : Array IrFunc := #[mainOf fun argc b =>
  let (r, b) := b.call 1 #[argc]
  b.ret r,
  let b : Builder := {}
  let (x, b) := b.param .i64
  let (r, b) := b.call 1 #[x]
  let (s, b) := b.ibin .add r x
  (b.ret s).finish .i64]

def crowdedCall : Array IrFunc := #[mainOf fun argc b =>
  let (vs, b) := (List.range 10).foldl (fun (vs, b) k =>
    let (v, b) := b.ibinImm .mul argc (Martel.I32.ofNat (k + 3))
    (vs.push v, b)) (#[], b)
  let (r, b) := b.call 1 #[argc]
  let (s, b) := vs.foldl (fun (s, b) v =>
    let (t, b) := b.ibinImm .mul s 3
    b.ibin .add t v) (r, b)
  b.ret s,
  let b : Builder := {}
  let (x, b) := b.param .i64
  let (r, b) := b.ibinImm .add x 1
  (b.ret r).finish .i64]

structure Flow where
  reached : Array Bool
  liveOut : Array Nat

def successors (func : IrFunc) (labels : Array Nat) (pc : Nat) : List Nat :=
  let inst := arrGetD func.insts pc .fence
  if inst.isExitLike then []
  else
    let target := if inst.isBranch then [arrGetD labels inst.branchTargetD.toNat func.insts.size] else []
    if inst.isJmp then target else (pc + 1) :: target

def reachGo (func : IrFunc) (labels : Array Nat) : Nat → List Nat → Array Bool → Array Bool
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | f + 1, pc :: rest, seen =>
    if arrGetD seen pc true then reachGo func labels f rest seen
    else reachGo func labels f (successors func labels pc ++ rest) (aset seen pc true)

def setMember (s v : Nat) : Bool := s.testBit v

def setInsert (s v : Nat) : Nat := s ||| (1 <<< v)

def setErase (s v : Nat) : Nat := if s.testBit v then s ^^^ (1 <<< v) else s

def liveInOf (func : IrFunc) (pc out : Nat) : Nat :=
  let inst := arrGetD func.insts pc .fence
  let out := if inst.defV.isSome then setErase out inst.defV.idx else out
  (inst.uses func.callArgs).foldl (fun s v => setInsert s v.idx) out

def livePass (func : IrFunc) (labels : Array Nat) (live : Array Nat) : Array Nat :=
  func.insts.size.fold (fun k _ live =>
    let pc := func.insts.size - 1 - k
    aset live pc ((successors func labels pc).foldl (fun s t => s ||| liveInOf func t (arrGetD live t 0)) 0)) live

def liveGo (func : IrFunc) (labels : Array Nat) : Nat → Array Nat → Array Nat
  | 0, live => live
  | f + 1, live =>
    let next := livePass func labels live
    if next == live then live else liveGo func labels f next

def flowOf (func : IrFunc) : Flow :=
  let n := func.insts.size
  let labels := labelTable func
  { reached := reachGo func labels (4 * n + 4) [0] (arrReplicate n false)
    liveOut := liveGo func labels (n + 2) (arrReplicate n 0) }

inductive Corruption where
  | sharedRegister
  | missedCallClobber
  | missedShiftClobber
  | missedVectorClobber
  | sharedSlot
  | misplacedSlot
  | unsavedRegister
  deriving BEq, Repr

def Corruption.all : List Corruption :=
  [.sharedRegister, .missedCallClobber, .missedShiftClobber, .missedVectorClobber, .sharedSlot, .misplacedSlot, .unsavedRegister]

def Corruption.describe : Corruption → String
  | .sharedRegister => "two live values in one register"
  | .missedCallClobber => "value kept in a register that a call destroys"
  | .missedShiftClobber => "value kept in the register that a shift destroys"
  | .missedVectorClobber => "vector or mask value kept in a register across a call"
  | .sharedSlot => "spilled value in another live value's slot"
  | .misplacedSlot => "spill slot outside the frame, misaligned or over stack data"
  | .unsavedRegister => "callee-saved register used but not saved"

def moveTo (a : Allocation) (v : Nat) (l : Loc) : Allocation := { a with locs := aset a.locs v l }

def corruptAt (rc : Option RtStubs) (func : IrFunc) (a : Allocation) (out pc : Nat) : Array (Corruption × Allocation) := Id.run do
  let inst := arrGetD func.insts pc .fence
  let d := inst.defV
  let unused (r : UInt8) : Bool := !a.locs.contains (.reg r)
  let cls (v : Nat) : RegClass := arrGetD func.vregClasses v .gpr
  let mut found : Array (Corruption × Allocation) := #[]
  for w in [0:func.nVRegs] do
    if setMember out w && !(d.isSome && d.idx == w) then
      if d.isSome && cls w == cls d.idx then
        let l := arrGetD a.locs w (.spill 0)
        found := found.push (if l matches .reg _ then .sharedRegister else .sharedSlot, moveTo a d.idx l)
      if cls w == .gpr then
        let destroyed : List UInt8 := if isCallClobber rc inst then [1, 6, 7, 8, 9, 10] else if isScratchClob inst then [1] else []
        let kind : Corruption := if isCallClobber rc inst then .missedCallClobber else .missedShiftClobber
        for r in destroyed.filter fun r => unused r || kind == .missedShiftClobber do found := found.push (kind, moveTo a w (.reg r))
      else if isVecClobber inst && !isRcCall rc inst then
        found := found.push (.missedVectorClobber, moveTo a w (.reg 3))
  return found

def corruptWhole (func : IrFunc) (a : Allocation) (flow : Flow) : Array (Corruption × Allocation) := Id.run do
  let mut found : Array (Corruption × Allocation) := #[]
  let mut touched := 0
  for pc in [0:func.insts.size] do
    if arrGetD flow.reached pc false then
      let inst := arrGetD func.insts pc .fence
      if inst.defV.isSome then touched := setInsert touched inst.defV.idx
      touched := (inst.uses func.callArgs).foldl (fun s v => setInsert s v.idx) touched
  for v in [0:func.nVRegs] do
    if setMember touched v then
      match arrGetD a.locs v (.reg 0) with
      | .spill o =>
        for bad in [a.frameBytes, o + 4] do found := found.push (.misplacedSlot, moveTo a v (.spill bad))
        if func.slotBase ≥ 8 then found := found.push (.misplacedSlot, moveTo a v (.spill (func.slotBase - 8)))
      | .reg r =>
        if arrGetD func.vregClasses v .gpr == .gpr && a.usedCalleeGprs.contains r then
          found := found.push (.unsavedRegister, { a with usedCalleeGprs := a.usedCalleeGprs.filter (· != r) })
  return found

structure Tally where
  tried : Array Nat := arrReplicate 7 0
  caught : Array Nat := arrReplicate 7 0
  accepted : Nat := 0
  functions : Nat := 0
  missed : Array String := #[]

def Tally.add (t : Tally) (name : String) (kind : Corruption) (caught : Bool) : Tally :=
  let i := Corruption.all.findIdx (· == kind)
  { t with tried := amod t.tried i (· + 1), caught := if caught then amod t.caught i (· + 1) else t.caught
           missed := if caught then t.missed else t.missed.push s!"{name}: {kind.describe}" }

def corruptFunc (rc : Option RtStubs) (perKind : Nat) (t : Tally) (name : String) (func : IrFunc) : Tally := Id.run do
  let a := allocate rc func
  let flow := flowOf func
  let mut t := { t with functions := t.functions + 1, accepted := t.accepted + if checkAllocation rc func a then 1 else 0 }
  let mut counts : Array Nat := arrReplicate 7 0
  let mut found := corruptWhole func a flow
  for pc in [0:func.insts.size] do
    if arrGetD flow.reached pc false then found := found ++ corruptAt rc func a (arrGetD flow.liveOut pc 0) pc
  let stride := found.size / (perKind * 7) + 1
  for h : i in [0:found.size] do
    let (kind, bad) := found[i]
    let k := Corruption.all.findIdx (· == kind)
    if arrGetD counts k 0 < perKind && (i % stride == 0 || kind matches .missedShiftClobber | .missedVectorClobber | .misplacedSlot) then
      counts := amod counts k (· + 1)
      t := t.add name kind (!checkAllocation rc func bad)
  return t

def Tally.report (t : Tally) : IO Bool := do
  IO.println s!"unchanged allocations accepted: {t.accepted}/{t.functions}"
  for (kind, i) in Corruption.all.zipIdx do
    IO.println s!"rejected {arrGetD t.caught i 0}/{arrGetD t.tried i 0}: {kind.describe}"
  for m in t.missed.toList.take 10 do IO.println s!"MISSED {m}"
  return t.accepted == t.functions && t.missed.isEmpty

def vectorsAcrossCall : IrFunc :=
  let b : Builder := {}
  let (p, b) := b.param .i64
  let (v0, b) := b.alloc .v64u8
  let b := b.emit (.un v0 .vsplat64U8 p)
  let (v1, b) := b.alloc .v64u8
  let b := b.emit (.load v1 .v64U8 { base := p })
  let (k, b) := b.alloc .k64
  let b := b.emit (.vcmpEq64U8 k v0 v1)
  let b := b.callVoid 1 #[p]
  let (k2, b) := b.alloc .k64
  let b := b.emit (.vcmpEq64U8 k2 v1 v0)
  let (m1, b) := b.alloc .i64
  let b := b.emit (.un m1 .kToI64 k)
  let (m2, b) := b.alloc .i64
  let b := b.emit (.un m2 .kpopcnt k2)
  let (x, b) := b.ibin .shl m1 m2
  let (y, b) := b.ibin .add x p
  (b.ret y).finish .i64

def valueAcrossShift : IrFunc := mainOf fun argc b =>
  let (x, b) := b.ibinImm .add argc 2
  let (y, b) := b.ibin .shl argc x
  let (z, b) := b.ibin .add y x
  b.ret z

def endingCode : Ending → String
  | .outcome o => s!"{repr o}"
  | .impossible => "impossible"
  | .unsupported n => s!"unsupported {n}"
  | .running => "running"

def runBoth (l : Loaded) (limit : Nat) : String × String :=
  let choices := (Array.range 8).map fun i => choiceFor l.placement l.launch.memory.stackLow i
  (endingCode (runWith l (virtualFiles l.placement.program) choices {} limit).ending,
   endingCode (runWith l (locatedFiles l.placement) choices {} limit).ending)

def runBinary (dir : String) (name : String) (lm : Martel.LeanIr.LoweredModule) : IO (Except String (UInt32 × String)) := do
  match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
  | .error e => return .error e
  | .ok (code, entry, _) =>
    let path := s!"{dir}/{name}"
    Martel.Elf.writeElf64 path code entry lm.rodata lm.bssLen
    let out ← IO.Process.output { cmd := "timeout", args := #["1", path] }
    return .ok (out.exitCode, out.stderr)

def testEnding (dir name : String) (funcs : Array IrFunc) (limit : Nat) (want : String) (code : UInt32) (message : String) : IO Bool := do
  let lm := moduleOf funcs
  match load lm [name] [] 65536 with
  | .error e => IO.println s!"FAIL {name}: {e}"; return false
  | .ok l =>
    let (v, a) := runBoth l limit
    match ← runBinary dir name lm with
    | .error e => IO.println s!"FAIL {name}: {e}"; return false
    | .ok (rc, err) =>
      let ok := v == want && a == want && rc == code && err == message
      IO.println s!"{if ok then "ok" else "FAIL"} {name}: meaning {v}, allocated {a}, binary exit {rc} {repr err}"
      return ok

def testCorruptRun : IO Bool := do
  match load (moduleOf crowdedCall) ["crowded"] [] 65536 with
  | .error e => IO.println s!"FAIL {e}"; return false
  | .ok l =>
    let func := arrGetD crowdedCall 0 {}
    let a := arrGetD l.placement.allocations 0 default
    let flow := flowOf func
    let (want, got) := runBoth l 10000
    let mut ok := want == got
    IO.println s!"{if ok then "ok" else "FAIL"} crowded call: meaning {want}, allocated {got}"
    let mut found := corruptWhole func a flow
    for pc in [0:func.insts.size] do found := found ++ corruptAt l.placement.program.rc func a (arrGetD flow.liveOut pc 0) pc
    for kind in [Corruption.sharedRegister, .missedCallClobber, .sharedSlot, .misplacedSlot] do
      let some (_, bad) := found.find? fun (k, bad) =>
          k == kind && (runBoth { l with placement := { l.placement with allocations := aset l.placement.allocations 0 bad } } 10000).2 != want
        | IO.println s!"FAIL no run goes wrong with: {kind.describe}"; ok := false
      let (_, wrong) := runBoth { l with placement := { l.placement with allocations := aset l.placement.allocations 0 bad } } 10000
      let caught := !checkAllocation l.placement.program.rc func bad
      let message := rejectionMessage l.placement.program.rc func bad 0 "test0"
      ok := ok && caught
      IO.println s!"{if caught then "ok" else "FAIL"} {kind.describe}: runs to {wrong}; {message}"
    return ok

def selfTest (dir : String) (lirs : List String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let mut ok := true
  ok := (← testEnding dir "refused-mmap" refusedMmap 1000 (endingCode (.outcome (.exhausted .memory))) 1 Martel.Emit.outOfMemoryMessage) && ok
  ok := (← testEnding dir "divide-by-zero" divideByZero 1000 (endingCode (.outcome (.trapped .divide))) 136 "") && ok
  ok := (← testEnding dir "endless-loop" endlessLoop 1000000 "running" 124 "") && ok
  ok := (← testEnding dir "endless-recursion" endlessRecursion 1000000 (endingCode (.outcome (.exhausted .stack))) 139 "") && ok
  ok := (← testCorruptRun) && ok
  let mut t : Tally := {}
  for (f, i) in (crowdedCall ++ #[vectorsAcrossCall, valueAcrossShift]).zipIdx do t := corruptFunc none 1000 t s!"test{i}" f
  ok := (← t.report) && ok
  for lir in lirs do
    match ← lowerFile { lir, hooks := true } with
    | .error e => IO.println s!"FAIL {lir}: {e}"; ok := false
    | .ok lm =>
      let whole := lm.order.foldl (fun t i =>
        let func := arrGetD lm.funcs i {}
        if func.insts.size ≤ 400 then corruptFunc (some lm.rtStubsVal) 4 t (arrGetD lm.names i "") func else t) {}
      IO.println lir
      ok := (← whole.report) && ok
  IO.println (if ok then "semantics self-test passed" else "SEMANTICS SELF-TEST FAILED")
  return if ok then 0 else 1

structure Bytes where
  code : Array UInt8
  fixups : Array (Nat × Nat × UInt32 × Nat)
  labels : Array (Option Nat)
  deriving BEq

def kindNumber : Martel.X86.FixKind → Nat
  | .rt => 0
  | .func => 1
  | .ro => 2
  | .bss => 3

def bytesOf {α : Type} (m : Martel.X86.AsmM α) : Except String (α × Bytes) :=
  match m.run (Martel.X86.Asm.new Martel.Emit.rtLabelCount 1) with
  | .ok x a => .ok (x, { code := a.code.data, fixups := a.fixups.map fun f => (f.pos, kindNumber f.kind, f.val, f.trail), labels := a.rtLabels })
  | .error e _ => .error e

def opBytes (ops : List Op) : Except String Bytes := (bytesOf (emitOps ops)).map (·.2)

structure EmitTally where
  functions : Nat := 0
  sites : Nat := 0
  asStated : Nat := 0
  sharedReturn : Nat := 0
  heldInRegister : Nat := 0
  biggestFrame : Nat := 0
  wrong : Array String := #[]

def checkEmitted (p : Program) (t : EmitTally) (name : String) (func : IrFunc) : EmitTally := Id.run do
  let a := allocate p.rc func
  let needsFp := a.needsFp func
  let fail (t : EmitTally) (what : String) : EmitTally := { t with wrong := t.wrong.push s!"{name}: {what}" }
  let mut t := { t with functions := t.functions + 1, biggestFrame := max t.biggestFrame a.frameBytes }
  if !callable func then return fail t "not callable"
  if a.frameBytes + 8 * a.usedCalleeGprs.size + 240 > func.stackBytes.toNat + 128 * func.nVRegs + 400 then t := fail t "frame exceeds its room"
  let places := paramPlaces func a
  let entry := opBytes (entryOps func a)
  match entry, bytesOf (Martel.Emit.emitFuncPass { func with insts := #[] } a p.rc needsFp places.registers places.stack 0) with
  | .ok want, .ok (_, got) => if want != got then t := fail t "entry differs"
  | _, _ => t := fail t "entry not emitted"
  match entry, bytesOf (Martel.Emit.emitIrFunc 0 name func p.rc 0) with
  | .ok want, .ok (_, got) => if got.code.extract 0 want.code.size != want.code then t := fail t "entry differs in the whole function"
  | _, _ => t := fail t "function not emitted"
  let mut pc := 0
  let mut held := Martel.Emit.noSpill
  let mut shared : Option (Nat × Nat) := none
  for _ in [0:func.insts.size] do
    if pc < func.insts.size then
      let emitted (held : Int) (shared : Option (Nat × Nat)) :=
        bytesOf (Martel.Emit.emitOneInst func a p.rc needsFp pc held shared 0)
      if let some (ops, next) := siteOps p.rc func a pc then
        t := { t with sites := t.sites + 1 }
        match opBytes ops, emitted Martel.Emit.noSpill none, emitted held none, emitted held shared with
        | .ok want, .ok ((alone, _), got), .ok (_, inPlace), .ok (_, real) =>
          if want != got || alone != next then t := fail t s!"site {pc} differs"
          else if inPlace != want then t := { t with heldInRegister := t.heldInRegister + 1 }
          else if real != want then t := { t with sharedReturn := t.sharedReturn + 1 }
          else t := { t with asStated := t.asStated + 1 }
        | _, _, _, _ => t := fail t s!"site {pc} not emitted"
      match emitted held shared with
      | .ok ((next, held', shared', _), _) =>
        pc := next
        held := held'
        if shared.isNone then shared := shared'
      | .error e => return fail t e
  return t

def EmitTally.describe (t : EmitTally) : String :=
  s!"{t.functions} functions, {t.sites} call, return and constant sites; {t.asStated} emitted as stated, {t.heldInRegister} reuse register 0, {t.sharedReturn} jump to a shared return, {t.wrong.size} wrong; largest frame {t.biggestFrame}"

structure ArgumentTally where
  direct : Nat := 0
  directShort : Nat := 0
  indirect : Nat := 0
  closures : Nat := 0
  closuresShort : Nat := 0
  otherAddresses : Nat := 0
  widestAddressed : Nat := 0

def closureArity (func : IrFunc) (address : VReg) : Option Nat :=
  (func.insts.findSome? fun
    | .store .i64 addr v => if v == address && addr.index.isNone && addr.disp == 8 then some addr.base else none
    | _ => none).bind fun closure =>
  func.insts.findSome? fun
    | .storeImm .u8 base index _ disp arity => if base == closure && index.isNone && disp == 6 then some arity.bits.toNat else none
    | _ => none

def countArguments (p : Program) : ArgumentTally :=
  let params (f : FnId) := (p.func f).params.size
  p.funcs.foldl (fun t func => func.insts.foldl (fun t inst => match inst with
    | .call _ _ target _ len =>
      let given := (unpackCtorArgs p.rc target (arrReplicate (len.toNat + if isRcCall p.rc inst then 1 else 0) 0)).size
      { t with direct := t.direct + 1, directShort := t.directShort + if given < params target then 1 else 0 }
    | .tailCall target _ len =>
      { t with direct := t.direct + 1, directShort := t.directShort + if len.toNat < params target then 1 else 0 }
    | .indirectCall .. => { t with indirect := t.indirect + 1 }
    | .leaFunc address target =>
      let t := { t with widestAddressed := max t.widestAddressed (params target) }
      match closureArity func address with
      | some arity => { t with closures := t.closures + 1, closuresShort := t.closuresShort + if arity < params target then 1 else 0 }
      | none => { t with otherAddresses := t.otherAddresses + 1 }
    | _ => t) t) {}

theorem accepted_none_short {p : Program} (enough : EnoughArguments p.funcs p.rc) : (countArguments p).directShort = 0 := by
  unfold countArguments
  refine Array.foldl_induction (motive := fun _ (t : ArgumentTally) => t.directShort = 0) rfl fun i t h => ?_
  refine Array.foldl_induction (motive := fun _ (t : ArgumentTally) => t.directShort = 0) h fun pc t h => ?_
  have given := enough i i.2 pc pc.2
  unfold argumentCounts at given
  rw [show arrGetD p.funcs[i.1].insts pc.1 .fence = p.funcs[i].insts[pc] by simp [arrGetD]] at given
  generalize p.funcs[i].insts[pc] = inst at *
  dsimp only
  split
  · have full : (p.func _).params.size ≤ _ := given _ _ rfl _ (List.mem_singleton_self _)
    dsimp only
    rw [h, ite_eq_right]; rw [unpacked_size]
    refine Nat.not_lt.mpr (Nat.le_trans full ?_)
    split <;> simp_all [arrReplicate]
    rename_i counting
    unfold isRcCall at counting
    split at counting
    · rename_i e; cases e; simp [packedArguments, *]
    · cases counting
  · have full : (p.func _).params.size ≤ _ := given _ _ rfl _ (List.mem_singleton_self _)
    dsimp only
    rw [h, ite_eq_right (Nat.not_lt.mpr full)]
  · exact h
  · split <;> exact h
  · exact h

def ArgumentTally.describe (t : ArgumentTally) : String :=
  s!"{t.direct} direct and tail calls, {t.directShort} short of arguments; {t.indirect} indirect calls; {t.closures} closures made, {t.closuresShort} with an arity below the function's; {t.otherAddresses} other function addresses; most parameters behind an address {t.widestAddressed}"

def supported (p : Program) : Bool := p.small && p.funcs.all callable && checkProgram p (martelAllocations p) && p.countsAsUsual

theorem supported_iff (p : Program) : supported p = true ↔ Supported p := by
  simp only [supported, Bool.and_eq_true]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩⟩

def sameHelpers (stubs : RtStubs) (used : UInt64) : Bool :=
  match bytesOf (Martel.Emit.emitRtStubs stubs used), bytesOf (emitBlocks (helperBlocks (martelHelpers (some stubs)) used)) with
  | .ok (_, real), .ok (_, listed) => real == listed
  | _, _ => false

def goodStack (l : Launch) (h : 0 < l.memory.regions.size) : Bool :=
  let r := l.memory.regions[0]
  decide (r.base = l.memory.stackLow) && decide (r.size = l.memory.stackHigh - l.memory.stackLow) && r.writable &&
    decide (r.size ≤ r.pages.size * pageBytes) && r.pages.all (fun page => decide (page.size = 0 ∨ page.size = pageBytes)) &&
    (List.range l.memory.regions.size).all fun j => if h : j < l.memory.regions.size ∧ j ≠ 0 then
      !l.memory.regions[j].overlaps l.memory.stackLow (l.memory.stackHigh - l.memory.stackLow) else true

def goodLaunch (l : Launch) : Bool :=
  decide (l.args.size ≤ 6) && decide (l.memory.stackLow % 4096 = 0 ∧ 0 < l.memory.stackLow) &&
    decide (l.stackTop % 16 = 0 ∧ l.memory.stackLow ≤ l.stackTop ∧ l.stackTop ≤ l.memory.stackHigh ∧ l.memory.stackHigh < 2 ^ 64) &&
    l.memory.frames.all (fun frame => decide (l.stackTop ≤ frame.1 ∧ frame.2 ≤ l.memory.stackHigh)) &&
    l.wholePages && l.separateRegions && if h : 0 < l.memory.regions.size then goodStack l h else false

theorem goodLaunch_sound {l : Launch} (h : goodLaunch l = true) : GoodLaunch l := by
  simp only [goodLaunch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨arguments, low⟩, top⟩, frames⟩, pages⟩, regions⟩, stack⟩ := h
  refine ⟨of_decide_eq_true arguments, of_decide_eq_true low, of_decide_eq_true top,
    fun frame mem => of_decide_eq_true (List.all_eq_true.mp frames frame mem),
    wholePages_iff.mp pages, separateRegions_iff.mp regions, ?_⟩
  split at stack
  case isFalse => cases stack
  case isTrue some =>
    simp only [goodStack, Bool.and_eq_true] at stack
    obtain ⟨⟨⟨⟨⟨base, size⟩, writable⟩, pages⟩, whole⟩, others⟩ := stack
    refine ⟨0, some, of_decide_eq_true base, of_decide_eq_true size, writable, of_decide_eq_true pages,
      fun page mem => of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp whole page mem), fun j lt other => ?_⟩
    have one := List.all_eq_true.mp others j (List.mem_range.mpr lt)
    rw [dite_eq_left ⟨lt, other⟩, Bool.not_eq_true'] at one
    exact one

def codeOf (p : Program) : Code := assemble p (martelAllocations p) entryOps (siteOps p.rc)

def returnsHeld (words : ReturnWords) (p : Program) (main : FnId) : Bool :=
  (entryOps {} default).all (!·.returns) && allHeld words p (codeOf p) main

theorem returnsHeld_sound {words : ReturnWords} {p : Program} {main : FnId} (h : returnsHeld words p main = true) :
    martelCalls p = some (codeOf p) ∧ words.Distinct (codeOf p) main := by
  simp only [returnsHeld, Bool.and_eq_true] at h
  exact ⟨rfl, bent_distinct (entry := entryOps) (site := id) (helpers := martelHelpers) (congrFun martelCalls_bent p)
    (martelHelpers_one_call p.rc) h.1 h.2⟩

def usedHelpers (p : Program) (code : Code) : UInt64 := Id.run do
  let mut used : UInt64 := 0
  for f in [0:p.funcs.size] do
    for pc in [0:(p.func f.toUInt32).insts.size] do
      for op in code.ops 0 (.site f.toUInt32 pc) do
        match op with
        | .callRc _ dec r => used := used ||| ((1 : UInt64) <<< ((if dec then 16 else 0) + r.toUInt64))
        | .callCtor => used := used ||| ((1 : UInt64) <<< 32)
        | _ => pure ()
  return used

def wordAt (code : Array UInt8) (at_ : Nat) : Nat :=
  (List.range 4).foldr (fun i n => n * 256 + (code.getD (at_ + i) 0).toNat) 0

def jumpsTo (code : Array UInt8) (at_ : Nat) : Int :=
  let distance := wordAt code at_
  (at_ : Int) + 4 + if distance < 0x80000000 then (distance : Int) else (distance : Int) - 0x100000000

structure Linked where
  code : Array UInt8
  codeBase : Nat
  bssBase : Nat
  starts : Array (Option (Nat × Nat))
  helpersAt : Nat
  helperLabels : Array (Option Nat)

def Linked.start (k : Linked) (f : FnId) : Option Int := ((arrGetD k.starts f.toNat none).map (·.1 : Nat × Nat → Int))
def Linked.helper (k : Linked) (label : Nat) : Option Int := (arrGetD k.helperLabels label none).map fun at_ => ((k.helpersAt + at_ : Nat) : Int)

def Linked.helpersMatch (k : Linked) (want : Bytes) : Bool :=
  let covered := want.fixups.foldl (fun out (pos, _) => (List.range 4).foldl (fun out i => aset out (pos + i) true) out)
    (arrReplicate want.code.size false)
  (List.range want.code.size).all (fun i => arrGetD covered i false || k.code.getD (k.helpersAt + i) 0 == arrGetD want.code i 0) &&
    want.fixups.all fun (pos, kind, val, trail) =>
      let target := jumpsTo k.code (k.helpersAt + pos) + trail
      match kind with
      | 0 => k.helper val.toNat == some target
      | 1 => k.start val == some target
      | 3 => target + k.codeBase == k.bssBase + val.toNat
      | _ => false

def Linked.callEnds (k : Linked) (op : Op) (at_ : Nat) : Option Nat :=
  let toLabel (target : Option Int) := if k.code.getD at_ 0 == 0xe8 && some (jumpsTo k.code (at_ + 1)) == target then some (at_ + 5) else none
  match op with
  | .call f => toLabel (k.start f)
  | .callRc _ dec r => toLabel (k.helper (Martel.Emit.rtRc + (if dec then 16 else 0) + r.toNat))
  | .callCtor => toLabel (k.helper Martel.Emit.rtActor)
  | .callAt _ => match opBytes [op] with
    | .ok bytes => if k.code.extract at_ (at_ + bytes.code.size) == bytes.code then some (at_ + bytes.code.size) else none
    | .error _ => none
  | _ => none

def Linked.findCallGo (k : Linked) (op : Op) (at_ : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => k.callEnds op at_ <|> k.findCallGo op (at_ + 1) n

def Linked.findCall (k : Linked) (op : Op) (at_ stop : Nat) : Option Nat := k.findCallGo op at_ (stop - at_)

def knownCalls (k : Linked) (starts : HMap Nat Nat) (at_ stop : Nat) : Nat :=
  (List.range (stop - at_)).foldl (fun n i =>
    if k.code.getD (at_ + i) 0 == 0xe8 then
      let target := jumpsTo k.code (at_ + i + 1)
      let inHelpers := (List.range 32).any (fun h => k.helper (Martel.Emit.rtRc + h) == some target) || k.helper Martel.Emit.rtActor == some target
      if inHelpers || (0 ≤ target && (starts.get? target.toNat).isSome) then n + 1 else n
    else n) 0

def placesOf (code : Code) (p : Program) (f : FnId) : Array (CodePlace × Op) := Id.run do
  let mut out := #[]
  let mut pc := 0
  for _ in [0:(p.func f).insts.size] do
    match code.site f pc with
    | some (ops, next) =>
      for (op, i) in ops.zipIdx do
        if op.returns then out := out.push (⟨.site f pc, i + 1⟩, op)
      pc := next
    | none => pc := pc + 1
  return out

def Linked.returnAddresses (k : Linked) (p : Program) (code : Code) (main : FnId) (order : Array Nat) :
    Except String (Array (CodePlace × Nat)) := do
  let starts := k.starts.zipIdx.foldl (fun (t : HMap Nat Nat) (s, f) => match s with | some (at_, _) => t.insert at_ f | none => t) {}
  let mut out := #[]
  let mut last := 0
  for f in order do
    let some (start, size) := arrGetD k.starts f none | throw s!"function {f} has no address"
    let mut at_ := start
    let places := placesOf code p f.toUInt32
    for (place, op) in places do
      let some back := k.findCall op at_ (start + size) | throw s!"{repr place}: no such call in the linked file"
      out := out.push (place, back)
      at_ := back
    let direct := (places.filter fun (_, op) => !(op matches .callAt _)).size
    let there := knownCalls k starts start (start + size)
    if there != direct then throw s!"function {f}: {there} calls in the linked file, {direct} in the model"
    last := max last (start + size)
  let some back := k.findCall (.call main) last k.helpersAt | throw "no call of main"
  out := out.push (⟨.start, 1⟩, back)
  match p.rc, k.helper (Martel.Emit.rtRcSlow + 1) with
  | some stubs, some slow =>
    let some at_ := (slowOps stubs).findIdx? Op.returns | throw "the slow path has no call"
    let some back := k.findCall (.call stubs.dec) slow.toNat k.code.size | throw "no call in the slow path"
    return out.push (⟨.slow, at_ + 1⟩, back)
  | _, _ => throw "no slow path"

def wordsFrom (base : Nat) (found : Array (CodePlace × Nat)) : ReturnWords :=
  let key (place : CodePlace) := (placeWords.word place).toNat
  let there := found.foldl (fun (t : HMap Nat Nat) (place, at_) => t.insert (key place) (base + at_)) {}
  let back := found.foldl (fun (t : HMap Nat CodePlace) (place, at_) => t.insert (base + at_) place) {}
  { word := fun place => ((there.get? (key place)).getD 0).toUInt64, place := fun w => back.get? w.toNat }

def MeetsEveryAssumption (p : Program) (l : Launch) (words : ReturnWords) : Prop :=
  Supported p ∧ GoodLaunch l ∧ ∃ code, martelCalls p = some code ∧ words.Distinct code l.main

def Ending.describe : Ending → String
  | .outcome o => s!"{repr o}"
  | .impossible => "an impossible reply"
  | .unsupported n => s!"unsupported system call {n}"
  | .running => "still running"

def runsAtRealAddresses (l : Loaded) (words : ReturnWords) : IO Bool := do
  let choices := (Array.range 8).map fun i => choiceFor l.placement l.launch.memory.stackLow i
  let real := (runSystem (machineOf l (codeOf l.placement.program) words) choices {} 4000000).1
  let means := (runSystem (meaning 8 l.placement.program l.launch) choices {} 4000000).1
  let same := real.ending.describe == means.ending.describe && real.kernel.stdout.data == means.kernel.stdout.data &&
    real.kernel.stderr.data == means.kernel.stderr.data
  IO.println s!"  {if same then "" else "FAIL "}run with those addresses: {real.ending.describe} after {real.steps} machine steps; its meaning: {means.ending.describe} after {means.steps} steps; {real.kernel.stdout.size + real.kernel.stderr.size} bytes written"
  return same

def checkLinked (lm : Martel.LeanIr.LoweredModule) (l : Loaded) (path : String) :
    IO { ok : Bool // ok = true → ∃ words, MeetsEveryAssumption l.placement.program l.launch words } := do
  let p := l.placement.program
  let refuse (why : String) : IO { ok : Bool // ok = true → ∃ words, MeetsEveryAssumption p l.launch words } := do
    IO.println s!"  FAIL {path}: {why}"
    return ⟨false, nofun⟩
  let file ← IO.FS.readBinFile path
  match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
  | .error e => refuse e
  | .ok (emitted, _, stats) =>
    let offset := Martel.Elf.codeOffset (Martel.Elf.phnum lm.bssLen)
    let code := (file.extract offset (offset + emitted.size)).data
    if code != emitted.data then return ← refuse "the linked file is not what this martel writes from this input"
    let model := codeOf p
    let used := usedHelpers p model
    match bytesOf (emitBlocks (helperBlocks (martelHelpers p.rc) used)) with
    | .error e => refuse e
    | .ok (_, helpers) =>
      let at_ (pad : Nat) : Linked :=
        { code, codeBase := Martel.Elf.codeVaddr lm.bssLen, bssBase := Martel.Elf.bssVaddr code.size lm.rodata.size
          starts := stats.foldl (fun out s => aset out s.fidx (some (s.start, s.size))) (arrReplicate p.funcs.size none)
          helpersAt := code.size - pad - helpers.code.size, helperLabels := helpers.labels }
      let some k := ((List.range 16).map at_).find? (·.helpersMatch helpers) | refuse "the helpers in the linked file are not the modelled ones"
      match k.returnAddresses p model l.launch.main lm.order with
      | .error e => refuse e
      | .ok found =>
        let words := wordsFrom k.codeBase found
        let slow := (found.back?.map (·.2)).getD 0 + k.codeBase
        let started := (found.back?.bind fun _ => found[found.size - 2]?.map (·.2)).getD 0 + k.codeBase
        let registers := ((List.range 16).filter fun r => used &&& ((1 : UInt64) <<< (16 + r).toUInt64) != 0).length
        if h : returnsHeld words p l.launch.main = true ∧ goodLaunch l.launch = true ∧ supported p = true then
          IO.println s!"  linked file {path}: every assumption holds; {found.size} return addresses, all different; {registers} registers share the freeing call at {slow}; main returns to {started}"
          let runs ← runsAtRealAddresses l words
          return ⟨runs, fun _ => ⟨words, (supported_iff p).mp h.2.2, goodLaunch_sound h.2.1, _, returnsHeld_sound h.1⟩⟩
        else refuse s!"return addresses {returnsHeld words p l.launch.main}, launch {goodLaunch l.launch}, supported {supported p}"

def checkEmittedFile (path : String) : IO Bool := do
  match ← lowerFile { lir := path, hooks := true } with
  | .error e => IO.println s!"FAIL {path}: {e}"; return false
  | .ok lm =>
    match load lm ["x"] [] 65536 with
    | .error e => IO.println s!"FAIL {path}: {e}"; return false
    | .ok l =>
      let p := l.placement.program
      let t := lm.order.foldl (fun t i => checkEmitted p t (arrGetD lm.names i "") (arrGetD p.funcs i {})) {}
      IO.println s!"{if t.wrong.isEmpty then "ok" else "FAIL"} {(path.splitOn "/").getLast?.getD path}: {t.describe}"
      for w in t.wrong.toList.take 10 do IO.println s!"  {w}"
      let counts := countArguments p
      let accepted := supported p
      IO.println s!"  supported {accepted}: {p.funcs.size} functions, longest {p.funcs.foldl (fun n f => max n f.insts.size) 0} instructions, main takes {(p.func l.launch.main).params.size}"
      IO.println s!"  {counts.describe}"
      let linked ← checkLinked lm l ((path.replace "/gen/" "/bin/").replace ".lir" "")
      return t.wrong.isEmpty && accepted && linked.val && counts.directShort == 0 && counts.closuresShort == 0

abbrev Gen := StateM Nat

def roll (n : Nat) : Gen Nat := modifyGet fun s =>
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  ((s >>> 33) % n, s)

def rollFrom (vs : Array VReg) : Gen VReg := do return arrGetD vs (← roll vs.size) VReg.none

structure Shape where
  params : Nat
  loops : Bool

def countFlag : UInt32 := Martel.LeanIr.bssMtFlag

def countFunction (registers : Nat) (insts : Array Inst) (callArgs : CallArgs) : IrFunc :=
  { params := #[(⟨0⟩, .i64), (⟨1⟩, .i64)], vregClasses := .replicate registers .gpr, vregTys := .replicate registers .i64
    loopDepths := .replicate insts.size 0, insts, callArgs }

def refInc : IrFunc := countFunction 7 (Martel.Semantics.incFunction countFlag) #[]

def refDec : IrFunc := countFunction 15 (Martel.Semantics.decFunctionStart countFlag ++ #[
  .label 3, .constI64 ⟨7⟩ 0, .ibin ⟨8⟩ .sub ⟨7⟩ ⟨1⟩, .atomicAdd { base := ⟨0⟩ } ⟨8⟩, .constI64 ⟨9⟩ 0xffffffff,
  .ibin ⟨10⟩ .and ⟨8⟩ ⟨9⟩, .branchICmp .ugt ⟨10⟩ ⟨1⟩ 1,
  .label 2, .constI64 ⟨11⟩ 1, .ibin ⟨12⟩ .sub ⟨3⟩ ⟨11⟩, .call ⟨13⟩ .gpr 3 0 3, .store .u32 { base := ⟨0⟩, disp := 4 } ⟨13⟩,
  .label 1, .ret none]) #[(⟨0⟩, .gpr), (⟨3⟩, .gpr), (⟨12⟩, .gpr)]

def ctorLike : IrFunc :=
  let b : Builder := {}
  let (x, b) := b.param .i64
  let (y, b) := b.param .i64
  let (z, b) := b.param .i64
  let (y, b) := b.ibinImm .mul y 1000
  let (z, b) := b.ibinImm .mul z 1000000
  let (s, b) := b.ibin .add x y
  let (s, b) := b.ibin .add s z
  (b.ret s).finish .i64

def mixer : IrFunc :=
  let b : Builder := {}
  let (_, b) := b.param .i64
  let (x, b) := b.param .i64
  let (y, b) := b.param .i64
  let (s, b) := b.ibinImm .mul x 77
  let (s, b) := b.ibin .add s y
  (b.ret s).finish .i64

def randomFunc (shapes : Array Shape) (self : Nat) : Gen IrFunc := do
  let shape := arrGetD shapes self ⟨3, false⟩
  let mut b : Builder := {}
  let mut vs : Array VReg := #[]
  for _ in [0:shape.params] do
    let (v, b') := b.param .i64
    b := b'
    if self != 0 || vs.isEmpty then vs := vs.push v
  let fuel := arrGetD vs 0 VReg.none
  if shape.loops then
    let (go, b') := b.newLabel
    b := b'.emit (.branchICmpImm .ne fuel 0 go)
    let v ← rollFrom vs
    b := (b.ret v).emit (.label go)
  let (cell, b') := b.alloc .i64
  b := b'.emit (.stackAddr cell 0)
  if self == 0 && (← roll 2) == 0 then
    let (flag, b1) := b.alloc .i64
    b := (b1.emit (.leaBss flag countFlag)).emit (.storeImm .i64 flag VReg.none 1 0 1)
  let (seven, b') := b.constI64 7
  let (count, b1) := b'.constI64 (Martel.I64.ofNat (1 + (← roll 3)))
  b := b1.emit (.store .i64 { base := cell } count)
  let mut values := vs
  let pressure ← roll 14
  for _ in [0:pressure] do
    let v ← rollFrom (values.push seven)
    let (x, b') := b.ibinImm .mul v (Martel.I32.ofNat (3 + (← roll 1000)))
    b := b'
    values := values.push x
  values := values.push seven
  let callees := (List.range shapes.size).filter fun k => k > self && k ≥ 5
  for _ in [0:2 + (← roll 5)] do
    match ← roll 8 with
    | 0 =>
      let (x, b') := b.ibin (if (← roll 2) == 0 then .xor else .shl) (← rollFrom values) (← rollFrom values)
      b := b'; values := values.push x
    | 1 =>
      let (x, b') := b.constI64 (Martel.I64.ofNat (← roll 1000000007))
      b := b'; values := values.push x
    | 2 =>
      let target : FnId := if (← roll 2) == 0 then 1 else 2
      match ← roll 6 with
      | 0 =>
        let (nothing, b') := b.constI64 0
        b := b'.callVoid target #[nothing]
      | 1 =>
        let (small, b') := b.constI64 (Martel.I64.ofNat (2 * (← roll 1000) + 1))
        let (st, b1) := b'.pushArgs #[small]
        b := b1.emit (.call VReg.none .vec target st 1)
      | 2 =>
        let (st, b') := b.pushArgs #[cell]
        b := b'.emit (.call VReg.none .vec target st 1)
      | _ => b := b.callVoid target #[cell]
    | 3 =>
      let (x, b') := b.call 4 #[← rollFrom values]
      b := b'; values := values.push x
    | k =>
      if !callees.isEmpty then
        let target := callees.getD (← roll callees.length) 0
        let callee := arrGetD shapes target ⟨0, false⟩
        let mut args : Array VReg := #[]
        for i in [0:callee.params] do
          if i == 0 && callee.loops then
            let (n, b') := b.constI64 (Martel.I64.ofNat (← roll 4))
            b := b'; args := args.push n
          else args := args.push (← rollFrom values)
        if k ≤ 5 then
          let (x, b') := b.call target.toUInt32 args
          b := b'; values := values.push x
        else
          let (f, b1) := b.alloc .i64
          let (st, b2) := (b1.emit (.leaFunc f target.toUInt32)).pushArgs args
          let (x, b3) := b2.alloc .i64
          b := b3.emit (.indirectCall x .gpr f st args.size.toUInt8); values := values.push x
  if shape.loops then
    let (less, b') := b.ibinImm .sub fuel 1
    let mut args := #[less]
    for _ in [1:shape.params] do args := args.push (← rollFrom values)
    if shape.params ≤ 6 && (← roll 3) == 0 then
      let (st, b1) := b'.pushArgs args
      return { (b1.emit (.tailCall self.toUInt32 st args.size.toUInt8)).finish .i64 with stackBytes := 8 }
    let (x, b1) := b'.call self.toUInt32 args
    b := b1; values := values.push x
  let (held, b') := b.load .i64 cell 0
  b := b'
  let mut sum := held
  for v in values do
    let (t, b1) := b.ibinImm .mul sum 31
    let (t, b2) := b1.ibin .add t v
    b := b2; sum := t
  if self != 0 then return { (b.ret sum).finish .i64 with stackBytes := 8 }
  b := b.emit (.store .i64 { base := cell } sum)
  let (one, b1) := b.constI64 1
  let (eight, b2) := b1.constI64 8
  let (_, b3) := b2.syscall 1 #[one, cell, eight]
  return { (b3.ret sum).finish .i64 with stackBytes := 8 }

def randomProgram (seed : Nat) : Martel.LeanIr.LoweredModule := Id.run do
  let go : Gen (Array IrFunc) := do
    let mut shapes : Array Shape := #[⟨3, false⟩, ⟨2, false⟩, ⟨2, false⟩, ⟨3, false⟩, ⟨3, false⟩]
    for _ in [0:2 + (← roll 3)] do
      let loops := (← roll 3) == 0
      let count ← roll (if loops then 9 else 11)
      shapes := shapes.push ⟨if loops then count + 1 else count, loops⟩
    let mut funcs : Array IrFunc := #[]
    for k in [0:shapes.size] do
      funcs := funcs.push (← match k with
        | 1 => pure refInc
        | 2 => pure refDec
        | 3 => pure mixer
        | 4 => pure ctorLike
        | _ => randomFunc shapes k)
    return funcs
  let (funcs, _) := go.run (seed * 7919 + 13)
  return { moduleOf funcs with bssLen := 448, rtStubsVal := { inc := 1, dec := 2, allocCtor := 4, mtBss := countFlag } }

def runNative (path : String) : IO (UInt32 × ByteArray) := do
  let child ← IO.Process.spawn { cmd := "timeout", args := #["5", path], stdout := .piped, stdin := .null, stderr := .null }
  let out ← child.stdout.readBinToEnd
  return (← child.wait, out)

def ended (r : RunResult) : Option (UInt32 × ByteArray) :=
  match r.ending with
  | .outcome (.returned (some w)) => some (w.toUInt8.toUInt32, r.kernel.stdout)
  | _ => none

structure CallsTally where
  emitted : EmitTally := {}
  kinds : Array Nat := arrReplicate 7 0
  agreed : Nat := 0
  longest : Nat := 0
  failed : Array String := #[]

def callKind (rc : Option RtStubs) (inst : Inst) : Nat :=
  match inst with
  | .call _ _ _ _ len => if isRcCall rc inst then 2 else if len > 6 then 1 else 0
  | .indirectCall .. => 3
  | .tailCall .. => 4
  | .constI64 .. => 5
  | _ => 6

def showRun (r : RunResult) : String := s!"{endingCode r.ending} {r.kernel.stdout}"

def choicesFor (l : Loaded) (seed : Nat) : Array Choice :=
  (Array.range 8).map fun i => choiceFor l.placement l.launch.memory.stackLow (seed * 8 + i)

def meant (l : Loaded) (seed : Nat) : RunResult := (runSystem (meaning 8 l.placement.program l.launch) (choicesFor l seed) {} 1000000).1

def ran (l : Loaded) (seed : Nat) : RunResult :=
  (runSystem (machineOf l (assemble l.placement.program l.placement.allocations entryOps (siteOps l.placement.program.rc)))
    (choicesFor l seed) {} 4000000).1

def Agrees (seed : Nat) : Prop :=
  ∃ l, load (randomProgram seed) ["calls"] [] 1048576 = .ok l ∧ Supported l.placement.program ∧
    ∃ processor : UInt32 × ByteArray, ended (meant l seed) = some processor ∧ ended (ran l seed) = some processor

def compareRuns (dir : String) (seed : Nat) (l : Loaded) :
    IO (Nat × { failed : Option String // failed = none → Supported l.placement.program ∧
      ∃ processor : UInt32 × ByteArray, ended (meant l seed) = some processor ∧ ended (ran l seed) = some processor }) := do
  let lm := randomProgram seed
  match Martel.Emit.emitProgram lm.funcs lm.order lm.nRt lm.mainId 3 (some lm.rtStubsVal) lm.rodata lm.bssLen lm.mainStack lm.names with
  | .error e => return (0, ⟨some e, nofun⟩)
  | .ok (bytes, entry, _) =>
    let path := s!"{dir}/calls"
    Martel.Elf.writeElf64 path bytes entry lm.rodata lm.bssLen
    let native ← runNative path
    let steps := (ran l seed).steps
    if h : supported l.placement.program = true ∧ ended (meant l seed) = some native ∧ ended (ran l seed) = some native ∧ native.2.size = 8 then
      return (steps, ⟨none, fun _ => ⟨(supported_iff _).mp h.1, native, h.2.1, h.2.2.1⟩⟩)
    else return (steps, ⟨some s!"supported {supported l.placement.program}, meaning {showRun (meant l seed)}, machine {showRun (ran l seed)}, processor {native.1} {native.2}", nofun⟩)

def callsRun (dir : String) (seed : Nat) (t : CallsTally) :
    IO { u : CallsTally // u.failed = #[] → t.failed = #[] ∧ Agrees seed } := do
  let lm := randomProgram seed
  match loaded : load lm ["calls"] [] 1048576 with
  | .error e => return ⟨{ t with failed := t.failed.push s!"{seed}: {e}" }, fun h => absurd h (Array.push_ne_empty)⟩
  | .ok l =>
    let p := l.placement.program
    let emitted := lm.order.foldl (fun t i => checkEmitted p t s!"{seed}:{i}" (arrGetD p.funcs i {})) t.emitted
    let kinds := p.funcs.foldl (fun ks func => func.insts.foldl (fun ks inst => amod ks (callKind p.rc inst) (· + 1)) ks) t.kinds
    let (steps, verdict) ← compareRuns dir seed l
    let longest := max t.longest steps
    match verdict with
    | ⟨none, sound⟩ => return ⟨{ t with emitted, kinds, longest, agreed := t.agreed + 1 }, fun h => ⟨h, l, loaded, sound rfl⟩⟩
    | ⟨some e, _⟩ => return ⟨{ t with emitted, kinds, longest, failed := t.failed.push s!"{seed}: {e}" }, fun h => absurd h (Array.push_ne_empty)⟩

def callsRuns (dir : String) : (count : Nat) → IO { t : CallsTally // t.failed = #[] → ∀ seed, seed < count → Agrees seed }
  | 0 => return ⟨{}, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => do
    let ⟨t, before⟩ ← callsRuns dir n
    let ⟨u, sound⟩ ← callsRun dir n t
    return ⟨u, fun h seed lt => (Nat.lt_succ_iff_lt_or_eq.mp lt).elim (before (sound h).1 seed) fun e => e ▸ (sound h).2⟩

def helpersTest : IO Bool := do
  let stubs : RtStubs := { inc := 0, dec := 0, allocCtor := 0, mtBss := countFlag }
  let one := (Array.range 33).map fun k => (1 : UInt64) <<< k.toUInt64
  let some_ := (Array.range 2000).map fun k => mixWord 7 k >>> 31
  let wrong := (#[0, 0x1ffffffff] ++ one ++ some_).filter fun used => !sameHelpers stubs used
  IO.println s!"helpers: {2035 - wrong.size}/2035 sets of used registers give the bytes, references and labels of the listed operations"
  return wrong.isEmpty

def callsTest (dir : String) (count : Nat) (lirs : List String) :
    IO { code : UInt32 // code = 0 → ∀ seed, seed < count → Agrees seed } := do
  IO.FS.createDirAll dir
  let mut files ← helpersTest
  for path in lirs do
    let one ← checkEmittedFile path
    files := one && files
  let ⟨t, sound⟩ ← callsRuns dir count
  IO.println s!"random programs: {t.agreed}/{count} give the same 8 bytes and exit code on the processor, the machine model and the meaning; longest {t.longest} machine steps"
  IO.println s!"  calls with up to 6 arguments, more than 6, reference counts, closures, tail calls, constants, others: {t.kinds}"
  IO.println s!"  {t.emitted.describe}"
  for w in (t.failed ++ t.emitted.wrong).toList.take 10 do IO.println s!"  FAIL {w}"
  if h : t.failed = #[] ∧ files = true ∧ t.emitted.wrong.isEmpty = true then return ⟨0, fun _ => sound h.1⟩
  else return ⟨1, fun e => absurd e (by decide)⟩

end Martel.SemanticsRun

def main (args : List String) : IO UInt32 := do
  if let "selftest" :: dir :: lirs := args then return ← Martel.SemanticsRun.selfTest dir lirs
  if let "calls" :: dir :: count :: lirs := args then return (← Martel.SemanticsRun.callsTest dir (count.toNat?.getD 0) lirs).val
  match Martel.SemanticsRun.parseOptions {} args with
  | .ok o =>
    if o.lir.isEmpty then
      IO.eprintln "usage: martel-semantics <in.lir> [--allocated | --machine | --meaning] [--auto-hooks] [--seed N] [--steps N] [--memory BYTES] [--stack BYTES] [--env K=V] [--verbose] [-- args...]\n       martel-semantics selftest DIR [in.lir...]\n       martel-semantics calls DIR COUNT [in.lir...]"
      return 2
    Martel.SemanticsRun.execute o
  | .error e =>
    IO.eprintln e
    return 2
