import Martel.Emit
import Martel.Semantics.Allocation
import Martel.Semantics.Calls.Machine

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

def movesGo (scratch : UInt8) : Nat → Array (UInt8 × UInt8) → Nat → List Op
  | 0, _, _ => []
  | _ + 1, _, 0 => []
  | fuel + 1, todo, n =>
    match findFreeMove todo n 0 n with
    | some i =>
      let (d, s) := arrGetD todo i (0, 0)
      .mov d s :: movesGo scratch fuel (aset todo i (arrGetD todo (n - 1) (0, 0))) (n - 1)
    | none =>
      let first := (arrGetD todo 0 (0, 0)).2
      .mov scratch first :: movesGo scratch fuel (todo.map fun (d, s) => (d, if s == first then scratch else s)) n

def moveOps (moves : List (UInt8 × UInt8)) : List Op :=
  let todo := (moves.filter fun (d, s) => d != s).toArray
  movesGo gprScratchA (todo.size * 2 + 2) todo todo.size

def locOf (a : Allocation) (v : VReg) : Loc := arrGetD a.locs v.idx (.spill 0)

def argumentLoads (a : Allocation) (args : List (UInt8 × VReg)) (pushed : Nat) : List Op :=
  moveOps (args.filterMap fun (d, v) => match locOf a v with | .reg r => some (d, r) | .spill _ => none) ++
    args.filterMap fun (d, v) => match locOf a v with | .reg _ => none | .spill off => some (.load d 4 ((off : Int) + pushed))

def stackArguments (a : Allocation) (args : List VReg) (pushed : Nat) : Nat → List Op
  | k => match args with
    | [] => []
    | v :: rest => (match locOf a v with
      | .reg r => [.store 4 ((k * 8 : Nat) : Int) r]
      | .spill off => [.load gprScratchA 4 ((off : Int) + pushed), .store 4 ((k * 8 : Nat) : Int) gprScratchA]) ++
        stackArguments a rest pushed (k + 1)

def argumentsOf (func : IrFunc) (start : UInt32) (len : UInt8) : List VReg :=
  (List.range len.toNat).map fun k => (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).1

def outgoingBytes (count : Nat) : Nat := (count - 6 + (count - 6) % 2) * 8

def argumentOps (a : Allocation) (args : List VReg) : List Op :=
  let pushed := outgoingBytes args.length
  (if pushed == 0 then [] else .grow pushed :: stackArguments a (args.drop 6) pushed 0) ++
    argumentLoads a (argumentRegisters.zip args) pushed

def dropArguments (count : Nat) : List Op := if outgoingBytes count == 0 then [] else [.shrink (outgoingBytes count)]

def growBy (n : Nat) : List Op := if n == 0 then [] else [.grow n]

def prologueOps (a : Allocation) (needsFp : Bool) : List Op :=
  let saves := a.usedCalleeGprs.toList.map .push
  if needsFp then
    [.push 5, .mov 5 4] ++ saves ++ if a.hasVecSpill then .round :: growBy a.frameBytes
      else growBy (a.frameBytes + if a.usedCalleeGprs.size % 2 == 1 then 8 else 0)
  else saves ++ growBy a.frameBytes

def epilogueOps (a : Allocation) (needsFp : Bool) : List Op :=
  let restores := a.usedCalleeGprs.toList.reverse.map .pop
  if needsFp then .lea 4 5 (-(a.usedCalleeGprs.size * 8 : Int)) :: restores ++ [.pop 5]
  else (if a.frameBytes == 0 then [] else [.shrink a.frameBytes]) ++ restores

def returnOps (func : IrFunc) (a : Allocation) : List Op := epilogueOps a (a.needsFp func) ++ [.ret]

structure ParamPlaces where
  registers : Array (Loc × UInt8)
  stack : Array (Loc × Int)

def paramPlaces (func : IrFunc) (a : Allocation) : ParamPlaces where
  registers := ((func.params.toList.map fun (v, _) => locOf a v).zip argumentRegisters).toArray
  stack := ((func.params.toList.drop 6).zipIdx.map fun ((v, _), i) => (locOf a v, 16 + ((i * 8 : Nat) : Int))).toArray

def paramOps (func : IrFunc) (a : Allocation) : List Op :=
  let places := paramPlaces func a
  (places.registers.toList.filterMap fun (d, r) => match d with | .spill off => some (.store 4 off r) | .reg _ => none) ++
    moveOps (places.registers.toList.filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none) ++
    places.stack.toList.flatMap fun (d, off) => match d with
      | .reg r => [.load r 5 off]
      | .spill slot => [.load gprScratchA 5 off, .store 4 slot gprScratchA]

def entryOps (func : IrFunc) (a : Allocation) : List Op := prologueOps a (a.needsFp func) ++ paramOps func a

def returnsAtOnce (func : IrFunc) (pc : Nat) (v : VReg) : Bool :=
  match func.insts[pc + 1]? with
  | some (.ret (some (r, .gpr))) => r == v
  | _ => false

def resultOps (func : IrFunc) (a : Allocation) (pc : Nat) (dst : VReg) : List Op × Nat :=
  if dst.isNone then ([], pc + 1)
  else if returnsAtOnce func pc dst then (returnOps func a, pc + 2)
  else match locOf a dst with
    | .reg r => ([.mov r 0], pc + 1)
    | .spill off => ([.store 4 off 0], pc + 1)

def siteOps (rc : Option RtStubs) (func : IrFunc) (a : Allocation) (pc : Nat) : Option (List Op × Nat) :=
  match arrGetD func.insts pc .fence with
  | .constI64 dst val =>
    if returnsAtOnce func pc dst then some (.const 0 val :: returnOps func a, pc + 2)
    else match locOf a dst with
      | .reg r => some ([.const r val], pc + 1)
      | .spill off => some ([.const gprScratchA val, .store 4 off gprScratchA], pc + 1)
  | .call dst cls target start len =>
    match rcThunkKind rc (.call dst cls target start len) with
    | some kind =>
      match locOf a (arrGetD func.callArgs start.toNat (VReg.none, .gpr)).1 with
      | .reg r => some ([.callRc (cls == .vec) (kind == 1) r], pc + 1)
      | .spill off => some ([.load gprScratchA 4 off, .callRc (cls == .vec) (kind == 1) gprScratchA], pc + 1)
    | none =>
      let (result, next) := resultOps func a pc dst
      let isCtor := len == 1 && match rc with | some stubs => stubs.allocCtor == target | none => false
      some (argumentOps a (argumentsOf func start len) ++ [if isCtor then .callCtor else .call target] ++
        dropArguments len.toNat ++ result, next)
  | .indirectCall dst _ target start len =>
    let (result, next) := resultOps func a pc dst
    some ((match locOf a target with | .reg r => .mov gprScratchC r | .spill off => .load gprScratchC 4 off) ::
      argumentOps a (argumentsOf func start len) ++ [.callAt gprScratchC] ++ dropArguments len.toNat ++ result, next)
  | .tailCall target start len =>
    some (argumentOps a (argumentsOf func start len) ++ epilogueOps a (a.needsFp func) ++ [.jump target], pc + 1)
  | .ret none => some (returnOps func a, pc + 1)
  | .ret (some (v, _)) =>
    some ((match locOf a v with | .reg r => .mov 0 r | .spill off => .load 0 4 off) :: returnOps func a, pc + 1)
  | _ => none

def assemble (p : Program) (allocations : Allocations) (entry : IrFunc → Allocation → List Op)
    (site : IrFunc → Allocation → Nat → Option (List Op × Nat)) (helpers : Option RtStubs → Helpers := martelHelpers) : Code where
  allocations
  entry f := entry (p.func f) (arrGetD allocations f.toNat default)
  site f pc := site (p.func f) (arrGetD allocations f.toNat default) pc
  helpers := helpers p.rc

def martelAllocations (p : Program) : Allocations := p.funcs.map (allocate p.rc)

def martelCalls (p : Program) : Option Code := some (assemble p (martelAllocations p) entryOps (siteOps p.rc))

def Op.emit (over : Nat → Nat) : Op → AsmM Unit
  | .mov d s => movRR d s
  | .const d v => movImmI64 d v
  | .load d b off => movRM64 d (Mem.at b off)
  | .store b off s => movMR64 (Mem.at b off) s
  | .lea d b off => leaM d (Mem.at b off)
  | .push r => X86.push r
  | .pop r => X86.pop r
  | .grow n => subRI 4 n
  | .shrink n => addRI 4 n
  | .round => andRI 4 (-64)
  | .call f => callFunc f
  | .callAt r => callR r
  | .jump f => jmpFunc f
  | .ret => X86.ret
  | .callRc unlessTagged dec r => do
    if unlessTagged then
      testRI r 1
      emitList [0x75, 5]
    callLabel (rtRc + (if dec then 16 else 0) + r.toNat).toUInt32
  | .callCtor => callLabel rtActor.toUInt32
  | .skipNull r n => do
    testRR r r
    emit2 0x74 (over n).toUInt8
  | .skipCount dec r free last => do
    memOp false [0x83] 7 (Mem.at r 0)
    X86.emit (if dec then 1 else 0)
    if dec then
      emit2 0x72 (2 + over free).toUInt8
      emit2 0x74 (over last).toUInt8
    else emit2 0x74 (over free).toUInt8
  | .skipThreads flag n => do
    cmpRipI8 true .bss flag 0
    emit2 0x75 (over n).toUInt8
  | .count dec r => memOp false [0xff] (if dec then 1 else 0) (Mem.at r 0)
  | .countLocked r => do
    X86.emit 0xf0
    memOp false [0xff] 0 (Mem.at r 0)
  | .jumpSlow => jmpLabel (rtRcSlow + 1).toUInt32
  | .low32 d s => movRR32 d s
  | .shiftRight r n => shrRI r n.toUInt8
  | .lowByte d s => movzxRR 0xb6 d s

def Op.bytes (op : Op) : Nat :=
  match op.emit (fun _ => 0) (Asm.new rtLabelCount 1) with
  | .ok _ a => a.code.data.size
  | .error .. => 0

def emitOps : List Op → AsmM Unit
  | [] => pure ()
  | op :: rest => do
    op.emit fun n => ((rest.take n).map Op.bytes).sum
    emitOps rest

def Emits {α : Type} (real : AsmM α) (ops : List Op) (result : α → Prop) : Prop :=
  ∀ before : Asm, ∃ x after model, real before = .ok x after ∧ emitOps ops before = .ok () model ∧
    after.code.data = model.code.data ∧ after.fixups = model.fixups ∧ after.base = model.base ∧ result x

def callable (func : IrFunc) : Bool :=
  func.params.all (·.2.regClass == .gpr) && decide (func.params.toList.map (·.1.id)).Nodup &&
    func.stackBytes.toNat ≤ 0x1000000 && func.nVRegs ≤ 0x100000 &&
    func.insts.all fun
      | .call _ _ _ start len | .indirectCall _ _ _ start len =>
        (List.range len.toNat).all fun k => (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).2 == .gpr
      | .tailCall _ start len =>
        len ≤ 6 && (List.range len.toNat).all fun k => (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).2 == .gpr
      | _ => true

def helperBlocks (helpers : Helpers) (used : UInt64) : List (Nat × List Op) :=
  ((List.range 32).filterMap fun k =>
      if used &&& ((1 : UInt64) <<< k.toUInt64) != 0 then some (rtRc + k, helpers.rc (16 ≤ k) (k % 16).toUInt8) else none) ++
    (if used &&& ((1 : UInt64) <<< 32) != 0 then [(rtActor, helpers.ctor)] else []) ++
    if (used >>> 16) &&& 0xffff != 0 then [(rtRcSlow + 1, helpers.slow)] else []

def emitBlocks (blocks : List (Nat × List Op)) : AsmM Unit := blocks.forM fun (name, ops) => do label name; emitOps ops

def HelpersEmitted (stubs : RtStubs) (used : UInt64) (blocks : List (Nat × List Op)) : Prop :=
  ∀ before : Asm, before.rtLabels.size = rtLabelCount → ∃ after model, emitRtStubs stubs used before = .ok () after ∧
    emitBlocks blocks before = .ok () model ∧ after.code.data = model.code.data ∧ after.fixups = model.fixups ∧
    after.base = model.base ∧ after.rtLabels = model.rtLabels

def EmittedByMartel : Prop :=
  (∀ stubs used, HelpersEmitted stubs used (helperBlocks (martelHelpers (some stubs)) used)) ∧
  ∀ (rc : Option RtStubs) (func : IrFunc), callable func = true → checkAllocation rc func (allocate rc func) = true →
    let a := allocate rc func
    let places := paramPlaces func a
    (∀ flags, Emits (emitFuncPass { func with insts := #[] } a rc (a.needsFp func) places.registers places.stack flags)
      (entryOps func a) fun _ => True) ∧
    ∀ pc ops next flags, siteOps rc func a pc = some (ops, next) →
      Emits (emitOneInst func a rc (a.needsFp func) pc noSpill none flags) ops fun out => out.1 = next

def Program.small (p : Program) : Bool := p.funcs.size ≤ 0x200000 && p.funcs.all (·.insts.size ≤ 0x4000000)

def incFunction (flag : UInt32) : Array Inst := #[
  .branchICmpImm .eq ⟨0⟩ 0 0, .branchTestImm ⟨0⟩ 1 false 0, .load ⟨2⟩ .u32 { base := ⟨0⟩ }, .branchICmpImm .eq ⟨2⟩ 0 0,
  .leaBss ⟨3⟩ flag, .load ⟨4⟩ .i64 { base := ⟨3⟩ }, .branchICmpImm .ne ⟨4⟩ 0 1,
  .ibin ⟨5⟩ .add ⟨2⟩ ⟨1⟩, .store .u32 { base := ⟨0⟩ } ⟨5⟩, .ret none,
  .label 1, .mov ⟨6⟩ ⟨1⟩ false, .atomicAdd { base := ⟨0⟩ } ⟨6⟩, .label 0, .ret none]

def decFunctionStart (flag : UInt32) : Array Inst := #[
  .label 0, .branchICmpImm .eq ⟨0⟩ 0 1, .branchTestImm ⟨0⟩ 1 false 1, .load ⟨2⟩ .u8 { base := ⟨0⟩, disp := 7 },
  .load ⟨3⟩ .u32 { base := ⟨0⟩ }, .branchICmpImm .eq ⟨3⟩ 0 1,
  .leaBss ⟨4⟩ flag, .load ⟨5⟩ .i64 { base := ⟨4⟩ }, .branchICmpImm .ne ⟨5⟩ 0 3, .branchICmp .ule ⟨3⟩ ⟨1⟩ 2,
  .ibin ⟨6⟩ .sub ⟨3⟩ ⟨1⟩, .store .u32 { base := ⟨0⟩ } ⟨6⟩, .ret none]

def Program.opensWith (p : Program) (f : FnId) (start : Array Inst) (back : UInt32) : Bool :=
  let func := p.func f
  let out := arrGetD (arrGetD p.labels f.toNat #[]) back.toNat func.insts.size
  func.params.toList.map (·.1) == [⟨0⟩, ⟨1⟩] && func.stackBytes == 0 && func.insts.toList.take start.size == start.toList &&
    func.insts[out]? == some (.label back) && func.insts[out + 1]? == some (.ret none)

def Program.countsAsUsual (p : Program) : Bool :=
  let calls (kind : UInt8) := p.funcs.any (·.insts.any (rcThunkKind p.rc · == some kind))
  match p.rc with
  | none => true
  | some stubs =>
    (!calls 0 || p.opensWith stubs.inc (incFunction stubs.mtBss) 0 && (p.func stubs.inc).insts.size == 15) &&
      (!calls 1 || p.opensWith stubs.dec (decFunctionStart stubs.mtBss) 1)

structure Supported (p : Program) : Prop where
  small : p.small = true
  callable : p.funcs.all callable = true
  accepted : checkProgram p (martelAllocations p) = true
  counts : p.countsAsUsual = true

def mostArguments (p : Program) : Nat :=
  p.funcs.foldl (fun n func => func.insts.foldl (fun n inst => match inst with
    | .call _ _ _ _ len | .indirectCall _ _ _ _ len => max n len.toNat
    | _ => n) n) 0

def frameRoom (p : Program) (f : FnId) : Nat :=
  outgoingBytes (mostArguments p) + (p.func f).stackBytes.toNat + 128 * (p.func f).nVRegs + 400

structure FairStack (p : Program) (l : Launch) (c : Choice) : Prop where
  full : ∀ top f, c.stack top f = none → top < l.memory.stackLow + frameRoom p f
  near : ∀ top f base, c.stack top f = some base → top ≤ base + frameRoom p f

structure GoodLaunch (l : Launch) : Prop where
  arguments : l.args.size ≤ 6
  low : l.memory.stackLow % 4096 = 0 ∧ 0 < l.memory.stackLow
  top : l.stackTop % 16 = 0 ∧ l.memory.stackLow ≤ l.stackTop ∧ l.stackTop ≤ l.memory.stackHigh ∧ l.memory.stackHigh < 2 ^ 64
  frames : ∀ frame ∈ l.memory.frames, l.stackTop ≤ frame.1 ∧ frame.2 ≤ l.memory.stackHigh
  pages : ∀ r ∈ l.memory.regions, ∀ page ∈ r.pages, page.size = 0 ∨ page.size = pageBytes
  separate : ∀ i j, ∀ hi : i < l.memory.regions.size, ∀ hj : j < l.memory.regions.size, i ≠ j →
    l.memory.regions[i].overlaps l.memory.regions[j].base l.memory.regions[j].size = false
  stack : ∃ i, ∃ h : i < l.memory.regions.size,
    l.memory.regions[i].base = l.memory.stackLow ∧ l.memory.regions[i].size = l.memory.stackHigh - l.memory.stackLow ∧
    l.memory.regions[i].writable = true ∧
    l.memory.regions[i].size ≤ l.memory.regions[i].pages.size * pageBytes ∧
    (∀ page ∈ l.memory.regions[i].pages, page.size = 0 ∨ page.size = pageBytes) ∧
    ∀ j, ∀ h : j < l.memory.regions.size, j ≠ i →
      l.memory.regions[j].overlaps l.memory.stackLow (l.memory.stackHigh - l.memory.stackLow) = false

def ReturnWords.Distinct (words : ReturnWords) (code : Code) (main : FnId) : Prop :=
  ∀ block i op, (code.ops main block)[i]? = some op → op.returns = true →
    words.place (words.word ⟨block, i + 1⟩) = some ⟨block, i + 1⟩

def PreservedAt (align : Nat) (p : Program) (code : Code) (words : ReturnWords) (l : Launch) : Prop :=
  ∀ b, (machine p code words l).Behaves (fun _ => True) b →
    (∃ b', (meaning align p l).Behaves (FairStack p l) b' ∧ b.Shows b') ∨
    ∃ before why, (meaning align p l).Behaves (FairStack p l) (.stops before (.stuck why)) ∧ b.Reaches before

def PreservedFor (align : Nat) (compile : Program → Option Code) (p : Program) : Prop :=
  ∃ code, compile p = some code ∧ (∀ main, ∃ words : ReturnWords, words.Distinct code main) ∧
    ∀ (words : ReturnWords) (l : Launch), words.Distinct code l.main → GoodLaunch l → PreservedAt align p code words l

def CallsPreserved (align : Nat) (compile : Program → Option Code) : Prop := ∀ p, Supported p → PreservedFor align compile p

def CallsPreserveBehaviour : Prop := EmittedByMartel ∧ CallsPreserved 8 martelCalls

end Martel.Semantics
