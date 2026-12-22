import Martel.RegAlloc

namespace Martel.Ir

abbrev Owners := Array Nat

def badCell : Nat := 0xFFFFFFFF
def slotCell : Nat := 16

def gprCallerSaved : Array Nat := #[0, 1, 2, 6, 7, 8, 9, 10, 11]
def gprCallerHomes : Array Nat := #[1, 6, 7, 8, 9, 10]

def Allocation.needsFp (a : Allocation) (func : IrFunc) : Bool := a.hasVecSpill || func.params.size > 6

def IrFunc.slotBase (func : IrFunc) : Nat := alignUp func.stackBytes.toNat 8

def Allocation.savesGpr (a : Allocation) (func : IrFunc) (r : UInt8) : Bool :=
  a.usedCalleeGprs.contains r || (a.needsFp func && r == 5)

def Allocation.gprHome (a : Allocation) (func : IrFunc) (r : UInt8) : Bool :=
  gprCallerHomes.contains r.toNat ||
    (gprCallee6.contains r && a.usedCalleeGprs.contains r && !(a.needsFp func && r == 5))

def slotFits (func : IrFunc) (a : Allocation) (off size : Nat) : Bool :=
  off % 8 == 0 && func.slotBase ≤ off && off + size ≤ a.frameBytes

def IrFunc.usesVectors (func : IrFunc) : Bool := func.vregClasses.any (· != .gpr)

def vecCell (func : IrFunc) (a : Allocation) : Nat := slotCell + (a.frameBytes - func.slotBase) / 8

def locCell (func : IrFunc) (a : Allocation) (cls : RegClass) (loc : Loc) : Nat :=
  match cls, loc with
  | .gpr, .reg r => if a.gprHome func r then 2 * r.toNat else badCell
  | .vec, .reg r => if r < 14 then 2 * (vecCell func a + r.toNat) else badCell
  | .mask, .reg r => if 1 ≤ r && r < 7 then 2 * (vecCell func a + 32 + r.toNat) else badCell
  | .vec, .spill off =>
    if a.hasVecSpill && slotFits func a off 64 then 2 * (slotCell + (off - func.slotBase) / 8) + 1 else badCell
  | _, .spill off => if slotFits func a off 8 then 2 * (slotCell + (off - func.slotBase) / 8) else badCell

def cellCount (func : IrFunc) (a : Allocation) : Nat := vecCell func a + if func.usesVectors then 40 else 0

def locCells (func : IrFunc) (a : Allocation) : Array Nat :=
  Array.ofFn (n := func.nVRegs) fun v => locCell func a (arrGetD func.vregClasses v.val .gpr) (arrGetD a.locs v.val (.reg 0))

structure CheckCtx where
  rc : Option RtStubs
  args : CallArgs
  cells : Array Nat
  empty : Owners
  vecCells : List Nat

def rejectOwners (o : Owners) : Owners := aset o 0 1

@[inline] def rejected (o : Owners) : Bool := arrGetD o 0 1 != 0

@[inline] def claimCell (v c : Nat) (o : Owners) : Owners :=
  let x := arrGetD o c (v + 2)
  if x == v + 1 then o else if x == 0 then aset o c (v + 1) else rejectOwners o

@[inline] def releaseCell (v c : Nat) (o : Owners) : Owners :=
  let x := arrGetD o c (v + 2)
  if x == 0 then o else if x == v + 1 then aset o c 0 else rejectOwners o

def overCells (f : Nat → Owners → Owners) (c : Nat) : Nat → Owners → Owners
  | 0, o => o
  | n + 1, o => overCells f (c + 1) n (f c o)

@[inline] def overVReg (cells : Array Nat) (f : Nat → Nat → Owners → Owners) (v : VReg) (o : Owners) : Owners :=
  let code := arrGetD cells v.idx badCell
  if code == badCell then rejectOwners o
  else if code % 2 == 0 then f v.idx (code / 2) o
  else overCells (f v.idx) (code / 2) 8 o

@[inline] def requireFree (c : Nat) (o : Owners) : Owners := if arrGetD o c 1 == 0 then o else rejectOwners o

def requireFreeList : List Nat → Owners → Owners
  | [], o => o
  | c :: cs, o => requireFreeList cs (requireFree c o)

def callFreeCells : List Nat := [1, 6, 7, 8, 9, 10]

def mergeGo (a : Owners) (i : Nat) (o : Owners) : Owners :=
  if h : i < a.size then
    let x := a[i]
    if x == 0 then mergeGo a (i + 1) o
    else
      let y := arrGetD o i 0
      if y == x then mergeGo a (i + 1) o
      else if y == 0 then mergeGo a (i + 1) (aset o i x)
      else rejectOwners o
  else o
  termination_by a.size - i

def ownersBeforeControl (cx : CheckCtx) (cert : Array Owners) (inst : Inst) (o : Owners) : Owners :=
  match inst with
  | .jmp t => arrGetD cert t.toNat #[]
  | .branchICmp _ _ _ t | .branchICmpImm _ _ _ t | .branchTestImm _ _ _ t =>
    let a := arrGetD cert t.toNat #[]
    if a.size == o.size then mergeGo a 0 o else rejectOwners o
  | .ret _ | .tailCall .. => cx.empty
  | _ => o

def ownersBeforeWrite (cx : CheckCtx) (inst : Inst) (o : Owners) : Owners :=
  let d := inst.defV
  let o := if d.isSome then overVReg cx.cells releaseCell d o else o
  if isCallClobber cx.rc inst then
    let o := requireFreeList callFreeCells o
    if !cx.vecCells.isEmpty && isVecClobber inst then requireFreeList cx.vecCells o else o
  else if isScratchClob inst then requireFree 1 o
  else o

def ownersBefore (cx : CheckCtx) (cert : Array Owners) (inst : Inst) (o : Owners) : Owners :=
  inst.foldUsesRw true cx.args (ownersBeforeWrite cx inst (ownersBeforeControl cx cert inst o))
    fun o v => overVReg cx.cells claimCell v o

def ownersEqGo (a b : Owners) (i : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => arrGetD a i 0 == arrGetD b i 0 && ownersEqGo a b (i + 1) n

def ownersEq (a b : Owners) : Bool := a.size == b.size && ownersEqGo a b 0 a.size

def certOwners (cert : Array Owners) (id : UInt32) : Owners := arrGetD cert id.toNat #[]

def ownersAtEntry (cx : CheckCtx) (cert : Array Owners) (insts : Array Inst) : Nat → Owners → Owners
  | 0, o => o
  | i + 1, o =>
    let inst := arrGetD insts i .fence
    match inst with
    | .label id => if ownersEq o (certOwners cert id) then ownersAtEntry cx cert insts i o else #[]
    | _ => ownersAtEntry cx cert insts i (ownersBefore cx cert inst o)

structure Segment where
  label : Nat
  first : Nat
  stop : Nat
  reads : Array Nat
  deriving Inhabited

def segmentsGo (insts : Array Inst) (i : Nat) (cur : Segment) (out : Array Segment) : Array Segment :=
  if h : i < insts.size then
    match insts[i] with
    | .label id =>
      let last := arrGetD insts (i - 1) .fence
      let cur := if i > 0 && (last.isJmp || last.isExitLike) then cur else { cur with reads := cur.reads.push id.toNat }
      segmentsGo insts (i + 1) { label := id.toNat, first := i + 1, stop := i + 1, reads := #[] }
        (out.push { cur with stop := i })
    | inst =>
      segmentsGo insts (i + 1) (if inst.isBranch then { cur with reads := cur.reads.push inst.branchTargetD.toNat } else cur) out
  else out.push { cur with stop := insts.size }
  termination_by insts.size - i

def ownersBack (cx : CheckCtx) (cert : Array Owners) (insts : Array Inst) (first : Nat) : Nat → Owners → Owners
  | 0, o => o
  | n + 1, o => ownersBack cx cert insts first n (ownersBefore cx cert (arrGetD insts (first + n) .fence) o)

structure Solver where
  cert : Array Owners
  changedAt : Array Nat
  doneAt : Array Nat
  clock : Nat
  again : Bool

def solvePass (cx : CheckCtx) (insts : Array Inst) (segs : Array Segment) : Nat → Solver → Solver
  | 0, s => s
  | k + 1, s =>
    let seg := arrGetD segs (k + 1) default
    let done := arrGetD s.doneAt k 0
    if done != 0 && !seg.reads.any (fun t => arrGetD s.changedAt t 0 > done) then solvePass cx insts segs k s
    else
      let start := if k + 2 < segs.size then arrGetD s.cert (arrGetD segs (k + 2) default).label cx.empty else cx.empty
      let o := ownersBack cx s.cert insts seg.first (seg.stop - seg.first) start
      let clock := s.clock + 1
      let doneAt := aset s.doneAt k clock
      if ownersEq o (arrGetD s.cert seg.label #[]) then solvePass cx insts segs k { s with doneAt, clock }
      else
        solvePass cx insts segs k
          { cert := aset s.cert seg.label o, changedAt := aset s.changedAt seg.label (clock + 1), doneAt, clock := clock + 1, again := true }

def solveGo (cx : CheckCtx) (insts : Array Inst) (segs : Array Segment) : Nat → Solver → Array Owners
  | 0, s => s.cert
  | fuel + 1, s =>
    let s := solvePass cx insts segs (segs.size - 1) { s with again := false }
    if s.again then solveGo cx insts segs fuel s else s.cert

def solveOwners (cx : CheckCtx) (insts : Array Inst) (nLabels : Nat) : Array Owners :=
  let segs := segmentsGo insts 0 { label := 0, first := 0, stop := 0, reads := #[] } #[]
  solveGo cx insts segs (insts.size + 2)
    { cert := arrReplicate nLabels cx.empty, changedAt := arrReplicate nLabels 0,
      doneAt := arrReplicate segs.size 0, clock := 0, again := false }

def paramsDisjoint (cells : Array Nat) (params : List (VReg × Ty)) (o : Owners) : Owners :=
  match params with
  | [] => o
  | (v, _) :: rest => paramsDisjoint cells rest (overVReg cells claimCell v o)

def distinctGprs : List UInt8 → Bool
  | [] => true
  | r :: rs => gprCallee6.contains r && !rs.contains r && distinctGprs rs

def checkCtx (rc : Option RtStubs) (func : IrFunc) (a : Allocation) : CheckCtx :=
  { rc, args := func.callArgs, cells := locCells func a, empty := arrReplicate (cellCount func a) 0,
    vecCells := if func.usesVectors then (List.range 40).map (· + vecCell func a) else [] }

def checkAllocation (rc : Option RtStubs) (func : IrFunc) (a : Allocation) : Bool :=
  let cx := checkCtx rc func a
  let cert := solveOwners cx func.insts a.maxLbl
  func.nVRegs < 4294967296 && a.locs.size == func.nVRegs && distinctGprs a.usedCalleeGprs.toList &&
    !(a.needsFp func && a.usedCalleeGprs.contains 5) &&
    !rejected (paramsDisjoint cx.cells func.params.toList (ownersAtEntry cx cert func.insts func.insts.size cx.empty))

def rejectedAt (cx : CheckCtx) (cert : Array Owners) (insts : Array Inst) : Nat → Owners → Option Nat
  | 0, _ => none
  | i + 1, o =>
    let o := match arrGetD insts i .fence with
      | .label id => if ownersEq o (certOwners cert id) then o else #[]
      | inst => ownersBefore cx cert inst o
    if rejected o then some i else rejectedAt cx cert insts i o

def rejectionMessage (rc : Option RtStubs) (func : IrFunc) (a : Allocation) (fidx : Nat) (name : String) : String :=
  let cx := checkCtx rc func a
  let place := match rejectedAt cx (solveOwners cx func.insts a.maxLbl) func.insts func.insts.size cx.empty with
    | some pc => s!"at instruction {pc}"
    | none => "at function entry"
  s!"register allocation check failed for {name} (fn #{fidx}) {place}: a live value would be lost, or a value has no usable location"

def vectorPathMessage : String :=
  "reference-count check failed: the decrement path reaches a function that uses vector registers or an indirect call"

def callsIndirectly : Inst → Bool
  | .indirectCall .. | .spawnThread .. => true
  | _ => false

def usesVectorOrFloat : Inst → Bool
  | .ibin _ op _ _ => match op with
    | .fadd64 | .fsub64 | .fmul64 | .fdiv64 | .flt64 => true
    | _ => false
  | .un _ .cvtI64F64 _ => true
  | _ => false

def directCallees (insts : Array Inst) : List FnId :=
  insts.toList.filterMap fun
    | .call _ _ target _ _ | .tailCall target _ _ => some target
    | _ => none

def keepsVectorsGo (funcs : Array IrFunc) : Nat → List FnId → Array Bool → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, f :: rest, seen =>
    if arrGetD seen f.toNat false then keepsVectorsGo funcs fuel rest seen
    else
      let func := arrGetD funcs f.toNat {}
      if func.usesVectors || func.insts.any fun i => callsIndirectly i || usesVectorOrFloat i then false
      else
        let callees := directCallees func.insts
        keepsVectorsGo funcs fuel (callees ++ rest) (arrSet seen f.toNat true)

def rcKeepsVectors (funcs : Array IrFunc) (rc : Option RtStubs) : Bool :=
  match rc with
  | some stubs => keepsVectorsGo funcs (funcs.size * 1024 + 1024) [stubs.inc, stubs.dec] (arrReplicate funcs.size false)
  | none => true

end Martel.Ir
