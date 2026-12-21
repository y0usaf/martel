import Martel.Compat
import Martel.Ir
import Martel.Bits

namespace Martel.Ir


def gprScratchA : UInt8 := 0
def gprScratchB : UInt8 := 2
def gprScratchC : UInt8 := 11
def vecScratchA : UInt8 := 30
def vecScratchB : UInt8 := 31
def maskScratch : UInt8 := 7

def gprCallee6 : Array UInt8 := #[3, 5, 12, 13, 14, 15]
def bit (i : Nat) : UInt64 := (1 : UInt64) <<< i.toUInt64
def gprCallee5Mask : UInt64 := bit 3 ||| bit 12 ||| bit 13 ||| bit 14 ||| bit 15
def gprCallee6Mask : UInt64 := gprCallee5Mask ||| bit 5
def gprCallerMask : UInt64 := bit 1 ||| bit 6 ||| bit 7 ||| bit 8 ||| bit 9 ||| bit 10
def vecMask : UInt64 := bit 14 - 1
def maskMask : UInt64 := 0x7e
def depthWeights : Array Nat := #[1, 10, 100, 1000, 10000, 100000, 1000000]
def abiGprArgs : Array UInt8 := #[7, 6, 2, 1, 8, 9]
def syscallArgs : Array UInt8 := #[7, 6, 2, 10, 8, 9]
def noPos : Nat := 0xFFFFFFFF
def noHint : UInt8 := 0xFF
def u32Max : Nat := 0xFFFFFFFF

inductive Loc where
  | reg (r : UInt8)
  | spill (off : Nat)
  deriving BEq, Inhabited, Repr

structure Allocation where
  locs : Array Loc
  usedCalleeGprs : Array UInt8
  frameBytes : Nat
  hasVecSpill : Bool
  maxLbl : Nat
  gprSlots : Nat
  vecSpillBytes : Nat
  deriving Inhabited, Repr

def isCallClobber (rc : Option RtStubs) (i : Inst) : Bool :=
  if rc.isSome && (rcThunkKind rc i).isSome then false else
  match i with
  | .call .. | .indirectCall .. | .syscall .. | .spawnThread .. | .clockNs _ | .mmapAnon .. | .munmap ..
  | .printI64 _ | .printF64 _ | .printStr .. | .printHexBytes .. | .sha256Blocks .. | .memsetU8 .. | .exit _ => true
  | _ => false

def isScratchClob : Inst → Bool
  | .idivModConst .. => true
  | .ibin _ op _ _ => match op with
    | .shl | .shr | .ushr => true
    | _ => false
  | _ => false

def isVecClobber : Inst → Bool
  | .call .. | .indirectCall .. | .spawnThread .. | .printI64 _ | .printF64 _ | .printStr .. | .printHexBytes ..
  | .sha256Blocks .. | .exit _ => true
  | _ => false

structure VInfo where
  weight : Nat := 0
  start : Nat := noPos
  stop : Nat := 0
  nAcc : Nat := 0
  hint : UInt8 := noHint
  isParam : Bool := false
  copyHint : VReg := VReg.none
  deriving Inhabited

def VInfo.touch (inf : VInfo) (pos : Nat) : VInfo :=
  { inf with start := if pos < inf.start then pos else inf.start, stop := if pos > inf.stop then pos else inf.stop }

def VInfo.access (inf : VInfo) (w pos : Nat) : VInfo :=
  { weight := Nat.min (inf.weight + w) u32Max, start := if pos < inf.start then pos else inf.start,
    stop := if pos > inf.stop then pos else inf.stop, nAcc := inf.nAcc + 1, hint := inf.hint,
    isParam := inf.isParam, copyHint := inf.copyHint }

def setCopyHint (info : Array VInfo) (d s : VReg) : Array VInfo :=
  match info[d.idx]? with
  | some inf => if inf.copyHint.isNone then aset info d.idx { inf with copyHint := s } else info
  | none => info

def setHint (info : Array VInfo) (v : VReg) (h : UInt8) : Array VInfo :=
  match info[v.idx]? with
  | some inf => if inf.hint == noHint then aset info v.idx { inf with hint := h } else info
  | none => info

def swapRemove {α : Type} [Inhabited α] (a : Array α) (i : Nat) : Array α × α :=
  let x := a.getD i default
  if i + 1 == a.size then (a.pop, x) else ((aset a i (arrGetD a (a.size - 1) default)).pop, x)

structure Act where
  s : Nat
  e : Nat
  r : Nat
  pr : UInt8
  w : Nat
  deriving Inhabited

structure SpillState where
  cursor : Nat := 0
  gslots : Nat := 0
  hasVecSpill : Bool := false
  free : Array (Nat × Nat) := #[]
  active : Array (Nat × Nat) := #[]
  minEnd : Nat := 0xFFFFFFFF
  deriving Inhabited

def alignUp (x a : Nat) : Nat := (x + a - 1) / a * a

def findIdxGo {α : Type} (a : Array α) (p : α → Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | f + 1 =>
    if h : i < a.size then
      if p a[i] then some i else findIdxGo a p (i + 1) f
    else none

def findIdx? {α : Type} (a : Array α) (p : α → Bool) : Option Nat := findIdxGo a p 0 a.size

def SpillState.alloc (st : SpillState) (cls : RegClass) (s e : Nat) (pref : Loc) : Nat × SpillState :=
  match cls with
  | .vec =>
    let o := alignUp st.cursor 64
    (o, { st with hasVecSpill := true, cursor := o + 64 })
  | .mask =>
    let o := alignUp st.cursor 8
    (o, { st with cursor := o + 8 })
  | .gpr =>
    let p := match findIdx? st.free (fun (fe, fo) => fe ≤ s && pref == .spill fo) with
      | some p => some p
      | none => findIdx? st.free (fun (fe, _) => fe ≤ s)
    let (o, st) := match p with
      | some p => let (fr, x) := swapRemove st.free p; (x.2, { st with free := fr })
      | none => (st.gslots, { st with gslots := st.gslots + 1 })
    (o, { st with active := st.active.push (e, o), minEnd := Nat.min st.minEnd e })

def expireActive (s : Nat) : Nat → Array Act → Nat → UInt64 → Nat → Array Act × UInt64 × Nat
  | 0, act, _, used, nm => (act, used, nm)
  | f + 1, act, ai, used, nm =>
    match act[ai]? with
    | none => (act, used, nm)
    | some a =>
      if a.e > s || (a.e == 0 && s == 0) then expireActive s f act (ai + 1) used (Nat.min nm a.e)
      else
        let (act, _) := swapRemove act ai
        expireActive s f act ai (used &&& u64Not ((1 : UInt64) <<< a.pr.toUInt64)) nm

def releaseSpills (s : Nat) : Nat → SpillState → Nat → SpillState
  | 0, st, _ => st
  | f + 1, st, si =>
    match st.active[si]? with
    | none => st
    | some (se, off) =>
      if se < s || (se == s && s != 0) then
        let (act, _) := swapRemove st.active si
        releaseSpills s f { st with active := act, free := st.free.push (se, off) } si
      else releaseSpills s f st (si + 1)

def ctz (m : UInt64) : UInt8 := Id.run do
  if m == 0 then return 64
  let mut x := m
  let mut n : UInt8 := 0
  if x &&& 0xffffffff == 0 then
    n := n + 32
    x := x >>> 32
  if x &&& 0xffff == 0 then
    n := n + 16
    x := x >>> 16
  if x &&& 0xff == 0 then
    n := n + 8
    x := x >>> 8
  if x &&& 0xf == 0 then
    n := n + 4
    x := x >>> 4
  if x &&& 0x3 == 0 then
    n := n + 2
    x := x >>> 2
  if x &&& 0x1 == 0 then
    n := n + 1
  return n

def dens (w ee s : Nat) : Nat := (w <<< 16) / (ee - s + 1)

def pickVictim (cand : UInt64) (s : Nat) (vw0 : Nat) (active : Array Act) : Option Nat := Id.run do
  let mut vi : Option Nat := none
  let mut vw := vw0
  let mut ai := 0
  for a in active do
    let k := dens a.w a.e s
    if (cand &&& ((1 : UInt64) <<< a.pr.toUInt64)) != 0 && k < vw then
      vi := some ai
      vw := k
    ai := ai + 1
  return vi

structure Scan where
  info : Array VInfo
  blocks : Array (Nat × Nat) := #[]
  firstClob : Array (Option Nat) := #[]
  rawUses : Array (Nat × Nat) := #[]
  rawDefs : Array (Nat × Nat) := #[]
  isGlobal : Array Bool
  nGlobal : Nat := 0
  defStamp : Array Nat
  anyClob : Bool := false
  hasShift : Bool := false
  maxLbl : Nat := 0
  deriving Inhabited

def callArgHints (func : IrFunc) (info : Array VInfo) (st : UInt32) (len : UInt8) : Array VInfo :=
  ((func.callArgs.extract st.toNat (st.toNat + len.toNat)).foldl (fun (info, ga) (v, c) =>
    if c == .gpr then
      let h := abiGprArgs.getD ga noHint
      let info := if ga < 6 && h != gprScratchB then setHint info v h else info
      (info, ga + 1)
    else (info, ga)) (info, 0)).1

def sysArgHints (func : IrFunc) (info : Array VInfo) (st : UInt32) (len : UInt8) : Array VInfo :=
  (arrZipIdx ((func.callArgs.extract st.toNat (st.toNat + len.toNat)).extract 0 6)).foldl (fun info ((v, _), k) =>
    let h := syscallArgs.getD k noHint
    if h != gprScratchB then setHint info v h else info) info

def hintInfo (rc : Option RtStubs) (func : IrFunc) (info : Array VInfo) (inst : Inst) : Array VInfo :=
  match inst with
  | .mov d s _ | .un d _ s => setCopyHint info d s
  | .ibin d _ a _ | .ibinImm d _ a _ | .vand16F d a _ | .vxor16F d a _ => setCopyHint info d a
  | .vmask d mg .. => setCopyHint info d mg
  | .vdpbusd acc .. | .vfmadd231 acc .. | .vfnmadd231 acc .. | .vmulK16F acc .. | .vsubRK16F acc .. =>
    setCopyHint info acc acc
  | .selectICmp d _ _ _ _ f | .selectICmpImm d _ _ _ f _ => setCopyHint info d f
  | .call _ _ _ st len =>
    if rc.isSome && (rcThunkKind rc inst).isSome then info
    else callArgHints func info st len
  | .indirectCall _ _ _ st len => callArgHints func info st len
  | .tailCall _ st len => callArgHints func info st len
  | .syscall _ _ st len => sysArgHints func info st len
  | _ => info

def scanCtl (maxLbl : Nat) (inst : Inst) : Nat × Bool :=
  match inst with
  | .mov .. | .un .. | .ibin .. | .ibinImm .. | .vand16F .. | .vxor16F .. | .vmask .. | .vdpbusd ..
  | .vfmadd231 .. | .vfnmadd231 .. | .vmulK16F .. | .vsubRK16F .. | .selectICmp .. | .selectICmpImm ..
  | .call .. | .indirectCall .. | .syscall .. => (maxLbl, false)
  | .tailCall .. => (maxLbl, true)
  | .label id => (Nat.max maxLbl (id.toNat + 1), false)
  | .ret _ | .exit _ => (maxLbl, true)
  | _ =>
    match inst.branchTarget? with
    | some t => (Nat.max maxLbl (t.toNat + 1), true)
    | none => (maxLbl, false)

def scanFunc (rc : Option RtStubs) (func : IrFunc) (info0 : Array VInfo) : Scan := Id.run do
  let nV := func.nVRegs
  let mut info := info0
  let mut blocks : Array (Nat × Nat) := #[]
  let mut firstClobs : Array (Option Nat) := #[]
  let mut rawUses : Array (Nat × Nat) := #[]
  let mut rawDefs : Array (Nat × Nat) := #[]
  let mut isGlobal : Array Bool := arrReplicate nV false
  let mut nGlobal := 0
  let mut defStamp : Array Nat := arrReplicate nV 0
  let mut anyClob := false
  let mut hasShift := false
  let mut maxLbl := 0
  let mut bStart := 0
  let mut bTag := 0
  let mut firstClob : Option Nat := none
  let mut splitNext := false
  for i in [0:func.insts.size] do
    let inst := func.insts.getD i .fence
    if i > 0 && (splitNext || inst.isLabel) then
      blocks := blocks.push (bStart, i)
      firstClobs := firstClobs.push firstClob
      anyClob := anyClob || firstClob.isSome
      bStart := i
      bTag := bTag + 1
      firstClob := none
    info := hintInfo rc func info inst
    let (ml, sp) := scanCtl maxLbl inst
    maxLbl := ml
    splitNext := sp
    if isCallClobber rc inst then
      firstClob := firstClob <|> some i
    else if isScratchClob inst then
      firstClob := firstClob <|> some i
      hasShift := true
    let w := depthWeights.getD (Nat.min (func.loopDepths.getD i 0).toNat 6) 1
    let stamp := bTag + 1
    for u in inst.uses func.callArgs do
      let r := u.idx
      if r < nV then
        info := amod info r (·.access w i)
        if defStamp.getD r 0 != stamp then
          if !isGlobal.getD r true then
            isGlobal := aset isGlobal r true
            nGlobal := nGlobal + 1
          rawUses := rawUses.push (bTag, r)
    match inst.def? with
    | some d =>
      let r := d.idx
      if r < nV then
        info := amod info r (·.access w i)
        if defStamp.getD r 0 != stamp then
          defStamp := aset defStamp r stamp
          rawDefs := rawDefs.push (bTag, r)
    | none => pure ()
  blocks := blocks.push (bStart, func.insts.size)
  firstClobs := firstClobs.push firstClob
  anyClob := anyClob || firstClob.isSome
  return { info, blocks, firstClob := firstClobs, rawUses, rawDefs, isGlobal, nGlobal, defStamp,
           anyClob, hasShift, maxLbl }

def blockSuccs (func : IrFunc) (blocks : Array (Nat × Nat)) (labelBlock : HMap UInt32 Nat) : Array (Array Nat) :=
  let nb := blocks.size
  arrMap (arrZipIdx blocks) fun ((_, be), b) =>
    let last := func.insts.getD (be - 1) .fence
    match last.branchTarget? with
    | some t =>
      let s := match labelBlock.get? t with
        | some tb => #[tb]
        | none => #[]
      if !last.isJmp && b + 1 < nb && (s.isEmpty || s[0]? != some (b + 1)) then s.push (b + 1) else s
    | none => if !last.isExitLike && b + 1 < nb then #[b + 1] else #[]

def csrGroup (nKeys : Nat) (pairs : Array (Nat × Nat)) : Array Nat × Array Nat := Id.run do
  let mut cnt : Array Nat := arrReplicate (nKeys + 1) 0
  for (k, _) in pairs do
    if k < nKeys then cnt := aset cnt (k + 1) (arrGetD cnt (k + 1) 0 + 1)
  for i in [0:nKeys] do
    cnt := aset cnt (i + 1) (arrGetD cnt (i + 1) 0 + arrGetD cnt i 0)
  let mut fill := cnt
  let mut vals : Array Nat := arrReplicate (arrGetD cnt nKeys 0) 0
  for (k, v) in pairs do
    if k < nKeys then
      let pos := arrGetD fill k 0
      vals := aset vals pos v
      fill := aset fill k (pos + 1)
  return (cnt, vals)

def markAll (marks : Array Bool) (list : Array Nat) : Array Bool := Id.run do
  let mut m := marks
  for x in list do
    if !arrGetD m x true then m := aset m x true
  return m

def allocate (rc : Option RtStubs) (func : IrFunc) : Allocation := Id.run do
  let nV := func.nVRegs
  let nI := func.insts.size
  let hasVec := func.vregClasses.any (· == .vec)
  let hasMask := func.vregClasses.any (· == .mask)
  let needVec := hasVec || hasMask
  let mut info : Array VInfo := arrReplicate nV {}
  let mut gi := 0
  let mut vi := 0
  for (v, ty) in func.params do
    let h0 := info.getD v.idx {}
    let mut h := { h0 with start := 0, isParam := true }
    match ty.regClass with
    | .gpr =>
      let a := abiGprArgs.getD gi noHint
      if gi < 6 && a != gprScratchB then h := { h with hint := a }
      gi := gi + 1
    | .vec =>
      if vi < 8 then h := { h with hint := vi.toUInt8 }
      vi := vi + 1
    | .mask => pure ()
    info := aset info v.idx h
  let gprParamCount := gi
  let mut maxLbl := 0
  let mut anyClob := false
  let mut hasShift := false
  let mut clobG : Array Bool := #[]
  let mut clobV : Array Bool := #[]
  let mut clobS : Array Bool := #[]
  if nI > 0 && nV > 0 then
    let sc := scanFunc rc func info
    info := sc.info
    maxLbl := sc.maxLbl
    anyClob := sc.anyClob
    hasShift := sc.hasShift
    let nb := sc.blocks.size
    let liveOn := nb > 1 && sc.nGlobal > 0
    let mut loStart : Array Nat := #[]
    let mut loVals : Array Nat := #[]
    if liveOn then
      let labelBlock : HMap UInt32 Nat := (arrZipIdx sc.blocks).foldl (fun m ((bs, _), b) =>
        match func.insts[bs]? with
        | some (.label id) => m.insert id b
        | _ => m) {}
      let succs := blockSuccs func sc.blocks labelBlock
      let mut edges : Array (Nat × Nat) := #[]
      for b in [0:nb] do
        for t in arrGetD succs b #[] do
          edges := edges.push (t, b)
      let (predStart, predList) := csrGroup nb edges
      let (useStart, useList) := csrGroup nV (arrMap sc.rawUses fun (b, r) => (r, b))
      let (defStart, defList) := csrGroup nV (arrMap sc.rawDefs fun (b, r) => (r, b))
      let mut inMark : Array Nat := arrReplicate nb 0
      let mut outMark : Array Nat := arrReplicate nb 0
      let mut defMark : Array Nat := arrReplicate nb 0
      let mut loPairs : Array (Nat × Nat) := #[]
      let mut stack : Array Nat := #[]
      for v in [0:nV] do
        let u0 := arrGetD useStart v 0
        let u1 := arrGetD useStart (v + 1) 0
        if u0 < u1 then
          let stamp := v + 1
          let mut lo := noPos
          let mut hi := 0
          let mut touched := false
          for k in [arrGetD defStart v 0:arrGetD defStart (v + 1) 0] do
            defMark := aset defMark (arrGetD defList k 0) stamp
          for k in [u0:u1] do
            let ub := arrGetD useList k 0
            if arrGetD inMark ub 0 != stamp then
              inMark := aset inMark ub stamp
              let p := (sc.blocks.getD ub (0, 0)).1
              lo := Nat.min lo p
              hi := Nat.max hi p
              touched := true
              stack := stack.push ub
          for _ in [0:nb + 1] do
            match stack.back? with
            | none => break
            | some b =>
              stack := stack.pop
              for k in [arrGetD predStart b 0:arrGetD predStart (b + 1) 0] do
                let pb := arrGetD predList k 0
                if arrGetD outMark pb 0 != stamp then
                  outMark := aset outMark pb stamp
                  let p := (sc.blocks.getD pb (0, 0)).2 - 1
                  lo := Nat.min lo p
                  hi := Nat.max hi p
                  if (sc.firstClob.getD pb none).isSome then loPairs := loPairs.push (pb, v)
                if arrGetD inMark pb 0 != stamp && arrGetD defMark pb 0 != stamp then
                  inMark := aset inMark pb stamp
                  let p := (sc.blocks.getD pb (0, 0)).1
                  lo := Nat.min lo p
                  hi := Nat.max hi p
                  stack := stack.push pb
          if touched then
            info := amod info v fun inf => (inf.touch lo).touch hi
      let (ls, lv) := csrGroup nb loPairs
      loStart := ls
      loVals := lv
    if anyClob then
      let mut live : SparseSet := SparseSet.new nV
      for b in [0:nb] do
        let (_, be) := sc.blocks.getD b (0, 0)
        match sc.firstClob.getD b none with
        | some f0 =>
          if liveOn then
            for k in [arrGetD loStart b 0:arrGetD loStart (b + 1) 0] do
              live := live.add (arrGetD loVals k 0)
          for k in [0:be - f0] do
            let inst := func.insts.getD (be - 1 - k) .fence
            match inst.def? with
            | some d => live := live.remove d.idx
            | none => pure ()
            if !live.list.isEmpty then
              if isCallClobber rc inst then
                if clobG.isEmpty then clobG := arrReplicate nV false
                clobG := markAll clobG live.list
                if needVec && isVecClobber inst then
                  if clobV.isEmpty then clobV := arrReplicate nV false
                  clobV := markAll clobV live.list
              else if hasShift && isScratchClob inst then
                if clobS.isEmpty then clobS := arrReplicate nV false
                clobS := markAll clobS live.list
            for u in inst.uses func.callArgs do
              live := live.add u.idx
          live := live.clear
        | none => pure ()
  else if nI > 0 then
    maxLbl := 1
  let mut locs : Array Loc := arrReplicate nV (.spill 0)
  let mut usedCallee : UInt32 := 0
  let mut sp : SpillState := {}
  let classes : Array RegClass := if needVec then #[.vec, .mask, .gpr] else #[.gpr]
  for cls in classes do
    if (cls == .vec && !hasVec) || (cls == .mask && !hasMask) then continue
    let calleeMask := if !sp.hasVecSpill && gprParamCount ≤ 6 then gprCallee6Mask else gprCallee5Mask
    let allGpr := gprCallerMask ||| calleeMask
    let mut intervals : Array (Nat × Nat × Nat × Nat) := #[]
    for r in [0:nV] do
      let inf := info.getD r {}
      if (!needVec || func.vregClasses.getD r .gpr == cls) && inf.start != noPos then
        if cls != .gpr && anyClob && arrGetD clobV r false then
          let (o, sp1) := sp.alloc cls inf.start inf.stop (.reg 0)
          sp := sp1
          locs := aset locs r (.spill o)
        else
          intervals := intervals.push (inf.start, (if inf.isParam then 0 else 1), inf.stop, r)
    intervals := arrStableSort intervals fun (a1, a2, a3, a4) (b1, b2, b3, b4) =>
      a1 < b1 || (a1 == b1 && (a2 < b2 || (a2 == b2 && (a3 < b3 || (a3 == b3 && a4 < b4)))))
    let mut active : Array Act := #[]
    let mut usedMask : UInt64 := 0
    let mut minEnd := u32Max
    for (s, _, e, r) in intervals do
      let inf := info.getD r {}
      if s ≥ minEnd && !active.isEmpty then
        let (a1, u1, m1) := expireActive s (active.size + 1) active 0 usedMask u32Max
        active := a1
        usedMask := u1
        minEnd := m1
      if cls == .gpr && !sp.active.isEmpty && (sp.minEnd < s || (sp.minEnd == s && s != 0)) then
        sp := releaseSpills s (sp.active.size + 1) sp 0
        sp := { sp with minEnd := sp.active.foldl (fun m (se, _) => Nat.min m se) 0xFFFFFFFF }
      let cand : UInt64 := match cls with
        | .gpr =>
          if anyClob && arrGetD clobG r false then calleeMask
          else if hasShift && arrGetD clobS r false then allGpr &&& u64Not (bit 1 ||| bit 11)
          else allGpr
        | .vec => vecMask
        | .mask => maskMask
      let freeM := cand &&& u64Not usedMask
      let chosen : Option UInt8 :=
        if freeM != 0 then
          let hint := if inf.hint == noHint && inf.copyHint.isSome then
              match locs.getD inf.copyHint.idx (.spill 0) with
              | .reg pr => pr
              | .spill _ => inf.hint
            else inf.hint
          if hint != noHint && (freeM &&& ((1 : UInt64) <<< hint.toUInt64)) != 0 then some hint
          else if cls == .gpr && (freeM &&& gprCallerMask) != 0 then some (ctz (freeM &&& gprCallerMask))
          else some (ctz freeM)
        else none
      let mut assign := chosen
      if chosen.isNone then
        match pickVictim cand s (dens inf.weight e s) active with
        | some idx =>
          let (a1, v) := swapRemove active idx
          active := a1
          let vh := (info.getD v.r {}).copyHint
          let vp := if vh.isSome then locs.getD vh.idx (.spill 0) else .reg 0
          let (o, sp1) := sp.alloc cls v.s v.e vp
          sp := sp1
          locs := aset locs v.r (.spill o)
          usedMask := usedMask &&& u64Not ((1 : UInt64) <<< v.pr.toUInt64)
          assign := some v.pr
        | none => pure ()
      match assign with
      | some pr =>
        locs := aset locs r (.reg pr)
        if cls == .gpr && (calleeMask &&& ((1 : UInt64) <<< pr.toUInt64)) != 0 then
          usedCallee := usedCallee ||| ((1 : UInt32) <<< pr.toUInt32)
        usedMask := usedMask ||| ((1 : UInt64) <<< pr.toUInt64)
        if e < minEnd then minEnd := e
        active := active.push { s, e, r, pr, w := inf.weight }
      | none =>
        let hp := if inf.copyHint.isSome then locs.getD inf.copyHint.idx (.spill 0) else .reg 0
        let (o, sp1) := sp.alloc cls s e hp
        sp := sp1
        locs := aset locs r (.spill o)
  let calleeGprs := gprCallee6.filter fun r => (usedCallee &&& ((1 : UInt32) <<< r.toUInt32)) != 0
  let align := if sp.hasVecSpill then 64 else 16
  let gbase := alignUp func.stackBytes.toNat 8
  let vbase := if sp.cursor > 0 then alignUp (gbase + sp.gslots * 8) (if sp.hasVecSpill then 64 else 8)
    else gbase + sp.gslots * 8
  if sp.gslots > 0 || sp.cursor > 0 then
    let mut rank : Array (Nat × Nat) := arrReplicate sp.gslots (0, 0)
    for r in [0:nV] do
      match locs.getD r (.spill 0) with
      | .spill k =>
        if (info.getD r {}).start != noPos && func.vregClasses.getD r .gpr == .gpr then
          let inf := info.getD r {}
          rank := amod rank k fun (a, w) => (a + inf.nAcc, w + inf.weight)
      | .reg _ => pure ()
    let order := (Array.range sp.gslots).qsort fun a b =>
      let (ra, wa) := rank.getD a (0, 0)
      let (rb, wb) := rank.getD b (0, 0)
      ra > rb || (ra == rb && (wa > wb || (wa == wb && a < b)))
    let pos : Array Nat := (arrZipIdx order).foldl (fun p (k, i) => aset p k i) (arrReplicate sp.gslots 0)
    for r in [0:nV] do
      match locs.getD r (.spill 0) with
      | .spill k =>
        if (info.getD r {}).start != noPos then
          if func.vregClasses.getD r .gpr == .gpr then locs := aset locs r (.spill (gbase + 8 * pos.getD k 0))
          else locs := aset locs r (.spill (vbase + k))
      | .reg _ => pure ()
  return { locs, usedCalleeGprs := calleeGprs, frameBytes := alignUp (vbase + sp.cursor) align,
           hasVecSpill := sp.hasVecSpill, maxLbl, gprSlots := sp.gslots, vecSpillBytes := sp.cursor }

def Allocation.disp8Spills (a : Allocation) : Nat :=
  a.locs.foldl (fun n l => match l with
    | .spill o => if o ≤ 127 then n + 1 else n
    | .reg _ => n) 0

end Martel.Ir
