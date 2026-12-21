import Martel.Compat
import Martel.Ir
import Martel.Bits

namespace Martel.Ir


structure Block where
  start : Nat
  stop : Nat
  succs : Array Nat
  deriving Inhabited

def blockRanges (insts : Array Inst) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start := 0
  for i in [1:insts.size] do
    let prevTerm := (arrGetD insts (i - 1) .fence).isTerminator
    if prevTerm || (arrGetD insts i .fence).isLabel then
      out := out.push (start, i)
      start := i
  if insts.size > 0 then
    out := out.push (start, insts.size)
  return out

def buildBlocks (insts : Array Inst) : Array Block :=
  let ranges := blockRanges insts
  let maxId := ranges.foldl (fun mx (s, _) =>
    match insts[s]? with
    | some (.label id) => Nat.max mx (id.toNat + 1)
    | _ => mx) 0
  let dense := maxId ≤ insts.size * 4 + 64
  let labelsD : Array Nat := if !dense then #[] else Id.run do
    let mut d : Array Nat := arrReplicate maxId 0
    for bi in [0:ranges.size] do
      match insts[(arrGetD ranges bi (0, 0)).1]? with
      | some (.label id) => d := aset d id.toNat (bi + 1)
      | _ => pure ()
    return d
  let labelsH : HMap UInt32 Nat := if dense then {} else (arrZipIdx ranges).foldl (fun m ((s, _), bi) =>
    match insts[s]? with
    | some (.label id) => m.insert id bi
    | _ => m) {}
  let look : UInt32 → Array Nat := fun t =>
    if dense then
      let b := arrGetD labelsD t.toNat 0
      if b == 0 then #[] else #[b - 1]
    else match labelsH.get? t with
      | some b => #[b]
      | none => #[]
  arrMap (arrZipIdx ranges) fun ((s, e), bi) =>
    let last := arrGetD insts (e - 1) .fence
    let hasNext := bi + 1 < ranges.size
    let succs : Array Nat :=
      match last with
      | .jmp t => look t
      | _ =>
        match last.branchTarget? with
        | some t =>
          let a := look t
          if hasNext then a.push (bi + 1) else a
        | none => if last.isExitLike then #[] else if hasNext then #[bi + 1] else #[]
    { start := s, stop := e, succs }

def compactRemove (f : IrFunc) (dead : Array Bool) : IrFunc := Id.run do
  let n := f.insts.size
  let mut insts : Array Inst := Array.mkEmpty n
  let mut depths : Array UInt8 := Array.mkEmpty n
  for i in [0:n] do
    if !arrGetD dead i false then
      insts := insts.push (arrGetD f.insts i .fence)
      depths := depths.push (arrGetD f.loopDepths i 0)
  return { f with insts, loopDepths := depths }

def fitsI32 (v : I64) : Bool := v.fitsI32

def evalIBin (op : IBinOp) (a b : I64) : Option I64 :=
  match op with
  | .add => some (a + b)
  | .sub => some (a - b)
  | .mul => some (a * b)
  | .and => some (a &&& b)
  | .or => some (a ||| b)
  | .xor => some (a ^^^ b)
  | .shl => if 0 ≤ b && b < 64 then some (a <<< b) else none
  | .shr => if 0 ≤ b && b < 64 then some (a >>> b) else none
  | .ushr => if 0 ≤ b && b < 64 then some (I64.ofUInt64 (a.toUInt64 >>> b.toUInt64)) else none
  | _ => none

def immOp (op : IBinOp) (b : I64) : Bool :=
  match op with
  | .add | .sub | .mul | .and | .or | .xor => fitsI32 b
  | .shl | .shr | .ushr => 0 ≤ b && b < 64
  | _ => false

def commutes : IBinOp → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

def identityImm (op : IBinOp) (imm : I32) : Bool :=
  imm == 0 && match op with
    | .add | .sub | .or | .xor | .shl | .shr | .ushr => true
    | _ => false

def evalCmp (op : CmpOp) (a b : I64) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => a < b
  | .le => a ≤ b
  | .gt => a > b
  | .ge => a ≥ b
  | .ult => a.toUInt64 < b.toUInt64
  | .ule => a.toUInt64 ≤ b.toUInt64
  | .ugt => a.toUInt64 > b.toUInt64
  | .uge => a.toUInt64 ≥ b.toUInt64

def peepInst (f : IrFunc) (k : HMap Nat I64) (i : Inst) : Inst :=
  let c := fun (v : VReg) => k.get? v.idx
  match i with
  | .ibin d op a b =>
    match c a, c b with
    | some x, some y => match evalIBin op x y with
      | some r => .constI64 d r
      | none => i
    | _, some y => if immOp op y then .ibinImm d op a y.toI32 else i
    | some x, _ => if commutes op && immOp op x then .ibinImm d op b x.toI32 else i
    | _, _ => i
  | .ibinImm d op a imm =>
    match c a with
    | some x => match evalIBin op x imm.toI64 with
      | some r => .constI64 d r
      | none => i
    | none => if identityImm op imm then .mov d a false else i
  | .icmp d op a b =>
    match c a, c b with
    | some x, some y => .constI64 d (if evalCmp op x y then 1 else 0)
    | _, some y => if fitsI32 y then .icmpImm d op a y.toI32 else i
    | _, _ => i
  | .icmpImm d op a imm =>
    match c a with
    | some x => .constI64 d (if evalCmp op x imm.toI64 then 1 else 0)
    | none => i
  | .branchICmp op a b t =>
    match c b with
    | some y => if fitsI32 y then .branchICmpImm op a y.toI32 t else i
    | none => i
  | .mov d s false =>
    match c s with
    | some x => if f.vregClasses[d.idx]? == some .gpr then .constI64 d x else i
    | none => i
  | _ => i

def peephole (f : IrFunc) : IrFunc × Bool := Id.run do
  let mut insts := f.insts
  let mut k : HMap Nat I64 := {}
  let mut changed := false
  for idx in [0:insts.size] do
    let i := arrGetD insts idx .fence
    if i.isLabel then
      k := {}
    let i' := peepInst f k i
    if i' != i then
      insts := aset insts idx i'
      changed := true
    match i'.def? with
    | some d =>
      match i' with
      | .constI64 _ v => k := k.insert d.idx v
      | _ => k := k.erase d.idx
    | none => pure ()
  return ({ f with insts }, changed)

@[inline] def cpLive (stamp : Array Nat) (bid v : Nat) : Bool := arrGetD stamp v 0 == bid

@[inline] def cpGet (stamp vals : Array Nat) (bid v d : Nat) : Nat :=
  if cpLive stamp bid v then arrGetD vals v d else d

def resolveCopy (n bid : Nat) (stamp map mapGen dgen : Array Nat) : Nat → VReg → VReg
  | 0, v => v
  | s + 1, v =>
    if v.idx < n then
      let to := cpGet stamp map bid v.idx v.idx
      if to == v.idx then v
      else if cpGet stamp mapGen bid v.idx 0 != cpGet stamp dgen bid to 0 then v
      else resolveCopy n bid stamp map mapGen dgen s ⟨to.toUInt32⟩
    else v

def copyPropB (f : IrFunc) (blocks : Array Block) : IrFunc × Bool := Id.run do
  let n := f.nVRegs
  let mut insts := f.insts
  let mut args := f.callArgs
  let mut changed := false
  let mut stamp : Array Nat := arrReplicate n 0
  let mut map : Array Nat := arrReplicate n 0
  let mut mapGen : Array Nat := arrReplicate n 0
  let mut dgen : Array Nat := arrReplicate n 0
  for bi in [0:blocks.size] do
    let b := arrGetD blocks bi default
    let bid := bi + 1
    let mut copies := false
    for idx in [b.start:b.stop] do
      let mut inst := arrGetD insts idx .fence
      if copies then
        let res := resolveCopy n bid stamp map mapGen dgen 16
        if (inst.usesRw false args).any fun u => res u != u then
          let (i', a') := inst.mapUses false res args
          inst := i'
          args := a'
          insts := aset insts idx inst
          changed := true
      match inst.def? with
      | some d =>
        if d.idx < n then
          let di := d.idx
          let g := if cpLive stamp bid di then arrGetD dgen di 0 + 1 else 1
          if g == 1 then stamp := aset stamp di bid
          dgen := aset dgen di g
          if arrGetD map di di != di then map := aset map di di
          match inst with
          | .mov dst src false =>
            if dst != src && f.isI64 dst && f.isI64 src && dst.idx < n then
              let s := resolveCopy n bid stamp map mapGen dgen 16 src
              if s != dst then
                map := aset map dst.idx s.idx
                mapGen := aset mapGen dst.idx (cpGet stamp dgen bid s.idx 0)
                copies := true
              else if arrGetD map dst.idx dst.idx != dst.idx then
                map := aset map dst.idx dst.idx
          | _ => pure ()
      | none => pure ()
  return ({ f with insts, callArgs := args }, changed)

def cfgGcB (f : IrFunc) (blocks : Array Block) : IrFunc × Bool := Id.run do
  let nb := blocks.size
  if nb ≤ 1 then return (f, false)
  let mut reach := aset (arrReplicate nb false) 0 true
  let mut stack : Array Nat := #[0]
  for _ in [0:nb + 1] do
    match stack.back? with
    | none => break
    | some b =>
      stack := stack.pop
      for s in (arrGetD blocks b default).succs do
        if s < nb && !reach.getD s true then
          reach := aset reach s true
          stack := stack.push s
  if reach.all id then return (f, false)
  let mut insts : Array Inst := #[]
  let mut depths : Array UInt8 := #[]
  for (b, bi) in arrZipIdx blocks do
    if reach.getD bi false then
      insts := insts ++ f.insts.extract b.start b.stop
      depths := depths ++ f.loopDepths.extract b.start b.stop
  return ({ f with insts, loopDepths := depths }, true)

def jumpThread (f : IrFunc) : IrFunc × Bool := Id.run do
  let n := f.insts.size
  let mut dead := arrReplicate n false
  for i in [0:n] do
    match arrGetD f.insts i .fence, f.insts[i + 1]? with
    | .jmp t, some (.label l) => if t == l then dead := aset dead i true
    | _, _ => pure ()
  let refs : HSet UInt32 := (arrZipIdx f.insts).foldl (fun s (i, k) =>
    if arrGetD dead k false then s else match i.branchTarget? with
      | some t => s.insert t
      | none => s) {}
  for i in [0:n] do
    match arrGetD f.insts i .fence with
    | .label l => if !refs.contains l then dead := aset dead i true
    | _ => pure ()
  if dead.any id then return (compactRemove f dead, true)
  return (f, false)

def isPureRemovable : Inst → Bool
  | .mov .. | .constI64 .. | .ibinImm .. | .icmp .. | .icmpImm .. | .selectICmp .. | .selectICmpImm ..
  | .lea .. | .iaddInPlaceImm .. => true
  | .ibin _ op _ _ => match op with
    | .div | .mod | .udiv | .umod => false
    | _ => true
  | _ => false

def isNoop : Inst → Bool
  | .mov d s _ => d == s
  | .iaddInPlaceImm _ imm => imm.bits == 0
  | _ => false

def succNeed (blocks : Array Block) (needIn : Array (Array Nat)) (b : Block) (ls : SparseSet) : SparseSet :=
  b.succs.foldl (fun s x => if x < blocks.size then s.addAll (arrGetD needIn x #[]) else s) ls

def blockPreds (blocks : Array Block) : Array Nat × Array Nat := Id.run do
  let nb := blocks.size
  let mut cnt : Array Nat := arrReplicate (nb + 1) 0
  for bi in [0:nb] do
    for sx in (arrGetD blocks bi default).succs do
      if sx < nb then cnt := aset cnt (sx + 1) (arrGetD cnt (sx + 1) 0 + 1)
  for i in [0:nb] do
    cnt := aset cnt (i + 1) (arrGetD cnt (i + 1) 0 + arrGetD cnt i 0)
  let total := arrGetD cnt nb 0
  let mut fill := cnt
  let mut list : Array Nat := arrReplicate total 0
  for bi in [0:nb] do
    for sx in (arrGetD blocks bi default).succs do
      if sx < nb then
        let pos := arrGetD fill sx 0
        list := aset list pos bi
        fill := aset fill sx (pos + 1)
  return (cnt, list)

def dceCandGo (insts : Array Inst) (n : Nat) (i : Nat) (cand : Array Bool) : Array Bool :=
  if h : i < insts.size then
    let inst := insts[i]
    if isPureRemovable inst then
      let d := inst.defV
      dceCandGo insts n (i + 1) (if d.idx < n then aset cand d.idx true else cand)
    else dceCandGo insts n (i + 1) cand
  else cand
  termination_by insts.size - i

structure DceOps where
  inst : Array Nat := #[]
  defv : Array Nat := #[]
  kind : Array Nat := #[]
  uStart : Array Nat := #[]
  uses : Array Nat := #[]
  bStart : Array Nat := #[]
  dead : Array Bool
  removed : Nat := 0

def dceOpsGo (insts : Array Inst) (args : CallArgs) (cand : Array Bool) (n : Nat) (idx stop : Nat)
    (oi od ok us uu : Array Nat) (bs : Array Nat) (dead : Array Bool) (removed : Nat) : DceOps :=
  if h : idx < stop then
    if h2 : idx < insts.size then
      let inst := insts[idx]
      if isNoop inst then
        dceOpsGo insts args cand n (idx + 1) stop oi od ok us uu bs (aset dead idx true) (removed + 1)
      else
        let rem := isPureRemovable inst
        let dvr := inst.defV
        let dv := if dvr.isSome then dvr.idx else n
        if rem && dv ≥ n && dvr.isSome then
          dceOpsGo insts args cand n (idx + 1) stop oi od ok us uu bs (aset dead idx true) (removed + 1)
        else
          let u0 := uu.size
          let uu := inst.foldUsesRw true args uu fun acc u => if arrGetD cand u.idx false then acc.push u.idx else acc
          let dc := if dv < n && arrGetD cand dv false then dv else n
          if uu.size > u0 || dc < n || (rem && dv < n) then
            dceOpsGo insts args cand n (idx + 1) stop (oi.push idx) (od.push dv)
              (ok.push (if rem then (if dv < n then 1 else 2) else 0)) (us.push u0) uu bs dead removed
          else
            dceOpsGo insts args cand n (idx + 1) stop oi od ok us uu bs dead removed
    else ⟨oi, od, ok, us, uu, bs, dead, removed⟩
  else ⟨oi, od, ok, us, uu, bs, dead, removed⟩
  termination_by stop - idx

def dceOpsBlocks (insts : Array Inst) (args : CallArgs) (cand : Array Bool) (n : Nat) (blocks : Array Block)
    (bi : Nat) (o : DceOps) : DceOps :=
  if h : bi < blocks.size then
    let b := blocks[bi]
    match o with
    | ⟨oi, od, ok, us, uu, bs, dead, removed⟩ =>
      dceOpsBlocks insts args cand n blocks (bi + 1)
        (dceOpsGo insts args cand n b.start b.stop oi od ok us uu (bs.push oi.size) dead removed)
  else
    match o with
    | ⟨oi, od, ok, us, uu, bs, dead, removed⟩ => ⟨oi, od, ok, us.push uu.size, uu, bs.push oi.size, dead, removed⟩
  termination_by blocks.size - bi

@[inline] def ssAdd (pos list : Array Nat) (v : Nat) : Array Nat × Array Nat :=
  if h : v < pos.size then
    if pos[v] == 0 then (pos.set v (list.size + 1) h, list.push v) else (pos, list)
  else (pos, list)

@[inline] def ssRemove (pos list : Array Nat) (v : Nat) : Array Nat × Array Nat :=
  let p := arrGetD pos v 0
  if p == 0 then (pos, list)
  else
    let last := arrGetD list (list.size - 1) 0
    let list := aset list (p - 1) last
    let pos := aset pos last p
    (aset pos v 0, list.pop)

def dceSuccGo (succs : Array Nat) (needIn : Array (Array Nat)) (i : Nat) (xs : Array Nat) (e : Nat)
    (pos list : Array Nat) : SparseSet :=
  if h2 : e < xs.size then
    let (pos, list) := ssAdd pos list xs[e]
    dceSuccGo succs needIn i xs (e + 1) pos list
  else if h : i < succs.size then
    dceSuccGo succs needIn (i + 1) (arrGetD needIn succs[i] #[]) 0 pos list
  else ⟨pos, list⟩
  termination_by (succs.size - i, xs.size - e)

def dceLiveGo (o : DceOps) (n : Nat) (k0 : Nat) (j u ustop : Nat) (pos list : Array Nat) : SparseSet :=
  if _h : u < ustop then
    let (pos, list) := ssAdd pos list (arrGetD o.uses u 0)
    dceLiveGo o n k0 j (u + 1) ustop pos list
  else if j > k0 then
    let k := j - 1
    let kind := arrGetD o.kind k 0
    let dv := arrGetD o.defv k n
    let u0 := arrGetD o.uStart k 0
    let u1 := arrGetD o.uStart (k + 1) 0
    if kind == 1 then
      if arrGetD pos dv 0 != 0 then
        let (pos, list) := ssRemove pos list dv
        dceLiveGo o n k0 k u0 u1 pos list
      else dceLiveGo o n k0 k 0 0 pos list
    else if kind == 2 then
      dceLiveGo o n k0 k u0 u1 pos list
    else
      let (pos, list) := if dv < n then ssRemove pos list dv else (pos, list)
      dceLiveGo o n k0 k u0 u1 pos list
  else ⟨pos, list⟩
  termination_by (j, ustop - u)

def dceMarkGo (o : DceOps) (n : Nat) (k0 : Nat) (j u ustop : Nat) (pos list : Array Nat) (dead : Array Bool)
    (removed : Nat) : SparseSet × Array Bool × Nat :=
  if _h : u < ustop then
    let (pos, list) := ssAdd pos list (arrGetD o.uses u 0)
    dceMarkGo o n k0 j (u + 1) ustop pos list dead removed
  else if j > k0 then
    let k := j - 1
    let kind := arrGetD o.kind k 0
    let dv := arrGetD o.defv k n
    let u0 := arrGetD o.uStart k 0
    let u1 := arrGetD o.uStart (k + 1) 0
    if kind == 1 then
      if arrGetD pos dv 0 != 0 then
        let (pos, list) := ssRemove pos list dv
        dceMarkGo o n k0 k u0 u1 pos list dead removed
      else dceMarkGo o n k0 k 0 0 pos list (aset dead (arrGetD o.inst k 0) true) (removed + 1)
    else if kind == 2 then
      dceMarkGo o n k0 k u0 u1 pos list dead removed
    else
      let (pos, list) := if dv < n then ssRemove pos list dv else (pos, list)
      dceMarkGo o n k0 k u0 u1 pos list dead removed
  else (⟨pos, list⟩, dead, removed)
  termination_by (j, ustop - u)

def ssClearGo (pos list : Array Nat) (i : Nat) : Array Nat :=
  if h : i < list.size then ssClearGo (aset pos list[i] 0) list (i + 1) else pos
  termination_by list.size - i

def dcePushPreds (predList : Array Nat) (k stop : Nat) (inWork : Array Bool) (work : Array Nat) :
    Array Bool × Array Nat :=
  if h : k < stop then
    let p := arrGetD predList k 0
    if !arrGetD inWork p true then dcePushPreds predList (k + 1) stop (aset inWork p true) (work.push p)
    else dcePushPreds predList (k + 1) stop inWork work
  else (inWork, work)
  termination_by stop - k

def dceFixGo (o : DceOps) (n : Nat) (blocks : Array Block) (predStart predList : Array Nat) :
    Nat → Array Nat → Array Bool → Array (Array Nat) → Array Nat → Array (Array Nat)
  | 0, _, _, needIn, _ => needIn
  | fuel + 1, work, inWork, needIn, pos =>
    if h : 0 < work.size then
      let bi := work[work.size - 1]
      let work := work.pop
      let inWork := aset inWork bi false
      let succs := (arrGetD blocks bi default).succs
      match dceSuccGo succs needIn 0 #[] 0 pos (Array.mkEmpty 16) with
      | ⟨pos, list⟩ =>
        match dceLiveGo o n (arrGetD o.bStart bi 0) (arrGetD o.bStart (bi + 1) 0) 0 0 pos list with
        | ⟨pos, list⟩ =>
          if list.size != (arrGetD needIn bi #[]).size then
            let pos := ssClearGo pos list 0
            let needIn := aset needIn bi list
            let (inWork, work) := dcePushPreds predList (arrGetD predStart bi 0) (arrGetD predStart (bi + 1) 0) inWork work
            dceFixGo o n blocks predStart predList fuel work inWork needIn pos
          else
            let pos := ssClearGo pos list 0
            dceFixGo o n blocks predStart predList fuel work inWork needIn pos
    else needIn

def dceMarkBlocks (o : DceOps) (n : Nat) (blocks : Array Block) (needIn : Array (Array Nat)) (bi : Nat)
    (pos : Array Nat) (dead : Array Bool) (removed : Nat) : Array Bool × Nat :=
  if h : bi < blocks.size then
    match dceSuccGo blocks[bi].succs needIn 0 #[] 0 pos (Array.mkEmpty 16) with
    | ⟨pos, list⟩ =>
      match dceMarkGo o n (arrGetD o.bStart bi 0) (arrGetD o.bStart (bi + 1) 0) 0 0 pos list dead removed with
      | (⟨pos, list⟩, dead, removed) =>
        dceMarkBlocks o n blocks needIn (bi + 1) (ssClearGo pos list 0) dead removed
  else (dead, removed)
  termination_by blocks.size - bi

def dceB (f : IrFunc) (blocks : Array Block) : IrFunc × Bool :=
  let n := f.nVRegs
  if n == 0 || f.insts.isEmpty then (f, false)
  else
  let nb := blocks.size
  if nb == 0 then (f, false)
  else
  let cand := dceCandGo f.insts n 0 (arrReplicate n false)
  let o := dceOpsBlocks f.insts f.callArgs cand n blocks 0 { dead := arrReplicate f.insts.size false }
  let (predStart, predList) := blockPreds blocks
  let work : Array Nat := Array.range nb
  let fuel := nb + (n + 1) * (predList.size + 1)
  let needIn := dceFixGo o n blocks predStart predList fuel work (arrReplicate nb true) (arrReplicate nb #[])
    (arrReplicate n 0)
  let (dead, removed) := dceMarkBlocks o n blocks needIn 0 (arrReplicate n 0) o.dead o.removed
  if removed == 0 then (f, false)
  else (compactRemove f dead, true)

structure OptStats where
  rounds : Nat := 0
  instsBefore : Nat := 0
  instsAfter : Nat := 0
  deriving Inhabited, Repr

def maxOuter : Nat := 8

def copyProp (f : IrFunc) : IrFunc × Bool := copyPropB f (buildBlocks f.insts)

def cfgGc (f : IrFunc) : IrFunc × Bool := cfgGcB f (buildBlocks f.insts)

def dce (f : IrFunc) : IrFunc × Bool := dceB f (buildBlocks f.insts)

def runOptPass (k : Nat) (f : IrFunc) (blocks : Array Block) : IrFunc × Bool :=
  match k with
  | 0 => peephole f
  | 1 => copyPropB f blocks
  | 2 => cfgGcB f blocks
  | 3 => dceB f blocks
  | _ => jumpThread f

def optimizeIr (f : IrFunc) : IrFunc × OptStats := Id.run do
  let before := f.insts.size
  if f.insts.isEmpty then return (f, { instsBefore := 0, instsAfter := 0 })
  let mut f := f
  let mut rounds := 0
  let mut version := 1
  let mut clean : Array Nat := #[0, 0, 0, 0, 0]
  let mut blocks : Array Block := #[]
  let mut blocksOk := false
  for _ in [0:maxOuter] do
    let mut any := false
    for k in [0:5] do
      if arrGetD clean k 0 != version then
        if !blocksOk && (k == 1 || k == 2 || k == 3) then
          blocks := buildBlocks f.insts
          blocksOk := true
        let (f', c) := runOptPass k f blocks
        f := f'
        if c then
          version := version + 1
          any := true
          if k ≥ 2 then blocksOk := false
        else
          clean := aset clean k version
    if !any then break
    rounds := rounds + 1
  return (f, { rounds, instsBefore := before, instsAfter := f.insts.size })

end Martel.Ir
