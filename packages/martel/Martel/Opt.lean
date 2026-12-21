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

def dceCandidates (f : IrFunc) (n : Nat) : Array Bool × Bool := Id.run do
  let mut cand : Array Bool := arrReplicate n false
  let mut any := false
  for inst in f.insts do
    if isPureRemovable inst then
      match inst.def? with
      | some d =>
        if d.idx < n && !arrGetD cand d.idx true then
          cand := aset cand d.idx true
          any := true
      | none => pure ()
  return (cand, any)

structure DceOps where
  inst : Array Nat := #[]
  defv : Array Nat := #[]
  kind : Array UInt8 := #[]
  uStart : Array Nat := #[]
  uses : Array Nat := #[]
  bStart : Array Nat := #[]
  dead : Array Bool
  removed : Nat := 0

def buildDceOps (f : IrFunc) (blocks : Array Block) (n : Nat) (cand : Array Bool) : DceOps := Id.run do
  let mut o : DceOps := { dead := arrReplicate f.insts.size false }
  for b in blocks do
    o := { o with bStart := o.bStart.push o.inst.size }
    for idx in [b.start:b.stop] do
      let inst := arrGetD f.insts idx .fence
      if isNoop inst then
        o := { o with dead := aset o.dead idx true, removed := o.removed + 1 }
      else
        let rem := isPureRemovable inst
        let dv := match inst.def? with
          | some d => d.idx
          | none => n
        if rem && dv ≥ n && (inst.def?).isSome then
          o := { o with dead := aset o.dead idx true, removed := o.removed + 1 }
        else
          let u0 := o.uses.size
          let mut us := o.uses
          for u in inst.uses f.callArgs do
            if arrGetD cand u.idx false then us := us.push u.idx
          let dc := if dv < n && arrGetD cand dv false then dv else n
          if us.size > u0 || dc < n || (rem && dv < n) then
            o := { o with inst := o.inst.push idx, defv := o.defv.push dv,
                          kind := o.kind.push (if rem then (if dv < n then 1 else 2) else 0),
                          uStart := o.uStart.push u0, uses := us }
          else
            o := { o with uses := us }
  o := { o with bStart := o.bStart.push o.inst.size, uStart := o.uStart.push o.uses.size }
  return o

def dceAddUses (o : DceOps) (k : Nat) (ls : SparseSet) : SparseSet := Id.run do
  let mut s := ls
  for j in [arrGetD o.uStart k 0:arrGetD o.uStart (k + 1) 0] do
    s := s.add (arrGetD o.uses j 0)
  return s

def dceBlock (o : DceOps) (n bi : Nat) (ls : SparseSet) (mark : Bool) (dead : Array Bool) (removed : Nat) :
    SparseSet × Array Bool × Nat := Id.run do
  let k0 := arrGetD o.bStart bi 0
  let k1 := arrGetD o.bStart (bi + 1) 0
  let mut s := ls
  let mut dead := dead
  let mut removed := removed
  for j in [0:k1 - k0] do
    let k := k1 - 1 - j
    let kind := arrGetD o.kind k 0
    let dv := arrGetD o.defv k n
    if kind == 1 then
      if s.contains dv then
        s := dceAddUses o k (s.remove dv)
      else if mark then
        dead := aset dead (arrGetD o.inst k 0) true
        removed := removed + 1
    else if kind == 2 then
      s := dceAddUses o k s
    else
      if dv < n then s := s.remove dv
      s := dceAddUses o k s
  return (s, dead, removed)

def dceB (f : IrFunc) (blocks : Array Block) : IrFunc × Bool := Id.run do
  let n := f.nVRegs
  if n == 0 || f.insts.isEmpty then return (f, false)
  let nb := blocks.size
  if nb == 0 then return (f, false)
  let (cand, _) := dceCandidates f n
  let o := buildDceOps f blocks n cand
  let mut needIn : Array (Array Nat) := arrReplicate nb #[]
  let mut ls := SparseSet.new n
  let (predStart, predList) := blockPreds blocks
  let mut work : Array Nat := Array.mkEmpty nb
  for bi in [0:nb] do
    work := work.push bi
  let mut inWork := arrReplicate nb true
  for _ in [0:nb + (n + 1) * (predList.size + 1)] do
    match work.back? with
    | none => break
    | some bi =>
      work := work.pop
      inWork := aset inWork bi false
      ls := succNeed blocks needIn (arrGetD blocks bi default) ls
      ls := (dceBlock o n bi ls false #[] 0).1
      if ls.list.size != (arrGetD needIn bi #[]).size then
        needIn := aset needIn bi ls.list
        for k in [arrGetD predStart bi 0:arrGetD predStart (bi + 1) 0] do
          let p := arrGetD predList k 0
          if !arrGetD inWork p true then
            inWork := aset inWork p true
            work := work.push p
      ls := ls.clear
  let mut dead := o.dead
  let mut removed := o.removed
  for bi in [0:nb] do
    ls := succNeed blocks needIn (arrGetD blocks bi default) ls
    let (ls', dead', removed') := dceBlock o n bi ls true dead removed
    ls := ls'.clear
    dead := dead'
    removed := removed'
  if removed == 0 then return (f, false)
  return (compactRemove f dead, true)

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
