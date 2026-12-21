import Martel.Compat
import Martel.Ir
import Martel.Bits

namespace Martel.Ir


structure Block where
  start : Nat
  stop : Nat
  succs : Array Nat
  deriving Inhabited

def bbStartsGo (insts : Array Inst) (i : Nat) (out : Array Nat) : Array Nat :=
  if h : i < insts.size then
    if (arrGetD insts (i - 1) .fence).isTerminator || insts[i].isLabel then bbStartsGo insts (i + 1) (out.push i)
    else bbStartsGo insts (i + 1) out
  else out
  termination_by insts.size - i

@[inline] def labelAt (insts : Array Inst) (s : Nat) : Nat :=
  match arrGetD insts s .fence with
  | .label id => id.toNat + 1
  | _ => 0

def bbMaxGo (insts : Array Inst) (starts : Array Nat) (bi mx : Nat) : Nat :=
  if h : bi < starts.size then bbMaxGo insts starts (bi + 1) (Nat.max mx (labelAt insts starts[bi]))
  else mx
  termination_by starts.size - bi

def bbDenseGo (insts : Array Inst) (starts : Array Nat) (bi : Nat) (d : Array Nat) : Array Nat :=
  if h : bi < starts.size then
    let l := labelAt insts starts[bi]
    bbDenseGo insts starts (bi + 1) (if l > 0 then aset d (l - 1) (bi + 1) else d)
  else d
  termination_by starts.size - bi

def bbHashGo (insts : Array Inst) (starts : Array Nat) (bi : Nat) (m : HMap UInt32 Nat) : HMap UInt32 Nat :=
  if h : bi < starts.size then
    let l := labelAt insts starts[bi]
    bbHashGo insts starts (bi + 1) (if l > 0 then m.insert (l - 1).toUInt32 bi else m)
  else m
  termination_by starts.size - bi

@[inline] def bbLook (dense : Bool) (labelsD : Array Nat) (labelsH : HMap UInt32 Nat) (t : UInt32) : Nat :=
  if dense then arrGetD labelsD t.toNat 0
  else match labelsH.get? t with
    | some b => b + 1
    | none => 0

def bbBuildGo (insts : Array Inst) (starts : Array Nat) (dense : Bool) (labelsD : Array Nat)
    (labelsH : HMap UInt32 Nat) (bi : Nat) (out : Array Block) : Array Block :=
  if h : bi < starts.size then
    let s := starts[bi]
    let hasNext := bi + 1 < starts.size
    let e := if hasNext then arrGetD starts (bi + 1) insts.size else insts.size
    let last := arrGetD insts (e - 1) .fence
    let succs : Array Nat :=
      if last.isBranch then
        let b := bbLook dense labelsD labelsH last.branchTargetD
        let a : Array Nat := if b == 0 then Array.mkEmpty 2 else (Array.mkEmpty 2).push (b - 1)
        if last.isJmp then a else if hasNext then a.push (bi + 1) else a
      else if last.isExitLike then #[] else if hasNext then #[bi + 1] else #[]
    bbBuildGo insts starts dense labelsD labelsH (bi + 1) (out.push { start := s, stop := e, succs })
  else out
  termination_by starts.size - bi

def buildBlocks (insts : Array Inst) : Array Block :=
  if insts.size == 0 then #[]
  else
    let starts := bbStartsGo insts 1 #[0]
    let maxId := bbMaxGo insts starts 0 0
    let dense := maxId ≤ insts.size * 4 + 64
    let labelsD : Array Nat := if dense then bbDenseGo insts starts 0 (arrReplicate maxId 0) else #[]
    let labelsH : HMap UInt32 Nat := if dense then {} else bbHashGo insts starts 0 {}
    bbBuildGo insts starts dense labelsD labelsH 0 (Array.mkEmpty starts.size)

def compactGo (src : Array Inst) (ds : Array UInt8) (dead : Array Bool) (i : Nat) (insts : Array Inst)
    (depths : Array UInt8) : Array Inst × Array UInt8 :=
  if h : i < src.size then
    if arrGetD dead i false then compactGo src ds dead (i + 1) insts depths
    else compactGo src ds dead (i + 1) (insts.push src[i]) (depths.push (arrGetD ds i 0))
  else (insts, depths)
  termination_by src.size - i

def compactRemove (f : IrFunc) (dead : Array Bool) : IrFunc :=
  let n := f.insts.size
  let (insts, depths) := compactGo f.insts f.loopDepths dead 0 (Array.mkEmpty n) (Array.mkEmpty n)
  { f with insts, loopDepths := depths }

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

@[inline] def pkIs (ks : Array Nat) (ep : Nat) (v : VReg) : Bool := arrGetD ks v.idx 0 == ep

@[inline] def pkVal (kv : Array I64) (v : VReg) : I64 := arrGetD kv v.idx 0

def peepInstK (cls : Array RegClass) (ks : Array Nat) (kv : Array I64) (ep : Nat) (i : Inst) : Option Inst :=
  match i with
  | .ibin d op a b =>
    let ka := pkIs ks ep a
    let kb := pkIs ks ep b
    if ka && kb then
      match evalIBin op (pkVal kv a) (pkVal kv b) with
      | some r => some (.constI64 d r)
      | none => none
    else if kb then
      let y := pkVal kv b
      if immOp op y then some (.ibinImm d op a y.toI32) else none
    else if ka then
      let x := pkVal kv a
      if commutes op && immOp op x then some (.ibinImm d op b x.toI32) else none
    else none
  | .ibinImm d op a imm =>
    if pkIs ks ep a then
      match evalIBin op (pkVal kv a) imm.toI64 with
      | some r => some (.constI64 d r)
      | none => none
    else if identityImm op imm then some (.mov d a false) else none
  | .icmp d op a b =>
    let ka := pkIs ks ep a
    let kb := pkIs ks ep b
    if ka && kb then some (.constI64 d (if evalCmp op (pkVal kv a) (pkVal kv b) then 1 else 0))
    else if kb then
      let y := pkVal kv b
      if fitsI32 y then some (.icmpImm d op a y.toI32) else none
    else none
  | .icmpImm d op a imm =>
    if pkIs ks ep a then some (.constI64 d (if evalCmp op (pkVal kv a) imm.toI64 then 1 else 0)) else none
  | .branchICmp op a b t =>
    if pkIs ks ep b then
      let y := pkVal kv b
      if fitsI32 y then some (.branchICmpImm op a y.toI32 t) else none
    else none
  | .mov d s false =>
    if pkIs ks ep s then
      let isGpr := if h : d.idx < cls.size then
          match cls[d.idx] with
          | .gpr => true
          | _ => false
        else false
      if isGpr then some (.constI64 d (pkVal kv s)) else none
    else none
  | _ => none

def peepGo (cls : Array RegClass) (idx stop : Nat) (insts : Array Inst) (ks : Array Nat) (kv : Array I64)
    (ep : Nat) (changed : Bool) : Array Inst × Bool :=
  if _h : idx < stop then
    let i := arrGetD insts idx .fence
    let ep := if i.isLabel then ep + 1 else ep
    let (i', insts, changed) :=
      match peepInstK cls ks kv ep i with
      | some j => (j, aset insts idx j, true)
      | none => (i, insts, changed)
    let d := i'.defV
    if d.isSome then
      match i' with
      | .constI64 _ v => peepGo cls (idx + 1) stop insts (aset ks d.idx ep) (aset kv d.idx v) ep changed
      | _ => peepGo cls (idx + 1) stop insts (aset ks d.idx 0) kv ep changed
    else peepGo cls (idx + 1) stop insts ks kv ep changed
  else (insts, changed)
  termination_by stop - idx

def peephole (f : IrFunc) : IrFunc × Bool :=
  match f with
  | ⟨params, retTy, vregClasses, vregTys, insts, loopDepths, callArgs, stackBytes⟩ =>
    let n := vregClasses.size
    let (insts, changed) := peepGo vregClasses 0 insts.size insts (arrReplicate n 0) (arrReplicate n 0) 1 false
    (⟨params, retTy, vregClasses, vregTys, insts, loopDepths, callArgs, stackBytes⟩, changed)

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

structure CpSt where
  insts : Array Inst
  args : CallArgs
  changed : Bool
  stamp : Array Nat
  map : Array Nat
  mapGen : Array Nat
  dgen : Array Nat

def copyPropGo (tys : Array Ty) (n bid : Nat) (idx stop : Nat) (insts : Array Inst) (args : CallArgs)
    (changed : Bool) (stamp map mapGen dgen : Array Nat) (copies : Bool) : CpSt :=
  if _h : idx < stop then
    let inst0 := arrGetD insts idx .fence
    let needMap := copies && inst0.foldUsesRw false args false fun acc u =>
      acc || resolveCopy n bid stamp map mapGen dgen 16 u != u
    let (inst, insts, args, changed) :=
      if needMap then
        let (i', a') := inst0.mapUses false (resolveCopy n bid stamp map mapGen dgen 16) args
        (i', aset insts idx i', a', true)
      else (inst0, insts, args, changed)
    let d := inst.defV
    if d.idx < n then
      let di := d.idx
      let g := if cpLive stamp bid di then arrGetD dgen di 0 + 1 else 1
      let stamp := if g == 1 then aset stamp di bid else stamp
      let dgen := aset dgen di g
      let map := if arrGetD map di di != di then aset map di di else map
      match inst with
      | .mov dst src false =>
        if dst != src && tyIsI64 tys dst && tyIsI64 tys src && dst.idx < n then
          let s := resolveCopy n bid stamp map mapGen dgen 16 src
          if s != dst then
            let map := aset map dst.idx s.idx
            let mapGen := aset mapGen dst.idx (cpGet stamp dgen bid s.idx 0)
            copyPropGo tys n bid (idx + 1) stop insts args changed stamp map mapGen dgen true
          else
            let map := if arrGetD map dst.idx dst.idx != dst.idx then aset map dst.idx dst.idx else map
            copyPropGo tys n bid (idx + 1) stop insts args changed stamp map mapGen dgen copies
        else copyPropGo tys n bid (idx + 1) stop insts args changed stamp map mapGen dgen copies
      | _ => copyPropGo tys n bid (idx + 1) stop insts args changed stamp map mapGen dgen copies
    else copyPropGo tys n bid (idx + 1) stop insts args changed stamp map mapGen dgen copies
  else ⟨insts, args, changed, stamp, map, mapGen, dgen⟩
  termination_by stop - idx

def copyPropBlocks (tys : Array Ty) (n : Nat) (blocks : Array Block) (bi : Nat) (st : CpSt) : CpSt :=
  if h : bi < blocks.size then
    let b := blocks[bi]
    match st with
    | ⟨insts, args, changed, stamp, map, mapGen, dgen⟩ =>
      copyPropBlocks tys n blocks (bi + 1)
        (copyPropGo tys n (bi + 1) b.start b.stop insts args changed stamp map mapGen dgen false)
  else st
  termination_by blocks.size - bi

def copyPropB (f : IrFunc) (blocks : Array Block) : IrFunc × Bool :=
  match f with
  | ⟨params, retTy, vregClasses, vregTys, insts, loopDepths, callArgs, stackBytes⟩ =>
    let n := vregClasses.size
    let st := copyPropBlocks vregTys n blocks 0
      ⟨insts, callArgs, false, arrReplicate n 0, arrReplicate n 0, arrReplicate n 0, arrReplicate n 0⟩
    (⟨params, retTy, vregClasses, vregTys, st.insts, loopDepths, st.args, stackBytes⟩, st.changed)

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

def jtMaxGo (insts : Array Inst) (i mx : Nat) : Nat :=
  if h : i < insts.size then
    let inst := insts[i]
    let mx := Nat.max mx (labelAt insts i)
    jtMaxGo insts (i + 1) (if inst.isBranch then Nat.max mx (inst.branchTargetD.toNat + 1) else mx)
  else mx
  termination_by insts.size - i

def jtFallGo (insts : Array Inst) (i : Nat) (dead : Array Bool) (cnt : Nat) : Array Bool × Nat :=
  if h : i < insts.size then
    match insts[i] with
    | .jmp t =>
      if labelAt insts (i + 1) == t.toNat + 1 then jtFallGo insts (i + 1) (aset dead i true) (cnt + 1)
      else jtFallGo insts (i + 1) dead cnt
    | _ => jtFallGo insts (i + 1) dead cnt
  else (dead, cnt)
  termination_by insts.size - i

def jtRefsGo (insts : Array Inst) (dead : Array Bool) (i : Nat) (refs : Array Bool) : Array Bool :=
  if h : i < insts.size then
    let inst := insts[i]
    if !arrGetD dead i false && inst.isBranch then
      jtRefsGo insts dead (i + 1) (aset refs inst.branchTargetD.toNat true)
    else jtRefsGo insts dead (i + 1) refs
  else refs
  termination_by insts.size - i

def jtLabelGo (insts : Array Inst) (refs : Array Bool) (i : Nat) (dead : Array Bool) (cnt : Nat) : Array Bool × Nat :=
  if h : i < insts.size then
    let l := labelAt insts i
    if l > 0 && !arrGetD refs (l - 1) false then jtLabelGo insts refs (i + 1) (aset dead i true) (cnt + 1)
    else jtLabelGo insts refs (i + 1) dead cnt
  else (dead, cnt)
  termination_by insts.size - i

def jumpThreadSlow (f : IrFunc) : IrFunc × Bool := Id.run do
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

def jumpThread (f : IrFunc) : IrFunc × Bool :=
  let n := f.insts.size
  let mx := jtMaxGo f.insts 0 0
  if mx > n * 4 + 64 then jumpThreadSlow f
  else
    let (dead, c1) := jtFallGo f.insts 0 (arrReplicate n false) 0
    let refs := jtRefsGo f.insts dead 0 (arrReplicate mx false)
    let (dead, c2) := jtLabelGo f.insts refs 0 dead 0
    if c1 + c2 > 0 then (compactRemove f dead, true) else (f, false)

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
          let dceClean := k == 3 || (k == 4 && arrGetD clean 3 0 == version)
          version := version + 1
          any := true
          if k ≥ 2 then blocksOk := false
          if dceClean then clean := aset clean 3 version
        else
          clean := aset clean k version
    if !any then break
    rounds := rounds + 1
  return (f, { rounds, instsBefore := before, instsAfter := f.insts.size })

end Martel.Ir
