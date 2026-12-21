import Martel.Compat
import Martel.Ir
import Martel.RegAlloc
import Martel.X86
import Martel.Elf

namespace Martel.Emit

open Martel.Ir Martel.X86

def abiGprArr : Array UInt8 := #[7, 6, 2, 1, 8, 9]
def sysGprArr : Array UInt8 := #[7, 6, 2, 10, 8, 9]

def rtStart : Nat := 0
def rtClock : Nat := 1
def rtMmap : Nat := 2
def rtMunmap : Nat := 3
def rtPrintStr : Nat := 4
def rtPrintI64 : Nat := 5
def rtPiNonneg : Nat := 6
def rtPiLoop : Nat := 7
def rtPiEmit : Nat := 8
def rtPrintI64Tail : Nat := 22
def rtPiTailLoop : Nat := 23
def rtPiTailSkip : Nat := 24
def rtSpawn : Nat := 25
def rtSpawnChild : Nat := 26
def rtRc : Nat := 27
def rtRcSlow : Nat := 59
def rtActor : Nat := 61
def rtLabelCount : Nat := 62

def icmpCc : CmpOp → UInt8
  | .eq => 0x4 | .ne => 0x5 | .lt => 0xc | .le => 0xe | .gt => 0xf | .ge => 0xd
  | .ult => 0x2 | .ule => 0x6 | .ugt => 0x7 | .uge => 0x3

def fcmpPred : CmpOp → UInt8
  | .eq => 8 | .ne => 12 | .lt | .ult => 9 | .le | .ule => 10
  | .gt | .ugt => 14 | .ge | .uge => 13

def vbinOpcode : FBinOp → UInt8
  | .add => 0x58 | .sub => 0x5c | .mul => 0x59 | .div => 0x5e | .min => 0x5d | .max => 0x5f

def scaleOfU8 : UInt8 → Scale
  | 1 => .s1 | 2 => .s2 | 4 => .s4 | 8 => .s8 | _ => .s1

def movImmI64 (d : UInt8) (v : I64) : AsmM Unit := do
  if v.bits == 0 then
    if d ≥ 8 then rex false d 0 d
    emit 0x31
    modrmReg d d
  else if d != 4 && v.fitsI8 then
    emit 0x6a
    emit v.toUInt8
    if d ≥ 8 then emit 0x41
    emit (0x58 + (d &&& 7))
  else if v.bits > 0 && v.bits ≤ 0xffffffff then
    if d ≥ 8 then emit 0x41
    emit (0xb8 + (d &&& 7))
    emitU32 v.toUInt32
  else if v.fitsI32 then
    rex true 0 0 d
    emit 0xc7
    modrmReg 0 d
    emitU32 v.toUInt32
  else
    rex true 0 0 d
    emit (0xb8 + (d &&& 7))
    emitU64 v.bits

def noSpill : Int := -1

def spillLoad (off : Int) (scratch : UInt8) : AsmM UInt8 := do
  movRM64 scratch (Mem.at 4 off)
  pure scratch

@[inline] def spillStore (off : Int) (r : UInt8) (cached : Int) : AsmM Int := do
  movMR64 (Mem.at 4 off) r
  pure (if r == gprScratchA then off else cached)

def loadGpr (loc : Loc) (scratch : UInt8) : AsmM UInt8 :=
  match loc with
  | .reg r => pure r
  | .spill off => spillLoad off scratch

@[inline] def loadGprC (loc : Loc) (scratch : UInt8) (prev : Int) : AsmM UInt8 :=
  match loc with
  | .reg r => pure r
  | .spill off =>
    if scratch == gprScratchA && prev == (off : Int) then pure gprScratchA
    else spillLoad off scratch

def dstGpr : Loc → UInt8
  | .reg r => r
  | .spill _ => gprScratchA

@[inline] def finishGpr (loc : Loc) (dr : UInt8) (cached : Int) : AsmM Int :=
  match loc with
  | .reg _ => pure cached
  | .spill off => spillStore off dr cached

@[inline] def storeGprC (loc : Loc) (reg : UInt8) (cached : Int) : AsmM Int :=
  match loc with
  | .reg r => do movRR r reg; pure cached
  | .spill off => spillStore off reg cached

def loadGprPair (locs : Array Loc) (a b : VReg) (prev : Int) : AsmM (UInt8 × UInt8) := do
  let al := arrGetD locs a.idx (.spill 0)
  let bl := arrGetD locs b.idx (.spill 0)
  match al, bl with
  | .reg ar, .spill off =>
    if prev == (off : Int) then pure (ar, gprScratchA)
    else do
      let ar' ← loadGprC al gprScratchA prev
      let br' ← loadGpr bl gprScratchB
      pure (ar', br')
  | _, _ =>
    let ar' ← loadGprC al gprScratchA prev
    let br' ← loadGpr bl gprScratchB
    pure (ar', br')

def baseSpill (locs : Array Loc) (addr : MemAddr) : Int :=
  if addr.index.isSome || addr.base.isNone then noSpill
  else match arrGetD locs addr.base.idx (.spill 0) with
    | .spill off => (off : Int)
    | .reg _ => noSpill

def resolveAddr (locs : Array Loc) (addr : MemAddr) (prev : Int) : AsmM Mem := do
  if addr.index.isSome then
    let (b, i) ← loadGprPair locs addr.base addr.index prev
    pure { base := b, index := some i, scale := scaleOfU8 addr.scale, disp := addr.disp.toInt }
  else
    let b ← loadGprC (arrGetD locs addr.base.idx (.spill 0)) gprScratchA prev
    pure { base := b, index := none, scale := scaleOfU8 addr.scale, disp := addr.disp.toInt }

def loadVecW (loc : Loc) (scratch : UInt8) (wide : Bool) : AsmM UInt8 :=
  match loc with
  | .reg r => pure r
  | .spill off =>
    if wide then do vmovupsZmmLoad scratch (Mem.at 4 off); pure scratch
    else do let sr := sx scratch; movupsLoad sr 4 off; pure sr

def loadVec (loc : Loc) (scratch : UInt8) : AsmM UInt8 := loadVecW loc scratch true

def dstVecW (loc : Loc) (wide : Bool) : UInt8 :=
  match loc with
  | .reg r => r
  | .spill _ => if wide then vecScratchA else sx vecScratchA

def finishVecW (loc : Loc) (dr : UInt8) (wide : Bool) : AsmM Unit :=
  match loc with
  | .reg _ => pure ()
  | .spill off => if wide then vmovupsZmmStore (Mem.at 4 off) dr else movupsStore 4 off dr

def storeVecW (loc : Loc) (reg : UInt8) (wide : Bool) : AsmM Unit :=
  match loc with
  | .reg r => if wide then vmovupsZmmRR r reg else movupsRR r (sx reg)
  | .spill off => if wide then vmovupsZmmStore (Mem.at 4 off) reg else movupsStore 4 off (sx reg)

def loadMask (loc : Loc) : AsmM UInt8 :=
  match loc with
  | .reg k => pure k
  | .spill off => do
    movRM64 gprScratchA (Mem.at 4 off)
    kmovqKGpr maskScratch gprScratchA
    pure maskScratch

def isWideInst : Inst → Bool
  | .vzero .. | .vbin16F .. | .vconstBits .. | .vand16F .. | .vxor16F .. | .vcmp16F ..
  | .vmask .. | .vblendM16F .. | .vfnmadd231 .. | .vmulK16F .. | .vsubRK16F ..
  | .vfmadd231 .. | .vfmadd231Bcst .. | .vdpbusd .. | .vcmpEq64U8 .. | .vbit .. => true
  | .un _ op _ =>
    match op with
    | .vsqrt16F | .vrsqrt16F | .vhsum16F | .vsplat16F | .vsplat64U8 | .vabs16F | .vneg16F | .vcvt16I32F32 => true
    | _ => false
  | .load _ kind _ =>
    match kind with
    | .v16F | .vbcst16F | .vbcst32U8 | .v64U8 => true
    | _ => false
  | .store kind _ _ =>
    match kind with
    | .v16F | .v64U8 => true
    | _ => false
  | _ => false

def funcWideVec (func : IrFunc) : Bool :=
  let hasParam := func.params.foldl (fun acc (_, ty) =>
    acc || match ty with | .v16f32 | .v16i32 | .v64u8 => true | _ => false) false
  if hasParam then true
  else func.insts.foldl (fun acc inst => acc || isWideInst inst) false

def findFreeMove (buf : Array (UInt8 × UInt8)) (n i : Nat) : Nat → Option Nat
  | 0 => none
  | f + 1 =>
    let d := (arrGetD buf i (0, 0)).1
    let used := Id.run do
      let mut u := false
      for j in [0:n] do
        if (arrGetD buf j (0, 0)).2 == d then u := true
      return u
    if !used then some i else findFreeMove buf n (i + 1) f

def emitParMovesGo (sc : UInt8) (isVec wide : Bool) : Nat → Array (UInt8 × UInt8) → Nat → AsmM Unit
  | 0, _, _ => pure ()
  | f + 1, buf, n => do
    if n == 0 then pure ()
    else
      match findFreeMove buf n 0 n with
      | some pos =>
        let (d, s) := arrGetD buf pos (0, 0)
        let last := arrGetD buf (n - 1) (0, 0)
        let buf' := aset buf pos last
        if isVec then (if wide then vmovupsZmmRR d s else movupsRR d s) else movRR d s
        emitParMovesGo sc isVec wide f buf' (n - 1)
      | none =>
        let s0 := (arrGetD buf 0 (0, 0)).2
        let mut buf' := buf
        for j in [0:n] do
          let (dj, sj) := arrGetD buf' j (0, 0)
          if sj == s0 then buf' := aset buf' j (dj, sc)
        if isVec then (if wide then vmovupsZmmRR sc s0 else movupsRR sc s0) else movRR sc s0
        emitParMovesGo sc isVec wide f buf' n

def emitParallelMoves (moves : Array (UInt8 × UInt8)) (scratch : UInt8) (isVec wide : Bool) : AsmM Unit := do
  let sc := if isVec && !wide then sx scratch else scratch
  let mut buf : Array (UInt8 × UInt8) := Array.mkEmpty moves.size
  for i in [0:moves.size] do
    let (d, s) := arrGetD moves i (0, 0)
    if d != s then buf := buf.push (d, s)
  emitParMovesGo sc isVec wide (buf.size * 2 + 2) buf buf.size

def emitPrologue (alloc : Allocation) (needsFp : Bool) : AsmM Unit := do
  if !needsFp then
    for i in [0:alloc.usedCalleeGprs.size] do
      push (arrGetD alloc.usedCalleeGprs i 0)
    if alloc.frameBytes > 0 then subRI 4 alloc.frameBytes
  else
    push 5
    movRR 5 4
    for i in [0:alloc.usedCalleeGprs.size] do
      push (arrGetD alloc.usedCalleeGprs i 0)
    if alloc.hasVecSpill then
      andRI 4 (-64)
      if alloc.frameBytes > 0 then subRI 4 alloc.frameBytes
    else
      let sub : Int := alloc.frameBytes + (if alloc.usedCalleeGprs.size % 2 == 1 then 8 else 0)
      if sub > 0 then subRI 4 sub

def emitEpilogue (alloc : Allocation) (needsFp : Bool) : AsmM Unit := do
  if !needsFp then
    if alloc.frameBytes > 0 then addRI 4 alloc.frameBytes
    let n := alloc.usedCalleeGprs.size
    for k in [0:n] do
      pop (arrGetD alloc.usedCalleeGprs (n - 1 - k) 0)
  else
    leaM 4 (Mem.at 5 (-(alloc.usedCalleeGprs.size * 8 : Int)))
    let n := alloc.usedCalleeGprs.size
    for k in [0:n] do
      pop (arrGetD alloc.usedCalleeGprs (n - 1 - k) 0)
    pop 5

def emitRetRaw (alloc : Allocation) (needsFp : Bool) (epi : Option (Nat × Nat)) : AsmM (Option (Nat × Nat)) := do
  let p ← here
  if alloc.maxLbl < 32 then
    emitEpilogue alloc needsFp
    ret
    pure epi
  else
    match epi with
    | some (epPos, epLen) =>
      if epLen > 2 && p + 2 - epPos ≤ 128 then
        emit2 0xeb (toU8 ((epPos : Int) - (p + 2)))
        pure epi
      else if epLen > 5 then
        emit 0xe9
        emitI32 ((epPos : Int) - (p + 5))
        pure epi
      else
        emitEpilogue alloc needsFp
        ret
        let p2 ← here
        pure (some (p, p2 - p))
    | none =>
      emitEpilogue alloc needsFp
      ret
      let p2 ← here
      pure (some (p, p2 - p))

def emitRet (alloc : Allocation) (needsFp : Bool) (epi : Option (Nat × Nat)) : AsmM (Option (Nat × Nat)) := do
  if alloc.maxLbl < 32 then emitRetRaw alloc needsFp epi
  else
    let p ← here
    let r ← emitRetRaw alloc needsFp epi
    let p2 ← here
    recordRet p (p2 - p)
    pure r

def emitLoadArgs (locs : Array Loc) (pairs : Array (UInt8 × VReg)) (extraOff : Int)
    (isVec wide : Bool) : AsmM Unit := do
  let mut rm : Array (UInt8 × UInt8) := Array.mkEmpty pairs.size
  let mut sp : Array (UInt8 × Int) := Array.mkEmpty pairs.size
  for i in [0:pairs.size] do
    let (dst, vr) := arrGetD pairs i (0, VReg.none)
    match arrGetD locs vr.idx (.spill 0) with
    | .reg sr => rm := rm.push (dst, sr)
    | .spill off => sp := sp.push (dst, (off : Int) + extraOff)
  emitParallelMoves rm (if isVec then vecScratchA else gprScratchA) isVec wide
  for i in [0:sp.size] do
    let (r, off) := arrGetD sp i (0, 0)
    if isVec then
      if wide then vmovupsZmmLoad r (Mem.at 4 off) else movupsLoad r 4 off
    else
      movRM64 r (Mem.at 4 off)

def emitCallArgSetup (locs : Array Loc) (callArgs : CallArgs) (argStart : UInt32) (argLen : UInt8)
    (allowStack wide : Bool) : AsmM Int := do
  let mut ga : Array VReg := Array.mkEmpty argLen.toNat
  let mut vp : Array (UInt8 × VReg) := #[]
  for k in [0:argLen.toNat] do
    let (vr, cls) := arrGetD callArgs (argStart.toNat + k) (VReg.none, .gpr)
    match cls with
    | .gpr => ga := ga.push vr
    | .vec =>
      if vp.size ≥ 8 then throw "more than 8 vector/float call arguments unsupported"
      vp := vp.push (vp.size.toUInt8, vr)
    | .mask => throw "cannot pass mask to call"
  if !allowStack && ga.size > 6 then throw "tail-call supports at most 6 GPR + 8 vec args"
  let sg := if ga.size > 6 then ga.size - 6 else 0
  let sa : Int := ((sg + (sg &&& 1)) * 8 : Nat)
  if sa > 0 then
    subRI 4 sa
    for k in [0:sg] do
      let vr := arrGetD ga (6 + k) VReg.none
      let r ← match arrGetD locs vr.idx (.spill 0) with
        | .reg r => pure r
        | .spill off => spillLoad ((off : Int) + sa) gprScratchA
      movMR64 (Mem.at 4 (k * 8)) r
  let nGp := Nat.min ga.size 6
  let mut gp : Array (UInt8 × VReg) := Array.mkEmpty nGp
  for i in [0:nGp] do
    gp := gp.push (arrGetD abiGprArr i 0, arrGetD ga i VReg.none)
  emitLoadArgs locs gp sa false wide
  emitLoadArgs locs vp sa true wide
  pure sa

def emitVecInst (locs : Array Loc) (inst : Inst) (prevSpillA : Int) (cachedSpillA : Int) :
    AsmM Int := do
  match inst with
  | .un dst op src =>
    let sloc := arrGetD locs src.idx (.spill 0)
    let dloc := arrGetD locs dst.idx (.spill 0)
    match op with
    | .vsplat64U8 =>
      let sr ← loadGprC sloc gprScratchA prevSpillA
      let dr := dstVecW dloc true
      vpbroadcastbZG dr sr
      finishVecW dloc dr true
      pure cachedSpillA
    | .kpopcnt | .kToI64 =>
      let dr := dstGpr dloc
      let isPop := op == .kpopcnt
      let dk := if isPop then gprScratchA else dr
      match sloc with
      | .reg k => kmovqGprK dk k
      | .spill off => movRM64 dk (Mem.at 4 off)
      if isPop then popcnt dr gprScratchA
      finishGpr dloc dr cachedSpillA
    | _ => pure cachedSpillA
  | .load dst kind addr =>
    let m ← resolveAddr locs addr prevSpillA
    let loc := arrGetD locs dst.idx (.spill 0)
    match kind with
    | .v64U8 =>
      let dr := dstVecW loc true
      vmovdqu64Load dr m
      finishVecW loc dr true
      pure cachedSpillA
    | .v16F =>
      let dr := dstVecW loc true
      vmovupsZmmLoad dr m
      finishVecW loc dr true
      pure cachedSpillA
    | _ => pure cachedSpillA
  | .store kind addr val =>
    let m ← resolveAddr locs addr prevSpillA
    let vloc := arrGetD locs val.idx (.spill 0)
    match kind with
    | .v64U8 =>
      let vr ← loadVec vloc vecScratchA
      vmovdqu64Store m vr
      pure cachedSpillA
    | .v16F =>
      let vr ← loadVec vloc vecScratchA
      vmovupsZmmStore m vr
      pure cachedSpillA
    | _ => pure cachedSpillA
  | .vcmpEq64U8 dst a b =>
    let ar ← loadVec (arrGetD locs a.idx (.spill 0)) vecScratchA
    let br ← loadVec (arrGetD locs b.idx (.spill 0)) vecScratchB
    match arrGetD locs dst.idx (.spill 0) with
    | .reg k => vpcmpeqbK k ar br
    | .spill off =>
      vpcmpeqbK maskScratch ar br
      kmovqGprK gprScratchA maskScratch
      movMR64 (Mem.at 4 off) gprScratchA
    pure cachedSpillA
  | _ => pure cachedSpillA

def emitStoreVal (kind : StoreKind) (m : Mem) (vr : UInt8) : AsmM Unit :=
  match kind with
  | .u8 => movMR8 m vr
  | .u16 => storeU16 m vr
  | .u32 | .u32Be => storeU32 m vr
  | _ => movMR64 m vr

def fallthroughHitsLabel (insts : Array Inst) (ii : Nat) (target : UInt32) : Nat → Bool
  | 0 => false
  | f + 1 =>
    match insts[ii]? with
    | some (.label id) => if id == target then true else fallthroughHitsLabel insts (ii + 1) target f
    | _ => false

abbrev EmitFlags := UInt64

def emitSelectBody (cc : UInt8) (dloc tloc floc : Loc) (cachedSpillA : Int) : AsmM Int := do
  match dloc with
  | .reg dr =>
    if tloc == .reg dr then
      let fr ← loadGpr floc gprScratchA
      cmovRR (cc ^^^ 1) dr fr
      pure cachedSpillA
    else if floc == .reg dr then
      let tr ← loadGpr tloc gprScratchA
      cmovRR cc dr tr
      pure cachedSpillA
    else
      match floc with
      | .reg fr => movRR dr fr
      | .spill off => movRM64 dr (Mem.at 4 off)
      let tr ← loadGpr tloc gprScratchA
      cmovRR cc dr tr
      pure cachedSpillA
  | .spill _ =>
    match floc with
    | .reg fr => movRR gprScratchA fr
    | .spill off => movRM64 gprScratchA (Mem.at 4 off)
    let tr ← loadGpr tloc gprScratchB
    cmovRR cc gprScratchA tr
    finishGpr dloc gprScratchA cachedSpillA

@[inline] def emitOneInst (func : IrFunc) (alloc : Allocation) (rc : Option RtStubs) (wide needsFp : Bool)
    (rodata : ByteArray) (ii0 : Nat) (prevSpillA : Int)
    (epi : Option (Nat × Nat)) (fl : EmitFlags) : AsmM (Nat × Int × Option (Nat × Nat) × EmitFlags) := do
  let locs := alloc.locs
  let nInsts := func.insts.size
  let inst := arrGetD func.insts ii0 .fence
  let ii := ii0 + 1
  let mut prev := prevSpillA
  let mut cached : Int := noSpill
  let mut epi := epi
  let mut fl := fl
  let mut nextIi := ii
  match inst with
  | .label id =>
    localLabel id.toNat
  | .mov dst src isVec =>
    if isVec then
      let s ← loadVecW (arrGetD locs src.idx (.spill 0)) vecScratchA wide
      storeVecW (arrGetD locs dst.idx (.spill 0)) s wide
    else if arrGetD locs src.idx (.spill 0) == arrGetD locs dst.idx (.spill 0) then
      cached := prev
    else
      let s ← loadGprC (arrGetD locs src.idx (.spill 0)) gprScratchA prev
      cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) s cached
  | .constI64 dst val =>
    let fused :=
      if ii < nInsts then
        match arrGetD func.insts ii .fence with
        | .ret (some (rv, .gpr)) => rv == dst
        | _ => false
      else false
    if fused then
      movImmI64 0 val
      epi ← emitRet alloc needsFp epi
      nextIi := ii + 1
    else
      let loc := arrGetD locs dst.idx (.spill 0)
      let dr := dstGpr loc
      movImmI64 dr val
      cached ← finishGpr loc dr cached
  | .iaddInPlaceImm reg imm =>
    match arrGetD locs reg.idx (.spill 0) with
    | .reg r => addRI r imm.toInt
    | .spill off => addMI (Mem.at 4 off) imm.toInt
  | .ibinImm dst op a imm =>
    let ar ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    let im := imm.toInt
    match op with
    | .mul =>
      if im == 3 || im == 5 || im == 9 then
        leaM dr (Mem.idx ar ar (scaleOfU8 (im - 1).toNat.toUInt8) 0)
      else imulRRI dr ar im
    | .and =>
      if im == 0xff then movzxRR 0xb6 dr ar
      else if im == 0xffff then movzxRR 0xb7 dr ar
      else do movRR dr ar; andRI dr im
    | .add =>
      if dr != ar then leaM dr (Mem.at ar im)
      else addRI dr im
    | .sub =>
      if dr != ar && imm.bits != 0x80000000 then leaM dr (Mem.at ar (-im))
      else do movRR dr ar; subRI dr im
    | .shl =>
      if im == 1 && dr != ar then leaM dr (Mem.idx ar ar .s1 0)
      else do movRR dr ar; shiftRI 4 dr imm.toUInt32.toUInt8
    | .ror32 =>
      if dr != ar then movRR32 dr ar
      ror32RI dr imm.toUInt32.toUInt8
    | .or => do movRR dr ar; aluRI 1 dr im
    | .xor => do movRR dr ar; aluRI 6 dr im
    | .shr => do movRR dr ar; shiftRI 7 dr imm.toUInt32.toUInt8
    | .ushr => do movRR dr ar; shiftRI 5 dr imm.toUInt32.toUInt8
    | _ => throw "unsupported IBinImm op"
    cached ← finishGpr loc dr cached
  | .ibin dst op a b =>
    let dloc := arrGetD locs dst.idx (.spill 0)
    let usePair := match op with
      | .add | .mul | .and | .or | .xor => true
      | .sub => match dloc with | .reg _ => true | .spill _ => false
      | _ => false
    let (ar, br) ←
      if usePair then
        let (x, y) ← loadGprPair locs a b prev
        pure (x, y)
      else
        let x ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
        let y ← loadGpr (arrGetD locs b.idx (.spill 0)) gprScratchB
        pure (x, y)
    match op with
    | .div | .mod =>
      movRR gprScratchA ar
      if br == gprScratchA || br == gprScratchB then
        push br
        cqo
        idivM (Mem.at 4 0)
        addRI 4 8
      else
        cqo
        idivR br
      cached ← storeGprC dloc (if op == .div then gprScratchA else gprScratchB) cached
    | .udiv | .umod =>
      movRR gprScratchA ar
      if br == gprScratchA || br == gprScratchB then
        push br
        zeroEdx
        divM (Mem.at 4 0)
        addRI 4 8
      else
        zeroEdx
        divR br
      cached ← storeGprC dloc (if op == .udiv then gprScratchA else gprScratchB) cached
    | .shl | .shr | .ushr =>
      movRR gprScratchA ar
      movRR 1 br
      shiftCL (match op with | .shl => 4 | .shr => 7 | _ => 5) gprScratchA
      cached ← storeGprC dloc gprScratchA cached
    | .sub =>
      let dr := match dloc with | .reg r => if r != br then r else gprScratchA | .spill _ => gprScratchA
      movRR dr ar
      aluRR 0x29 dr br
      cached ← storeGprC dloc dr cached
    | .ror32 => throw "unsupported IBin Ror32"
    | .fadd64 | .fsub64 | .fmul64 | .fdiv64 | .flt64 =>
      movqXG 14 ar
      movqXG 15 br
      let dr := dstGpr dloc
      match op with
      | .flt64 =>
        ucomisd 15 14
        setcc 0x7 dr
      | _ =>
        match op with
        | .fadd64 => addsd 14 15
        | .fsub64 => subsd 14 15
        | .fmul64 => mulsd 14 15
        | _ => divsd 14 15
        sseRRExt (some 0x66) true [0x0f, 0x7e] 14 dr none
      cached ← finishGpr dloc dr cached
    | _ =>
      let leaDone ←
        if op == .add then
          match dloc with
          | .reg r =>
            if r != ar && r != br then do leaM r (Mem.idx ar br .s1 0); pure true
            else pure false
          | .spill _ => pure false
        else pure false
      if !leaDone then
        let (dr, rhs) ← match dloc with
          | .reg r =>
            if r == br && r != ar then pure (r, ar)
            else do movRR r ar; pure (r, br)
          | .spill _ =>
            if br == gprScratchA then pure (gprScratchA, ar)
            else do movRR gprScratchA ar; pure (gprScratchA, br)
        match op with
        | .add => aluRR 0x01 dr rhs
        | .mul => imulRR dr rhs
        | .and => aluRR 0x21 dr rhs
        | .or => aluRR 0x09 dr rhs
        | _ => aluRR 0x31 dr rhs
        cached ← finishGpr dloc dr cached
  | .un dst op src =>
    match op with
    | .ineg | .zeroExt32 | .not32 | .tzcnt | .blsr | .popcnt64 | .clrBit63 =>
      let sr ← loadGprC (arrGetD locs src.idx (.spill 0)) gprScratchA prev
      let dloc := arrGetD locs dst.idx (.spill 0)
      let dr := dstGpr dloc
      match op with
      | .ineg => do movRR dr sr; negR dr
      | .zeroExt32 => movRR32 dr sr
      | .not32 => do if dr != sr then movRR32 dr sr; not32 dr
      | .tzcnt => tzcnt dr sr
      | .popcnt64 => popcnt dr sr
      | .clrBit63 => do if dr != sr then movRR dr sr; btrRI dr 63
      | _ => blsrRR dr sr
      cached ← finishGpr dloc dr cached
    | .cvtI64F64 =>
      let sr ← loadGprC (arrGetD locs src.idx (.spill 0)) gprScratchA prev
      let dloc := arrGetD locs dst.idx (.spill 0)
      let dr := dstGpr dloc
      xorpd 14 14
      cvtsi2sd 14 sr
      sseRRExt (some 0x66) true [0x0f, 0x7e] 14 dr none
      cached ← finishGpr dloc dr cached
    | _ => cached ← emitVecInst locs inst prev cached
  | .icmpImm dst op a imm =>
    let ar ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
    cmpRI ar imm.toInt
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    setcc (icmpCc op) dr
    cached ← finishGpr loc dr cached
  | .icmp dst op a b =>
    let (ar, br) ← loadGprPair locs a b prev
    cmpRR ar br
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    setcc (icmpCc op) dr
    cached ← finishGpr loc dr cached
  | .selectICmp dst op a b t f =>
    let (ar, br) ← loadGprPair locs a b prev
    cmpRR ar br
    cached ← emitSelectBody (icmpCc op) (arrGetD locs dst.idx (.spill 0))
      (arrGetD locs t.idx (.spill 0)) (arrGetD locs f.idx (.spill 0)) cached
  | .selectICmpImm dst op a t f imm =>
    let ar ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
    cmpRI ar imm.toInt
    cached ← emitSelectBody (icmpCc op) (arrGetD locs dst.idx (.spill 0))
      (arrGetD locs t.idx (.spill 0)) (arrGetD locs f.idx (.spill 0)) cached
  | .load dst kind addr =>
    match kind with
    | .i64 | .u16 | .u32 | .u32Be | .u8 =>
      let m ← resolveAddr locs addr prev
      let loc := arrGetD locs dst.idx (.spill 0)
      let dr := dstGpr loc
      match kind with
      | .i64 => movRM64 dr m
      | .u16 => loadU16 dr m
      | .u32 => loadU32 dr m
      | .u32Be => loadU32Be dr m
      | _ => loadU8 dr m
      cached ← finishGpr loc dr cached
      if dr != gprScratchA then cached := baseSpill locs addr
    | _ => cached ← emitVecInst locs inst prev cached
  | .store kind addr val =>
    match kind with
    | .i64 | .u32 | .u32Be | .u16 | .u8 =>
      let m ← resolveAddr locs addr prev
      let vloc := arrGetD locs val.idx (.spill 0)
      match kind, vloc with
      | .u32Be, .reg vr =>
        if m.base != gprScratchA && m.index != some gprScratchA then
          movRR32 gprScratchA vr
          bswap32 gprScratchA
          emitStoreVal kind m gprScratchA
        else
          leaM gprScratchA m
          movRR32 gprScratchB vr
          bswap32 gprScratchB
          emitStoreVal kind (Mem.at gprScratchA 0) gprScratchB
      | .u32Be, .spill off =>
        leaM gprScratchA m
        movRM64 gprScratchB (Mem.at 4 off)
        bswap32 gprScratchB
        emitStoreVal kind (Mem.at gprScratchA 0) gprScratchB
      | _, .reg vr =>
        emitStoreVal kind m vr
        cached := baseSpill locs addr
      | _, .spill off =>
        if m.base != gprScratchB && m.index != some gprScratchB then
          movRM64 gprScratchB (Mem.at 4 off)
          emitStoreVal kind m gprScratchB
          cached := baseSpill locs addr
        else
          leaM gprScratchA m
          movRM64 gprScratchB (Mem.at 4 off)
          emitStoreVal kind (Mem.at gprScratchA 0) gprScratchB
    | _ => cached ← emitVecInst locs inst prev cached
  | .atomicLoad dst addr =>
    let m ← resolveAddr locs addr prev
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    movRM64 dr m
    cached ← finishGpr loc dr cached
  | .atomicStore addr val =>
    let m ← resolveAddr locs addr prev
    match arrGetD locs val.idx (.spill 0) with
    | .reg vr => movMR64 m vr
    | .spill off =>
      leaM gprScratchA m
      movRM64 gprScratchB (Mem.at 4 off)
      movMR64 (Mem.at gprScratchA 0) gprScratchB
  | .atomicAdd addr val =>
    let m ← resolveAddr locs addr prev
    let vloc := arrGetD locs val.idx (.spill 0)
    match vloc with
    | .reg vr => movRR gprScratchC vr
    | .spill off => movRM64 gprScratchC (Mem.at 4 off)
    lockXaddMem gprScratchC m
    cached ← storeGprC vloc gprScratchC cached
  | .cpuPause => emitList [0xf3, 0x90]
  | .storeImm kind base index scale disp imm =>
    let m ← resolveAddr locs { base, index, scale, disp } prev
    match kind with
    | .u8 => storeImm8 m imm.toInt
    | .u16 => storeImm16 m imm.toInt
    | .u32 => storeImm32 m imm.toInt
    | _ => storeImm64 m imm.toInt
  | .prefetchT0 addr =>
    let m ← resolveAddr locs addr prev
    memOp false [0x0f, 0x18] 1 m
  | .jmp target =>
    if !fallthroughHitsLabel func.insts ii target (nInsts - ii) then
      jmpLocal target.toNat
  | .branchZ cond target =>
    let r ← loadGprC (arrGetD locs cond.idx (.spill 0)) gprScratchA prev
    testRR r r
    jccLocal 0x4 target.toNat
  | .branchICmpImm op a imm target =>
    let r ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
    cmpRI r imm.toInt
    jccLocal (icmpCc op) target.toNat
  | .branchICmp op a b target =>
    let (ar, br) ← loadGprPair locs a b prev
    cmpRR ar br
    jccLocal (icmpCc op) target.toNat
  | .branchTest a b zero target =>
    let (ar, br) ← loadGprPair locs a b prev
    testRR ar br
    jccLocal (if zero then 0x4 else 0x5) target.toNat
  | .branchTestImm a imm zero target =>
    let r ← loadGprC (arrGetD locs a.idx (.spill 0)) gprScratchA prev
    testRI r imm.toInt
    jccLocal (if zero then 0x4 else 0x5) target.toNat
  | .lea dst addr =>
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    if addr.base.isNone then
      let ir ← loadGprC (arrGetD locs addr.index.idx (.spill 0)) gprScratchA prev
      leaNoBase dr ir (scaleOfU8 addr.scale) addr.disp.toInt
    else
      let m ← resolveAddr locs addr prev
      leaM dr m
    cached ← finishGpr loc dr cached
  | .call dst dstClass target argStart argLen =>
    match rcThunkKind rc inst with
    | some k =>
      let arg0 := (arrGetD func.callArgs argStart.toNat (VReg.none, .gpr)).1
      let obj := arrGetD locs arg0.idx (.spill 0)
      let r ← loadGprC obj gprScratchA prev
      if dstClass == .vec then
        testRI r 1
        emitList [0x75, 5]
      let bit : UInt64 := (1 : UInt64) <<< (k.toUInt64 * 16 + r.toUInt64)
      fl := fl ||| (bit <<< 24)
      callLabel (rtRc + k.toNat * 16 + r.toNat).toUInt32
      cached := match obj with | .spill off => (off : Int) | .reg _ => prev
    | none =>
      let sa ← emitCallArgSetup locs func.callArgs argStart argLen true wide
      let isActor := argLen == 1 && match rc with | some st => st.allocCtor == target | none => false
      if isActor then
        fl := fl ||| ((1 : UInt64) <<< 56)
        callLabel rtActor.toUInt32
      else
        callFunc target
      if sa > 0 then addRI 4 sa
      if dst.isSome then
        let fused := dstClass == .gpr && ii < nInsts &&
          match arrGetD func.insts ii .fence with
          | .ret (some (rv, .gpr)) => rv == dst
          | _ => false
        if fused then
          epi ← emitRet alloc needsFp epi
          nextIi := ii + 1
        else
          match dstClass with
          | .gpr => cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
          | .vec => storeVecW (arrGetD locs dst.idx (.spill 0)) 0 wide
          | .mask => pure ()
  | .indirectCall dst dstClass fvr argStart argLen =>
    match arrGetD locs fvr.idx (.spill 0) with
    | .reg fr => movRR gprScratchC fr
    | .spill off => movRM64 gprScratchC (Mem.at 4 off)
    let sa ← emitCallArgSetup locs func.callArgs argStart argLen true wide
    callR gprScratchC
    if sa > 0 then addRI 4 sa
    if dst.isSome then
      let fused := dstClass == .gpr && ii < nInsts &&
        match arrGetD func.insts ii .fence with
        | .ret (some (rv, .gpr)) => rv == dst
        | _ => false
      if fused then
        epi ← emitRet alloc needsFp epi
        nextIi := ii + 1
      else
        match dstClass with
        | .gpr => cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
        | .vec => storeVecW (arrGetD locs dst.idx (.spill 0)) 0 wide
        | .mask => pure ()
  | .tailCall target argStart argLen =>
    let _ ← emitCallArgSetup locs func.callArgs argStart argLen false wide
    emitEpilogue alloc needsFp
    jmpFunc target
  | .syscall dst num argStart argLen =>
    let nArgs := argLen.toNat
    let mut sp : Array (UInt8 × VReg) := Array.mkEmpty nArgs
    for k in [0:nArgs] do
      let (a, _) := arrGetD func.callArgs (argStart.toNat + k) (VReg.none, .gpr)
      sp := sp.push (arrGetD sysGprArr k 0, a)
    let numLoc := arrGetD locs num.idx (.spill 0)
    let pushNum := match numLoc with
      | .reg nr => Id.run do
        let mut hit := false
        for k in [0:nArgs] do
          if arrGetD sysGprArr k 0 == nr then hit := true
        return hit
      | .spill _ => false
    match numLoc with
    | .reg nr => if pushNum then push nr
    | .spill _ => pure ()
    emitLoadArgs locs sp (if pushNum then 8 else 0) false wide
    match numLoc with
    | .reg nr => if pushNum then pop 0 else movRR 0 nr
    | .spill off => movRM64 0 (Mem.at 4 off)
    syscall
    cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
  | .clockNs dst =>
    fl := fl ||| 1
    callLabel rtClock.toUInt32
    cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
  | .mmapAnon dst bytes =>
    fl := fl ||| 2
    let r ← loadGprC (arrGetD locs bytes.idx (.spill 0)) gprScratchA prev
    movRR 7 r
    callLabel rtMmap.toUInt32
    cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
  | .munmap ptr bytes =>
    fl := fl ||| 4
    let (pr, br) ← loadGprPair locs ptr bytes prev
    emitParallelMoves #[(7, pr), (6, br)] gprScratchA false wide
    callLabel rtMunmap.toUInt32
  | .printI64 val =>
    let r ← loadGprC (arrGetD locs val.idx (.spill 0)) gprScratchA prev
    let fusedCh : Option UInt8 :=
      match func.insts[ii]? with
      | some (.printStr roOff 1) =>
        if arrGetD func.loopDepths ii 0 == arrGetD func.loopDepths ii0 0 then
          if h : roOff.toNat < rodata.size then some rodata[roOff.toNat] else none
        else none
      | _ => none
    match fusedCh with
    | some ch =>
      fl := fl ||| 256
      movRR 7 r
      movImm64 2 ch.toNat
      callLabel rtPrintI64Tail.toUInt32
      nextIi := ii + 1
    | none =>
      fl := fl ||| 16
      movRR 7 r
      callLabel rtPrintI64.toUInt32
  | .stackAddr dst off =>
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    leaM dr (Mem.at 4 off.toNat)
    cached ← finishGpr loc dr cached
  | .fence => emitList [0x0f, 0xae, 0xf0]
  | .leaFunc dst target =>
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    leaFunc dr target
    cached ← finishGpr loc dr cached
  | .spawnThread dst fn arg stackTop =>
    fl := fl ||| 512
    emitLoadArgs locs #[(7, fn), (6, arg), (2, stackTop)] 0 false wide
    callLabel rtSpawn.toUInt32
    cached ← storeGprC (arrGetD locs dst.idx (.spill 0)) 0 cached
  | .leaRodata dst roOff =>
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    leaRodata dr roOff
    cached ← finishGpr loc dr cached
  | .leaBss dst bssOff =>
    let loc := arrGetD locs dst.idx (.spill 0)
    let dr := dstGpr loc
    leaBss dr bssOff
    cached ← finishGpr loc dr cached
  | .printStr roOff len =>
    fl := fl ||| 8
    leaRodata 7 roOff
    movImm64 2 len.toNat
    callLabel rtPrintStr.toUInt32
  | .exit code =>
    let cr ← loadGprC (arrGetD locs code.idx (.spill 0)) gprScratchA prev
    movRR 7 cr
    movImm64 0 60
    syscall
  | .ret val =>
    match val with
    | some (v, cls) =>
      match cls with
      | .gpr =>
        let r ← loadGprC (arrGetD locs v.idx (.spill 0)) 0 prev
        movRR 0 r
      | .vec =>
        if wide then
          let r ← loadVec (arrGetD locs v.idx (.spill 0)) 0
          vmovupsZmmRR 0 r
        else
          let r ← loadVecW (arrGetD locs v.idx (.spill 0)) vecScratchA false
          movupsRR 0 r
      | .mask => pure ()
    | none => pure ()
    epi ← emitRet alloc needsFp epi
  | _ => cached ← emitVecInst locs inst prev cached
  pure (nextIi, cached, epi, fl)

def emitInstsLoop (func : IrFunc) (alloc : Allocation) (rc : Option RtStubs) (wide needsFp : Bool)
    (rodata : ByteArray) :
    Nat → Nat → Int → Option (Nat × Nat) → EmitFlags → AsmM EmitFlags
  | 0, _, _, _, fl => pure fl
  | fuel + 1, ii, cached, epi, fl => do
    if ii ≥ func.insts.size then pure fl
    else
      let (nextIi, cached', epi', fl') ← emitOneInst func alloc rc wide needsFp rodata ii cached epi fl
      emitInstsLoop func alloc rc wide needsFp rodata fuel nextIi cached' epi' fl'

def emitFuncPass (func : IrFunc) (alloc : Allocation) (rc : Option RtStubs) (wide needsFp : Bool)
    (rodata : ByteArray) (gprMoves : Array (Loc × UInt8))
    (vecMoves : Array (Loc × UInt8)) (stackLoads : Array (Loc × Int)) (fl0 : EmitFlags) : AsmM EmitFlags := do
emitPrologue alloc needsFp
if gprMoves.size > 0 then
  let mut rm : Array (UInt8 × UInt8) := #[]
  for i in [0:gprMoves.size] do
    let (dst, src) := arrGetD gprMoves i (.reg 0, 0)
    match dst with
    | .spill off => movMR64 (Mem.at 4 off) src
    | .reg r => rm := rm.push (r, src)
  emitParallelMoves rm gprScratchA false wide
if vecMoves.size > 0 then
  let mut rm : Array (UInt8 × UInt8) := #[]
  for i in [0:vecMoves.size] do
    let (dst, src) := arrGetD vecMoves i (.reg 0, 0)
    match dst with
    | .spill off => storeVecW (.spill off) src wide
    | .reg r => rm := rm.push (r, src)
  emitParallelMoves rm vecScratchA true wide
for i in [0:stackLoads.size] do
  let (dst, rbpOff) := arrGetD stackLoads i (.reg 0, 0)
  match dst with
  | .reg r => movRM64 r (Mem.at 5 rbpOff)
  | .spill off =>
    movRM64 gprScratchA (Mem.at 5 rbpOff)
    movMR64 (Mem.at 4 off) gprScratchA
emitInstsLoop func alloc rc wide needsFp rodata (func.insts.size + 1) 0 noSpill none fl0

def emitIrFunc (fidx : Nat) (func : IrFunc) (rc : Option RtStubs) (rodata : ByteArray)
    (fl0 : EmitFlags) : AsmM EmitFlags := do
  let wide := funcWideVec func
  let alloc := allocate rc func
  let locs := alloc.locs
  let mut gprMoves : Array (Loc × UInt8) := #[]
  let mut vecMoves : Array (Loc × UInt8) := #[]
  let mut stackLoads : Array (Loc × Int) := #[]
  let mut stackIdx : Int := 0
  for i in [0:func.params.size] do
    let (vr, ty) := arrGetD func.params i (VReg.none, .i64)
    let dst := arrGetD locs vr.idx (.spill 0)
    match ty.regClass with
    | .gpr =>
      if gprMoves.size < 6 then
        gprMoves := gprMoves.push (dst, arrGetD abiGprArr gprMoves.size 0)
      else
        stackLoads := stackLoads.push (dst, 16 + stackIdx * 8)
        stackIdx := stackIdx + 1
    | .vec =>
      if vecMoves.size < 8 then
        vecMoves := vecMoves.push (dst, vecMoves.size.toUInt8)
      else throw "more than 8 vector/float parameters unsupported"
    | .mask => throw "mask parameters unsupported"
  let needsFp := alloc.hasVecSpill || stackLoads.size > 0
  let a ← get
  if fidx ≥ a.funcLabels.size then throw s!"fn #{fidx} out of range"
  let start := a.base + a.code.size
  let fstart := a.fixups.size
  set { a with funcLabels := aset a.funcLabels fidx (some start), longBranches := #[],
                 localLabels := #[], localBranches := #[], retSites := #[] }
  let mut finalFl ← emitFuncPass func alloc rc wide needsFp rodata gprMoves vecMoves stackLoads fl0
  let mut passes := 1
  let mut virt : Option (Except String Nat) := none
  let ovf1 ← patchLocal fidx
  if ovf1 then
    virt ← modifyGet fun s => relaxVirtual fidx start fstart s
  match virt with
  | some (.error e) => throw e
  | some (.ok p) => passes := p
  | none => pure ()
  if ovf1 && virt.isNone then
    let rec relax (p : Nat) : Nat → AsmM (EmitFlags × Nat)
      | 0 => throw s!"branch relaxation of fn #{fidx} did not converge"
      | fuel + 1 => do
        resetPassTo start fstart
        let flNext ← emitFuncPass func alloc rc wide needsFp rodata gprMoves vecMoves stackLoads fl0
        if ← patchLocal fidx then relax (p + 1) fuel
        else pure (flNext, p)
    let (fl2, p2) ← relax 2 ((← get).localBranches.size + 1)
    finalFl := fl2
    passes := p2
  let s ← get
  let nShort := (s.localBranches.filter (·.short)).size
  let st : FuncStat :=
    { fidx, start, size := s.base + s.code.size - start, short := nShort, long := s.localBranches.size - nShort, passes }
  set { s with stats := s.stats.push st,
               localLabels := #[], localBranches := #[], longBranches := #[], retSites := #[] }
  pure finalFl

def emitRuntime (mainId : UInt32) (mainPlen : UInt8) (needs : UInt32) : AsmM Unit := do
  label rtStart
  let exitNr : Int := if (needs &&& 512) != 0 then 231 else 60
  if mainPlen == 0 then
    callFunc mainId
    xchgEaxEdi
    movImm64 0 exitNr
    syscall
  else
    movRM64 7 (Mem.at 4 0)
    leaM 6 (Mem.at 4 8)
    if mainPlen ≥ 3 then
      leaM 2 (Mem.idx 6 7 .s8 8)
    callFunc mainId
    xchgEaxEdi
    movImm64 0 exitNr
    syscall
  if (needs &&& 1) != 0 then
    label rtClock
    subRI 4 16
    movImm64 7 1
    movRR 6 4
    movImm64 0 228
    syscall
    movRM64 0 (Mem.at 4 0)
    imulRRI 0 0 1000000000
    movRM64 2 (Mem.at 4 8)
    addRR 0 2
    addRI 4 16
    ret
  if (needs &&& 2) != 0 then
    label rtMmap
    movRR 6 7
    movImm64 7 0
    movImm64 2 3
    movImm64 10 0x22
    movImm64 8 (-1)
    movImm64 9 0
    movImm64 0 9
    syscall
    ret
  if (needs &&& 4) != 0 then
    label rtMunmap
    movImm64 0 11
    syscall
    ret
  if (needs &&& 8) != 0 then
    label rtPrintStr
    movRR 6 7
    emitList [0x6a, 1, 0x5f, 0x6a, 1, 0x58]
    syscall
    ret
  if (needs &&& 16) != 0 then
    label rtPrintI64
    movRR 6 4
    movRR 0 7
    movRR 9 0
    sarRI 9 63
    xorRR 0 9
    subRR 0 9
    emitList [0x6a, 10, 0x59]
    label rtPiLoop
    zeroEdx
    divR 1
    emitList [0x80, 0xc2, 0x30]
    unaryR 0xff 1 6
    movMR8 (Mem.at 6 0) 2
    testRR 0 0
    jcc 0x5 rtPiLoop.toUInt32
    testRR 9 9
    jcc 0x4 rtPiEmit.toUInt32
    unaryR 0xff 1 6
    emitList [0xc6, 0x06, 0x2d]
    label rtPiNonneg
    label rtPiEmit
    movRR 2 4
    subRR 2 6
    emitList [0x31, 0xff, 0xff, 0xc7, 0xff, 0xc0]
    syscall
    ret
  if (needs &&& 256) != 0 then
    label rtPrintI64Tail
    movRR 0 7
    emitList [0x6a, 1, 0x5f, 0x6a, 10, 0x59]
    leaM 6 (Mem.at 4 (-1))
    movMR8 (Mem.at 6 0) 2
    movRR 9 0
    sarRI 9 63
    xorRR 0 9
    subRR 0 9
    label rtPiTailLoop
    zeroEdx
    divR 1
    emitList [0x80, 0xc2, 0x30]
    unaryR 0xff 1 6
    movMR8 (Mem.at 6 0) 2
    testRR 0 0
    jcc 0x5 rtPiTailLoop.toUInt32
    testRR 9 9
    jcc 0x4 rtPiTailSkip.toUInt32
    unaryR 0xff 1 6
    emitList [0xc6, 0x06, 0x2d]
    label rtPiTailSkip
    movRR 2 4
    subRR 2 6
    emitList [0xff, 0xc0]
    syscall
    ret
  if (needs &&& 512) != 0 then
    label rtSpawn
    movRR 8 7
    leaM 9 (Mem.at 2 (-32))
    movMR64 (Mem.at 9 0) 8
    movMR64 (Mem.at 9 8) 6
    movRR 6 9
    movImm64 11 1
    movMR64 (Mem.at 9 24) 11
    leaM 10 (Mem.at 9 24)
    movImm64 7 0x250f00
    movImm64 2 0
    movImm64 8 0
    movImm64 0 56
    syscall
    testRR 0 0
    jcc 0x4 rtSpawnChild.toUInt32
    ret
    label rtSpawnChild
    movRR 4 9
    movRM64 0 (Mem.at 4 0)
    movRM64 7 (Mem.at 4 8)
    callR 0
    movRR 7 0
    movImm64 0 60
    syscall
    emitList [0x0f, 0x0b]

def emitJ8 (op : UInt8) : AsmM Nat := do
  emit2 op 0
  let p ← here
  pure (p - 1)

def patchHere (pts : List Nat) : AsmM Unit := do
  let p ← here
  for a in pts do
    patch8 a (toU8 ((p : Int) - (a + 1)))

def emitRtStubs (rc : RtStubs) (rcUsed : UInt64) : AsmM Unit := do
  for k in [0:2] do
    for r in [0:16] do
      let bit : UInt64 := (1 : UInt64) <<< (k * 16 + r).toUInt64
      if (rcUsed &&& bit) != 0 then
        let reg : UInt8 := r.toUInt8
        label (rtRc + k * 16 + r)
        testRR reg reg
        let z ← emitJ8 0x74
        memOp false [0x83] 7 (Mem.at reg 0)
        emit k.toUInt8
        let (imm, one) ←
          if k == 0 then do
            let i0 ← emitJ8 0x74
            pure (i0, none)
          else do
            let i0 ← emitJ8 0x72
            let o0 ← emitJ8 0x74
            pure (i0, some o0)
        cmpRipI8 true .bss rc.mtBss 0
        let mt ← emitJ8 0x75
        memOp false [0xff] k.toUInt8 (Mem.at reg 0)
        patchHere [z, imm]
        ret
        if k == 0 then
          patchHere [mt]
          emit 0xf0
          memOp false [0xff] 0 (Mem.at reg 0)
          ret
        else
          match one with
          | some o0 => patchHere [o0, mt]
          | none => patchHere [mt]
          push 7
          movRR 7 reg
          jmpLabel (rtRcSlow + k).toUInt32
  if (rcUsed &&& ((1 : UInt64) <<< 32)) != 0 then
    label rtActor
    movRR32 2 7
    shrRI 2 16
    movRR32 6 7
    shrRI 6 8
    movzxRR 0xb6 6 6
    movzxRR 0xb6 7 7
    jmpFunc rc.allocCtor
  let saveRegs : Array UInt8 := #[0, 1, 2, 6, 8, 9, 10, 11]
  if ((rcUsed >>> 16) &&& 0xffff) != 0 then
    label (rtRcSlow + 1)
    for i in [0:saveRegs.size] do
      push (arrGetD saveRegs i 0)
    movImm64 6 1
    callFunc rc.dec
    for i in [0:saveRegs.size] do
      pop (arrGetD saveRegs (saveRegs.size - 1 - i) 0)
    pop 7
    ret

def emitProgram (funcs : Array IrFunc) (order : Array Nat) (nRt : Nat) (mainId : UInt32)
    (mainPlen : UInt8) (rc : Option RtStubs) (rodata : ByteArray) (bssLen : Nat) :
    Except String (ByteArray × Nat × Array FuncStat) :=
  let estCode := funcs.size * 96 + 4096
  let a0 := Asm.new rtLabelCount funcs.size estCode
  let prog : AsmM (ByteArray × Nat × Array FuncStat) := do
    let mut fl : EmitFlags := 0
    for k in [0:order.size] do
      let idx := arrGetD order k 0
      if k < nRt then alignTo 16
      fl ← emitIrFunc idx (arrGetD funcs idx {}) rc rodata fl
    emitRuntime mainId mainPlen (fl &&& 0xFFFFFF).toUInt32
    match rc with
    | some st => if (fl >>> 24) != 0 then emitRtStubs st (fl >>> 24)
    | none => pure ()
    alignTo 16
    let st := (← get).stats
    let (code, entry) ← finish rtStart rodata.size bssLen
    pure (code, entry, st)
  match AsmM.exec prog a0 with
  | .error e => .error e
  | .ok (res, _) => .ok res

end Martel.Emit
