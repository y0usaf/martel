import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def mpzLimbs : Int := 24

def pArg (ps : Array VReg) (i : Nat) : VReg := arrGetD ps i VReg.none

def mask32 (v : VReg) : BldM VReg := un .zeroExt32 v

def ldDigit (base idx : VReg) : BldM VReg := loadIdx .u32 base idx 4 0

def stDigit (base idx val : VReg) : BldM Unit := storeIdx .u32 base idx 4 0 val

def boxRaw (v : VReg) : BldM VReg := do
  let sh ← ibinImm .shl v 1
  ibinImm .or sh 1

def forUp (lo hi : VReg) (body : VReg → BldM Unit) : BldM Unit := do
  let i ← allocI64
  mov i lo
  let lTop ← freshLbl
  let lEnd ← freshLbl
  label lTop
  brCmp .uge i hi lEnd
  body i
  let i1 ← ibinImm .add i 1
  mov i i1
  jmp lTop
  label lEnd

def stripDigits (ptr nd : VReg) : BldM Unit := do
  let lTop ← freshLbl
  let lEnd ← freshLbl
  label lTop
  brCmpImm .eq nd 0 lEnd
  let d ← loadIdx .u32 ptr nd 4 (-4)
  brCmpImm .ne d 0 lEnd
  let n1 ← ibinImm .sub nd 1
  mov nd n1
  jmp lTop
  label lEnd

def unpackNat (x slot : VReg) : BldM (VReg × VReg) := do
  let ptr ← allocI64
  let nd ← allocI64
  let lBig ← freshLbl
  let lDone ← freshLbl
  brTestImm x 1 true lBig
  let v ← ibinImm .ushr x 1
  store .i64 slot 0 v
  mov ptr slot
  let c2 ← cI64 2
  mov nd c2
  jmp lDone
  label lBig
  let sz ← load .u32 x 12
  let sx ← ibinImm .shl sz 32
  let ss ← ibinImm .shr sx 32
  let lPos ← freshLbl
  brCmpImm .ge ss 0 lPos
  let z ← cI64 0
  let neg ← ibin .sub z ss
  mov ss neg
  label lPos
  let p0 ← ibinImm .add x mpzLimbs
  mov ptr p0
  let n2 ← ibinImm .shl ss 1
  mov nd n2
  label lDone
  stripDigits ptr nd
  pure (ptr, nd)

def intUnbox (x : VReg) : BldM VReg := do
  let s ← ibinImm .shl x 31
  ibinImm .shr s 32

def intBox (v : VReg) : BldM VReg := do
  let z ← mask32 v
  boxRaw z

def buildMpzNew (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let nl := pArg ps 0
  let by8 ← ibinImm .shl nl 3
  let bytes ← ibinImm .add by8 mpzLimbs
  let obj ← call rt.alloc #[bytes]
  storeImm .u32 obj 0 1
  storeImm .u16 obj 4 0
  storeImm .u8 obj 6 0
  storeImm .u8 obj 7 tagBigInt.toNat
  store .u32 obj 8 nl
  storeImm .u32 obj 12 0
  let d ← ibinImm .add obj mpzLimbs
  store .i64 obj 16 d
  let z ← cI64 0
  forUp z nl fun i => do
    let zz ← cI64 0
    storeIdx .i64 d i 8 0 zz
  ret obj

def stripLimbs (obj : VReg) : BldM VReg := do
  let n ← load .u32 obj 8
  let lTop ← freshLbl
  let lEnd ← freshLbl
  label lTop
  brCmpImm .eq n 0 lEnd
  let l ← loadIdx .i64 obj n 8 (mpzLimbs - 8)
  brCmpImm .ne l 0 lEnd
  let n1 ← ibinImm .sub n 1
  mov n n1
  jmp lTop
  label lEnd
  pure n

def buildMpzNormNat (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let obj := pArg ps 0
  let n ← stripLimbs obj
  let lMulti ← freshLbl
  let lZero ← freshLbl
  brCmpImm .eq n 0 lZero
  brCmpImm .ne n 1 lMulti
  let l0 ← load .i64 obj mpzLimbs
  let top ← ibinImm .ushr l0 63
  brCmpImm .ne top 0 lMulti
  callVoid rt.free #[obj]
  let r ← boxRaw l0
  ret r
  label lZero
  callVoid rt.free #[obj]
  let one ← cI64 1
  ret one
  label lMulti
  store .u32 obj 12 n
  ret obj

def buildMpzNormInt (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let obj := pArg ps 0
  let neg := pArg ps 1
  let n ← stripLimbs obj
  let lMulti ← freshLbl
  let lZero ← freshLbl
  let lNeg ← freshLbl
  brCmpImm .eq n 0 lZero
  brCmpImm .ne n 1 lMulti
  let l0 ← load .i64 obj mpzLimbs
  brCmpImm .ne neg 0 lNeg
  let cmax ← cI64 0x7fffffff
  brCmp .ugt l0 cmax lMulti
  callVoid rt.free #[obj]
  let r ← boxRaw l0
  ret r
  label lNeg
  let cmin ← cI64 0x80000000
  brCmp .ugt l0 cmin lMulti
  callVoid rt.free #[obj]
  let z ← cI64 0
  let v ← ibin .sub z l0
  let r2 ← intBox v
  ret r2
  label lZero
  callVoid rt.free #[obj]
  let one ← cI64 1
  ret one
  label lMulti
  let lStore ← freshLbl
  let sz ← allocI64
  mov sz n
  brCmpImm .eq neg 0 lStore
  let z2 ← cI64 0
  let nn ← ibin .sub z2 n
  mov sz nn
  label lStore
  store .u32 obj 12 sz
  ret obj

def buildMpnAdd : IrFunc := buildFn 5 .unit fun ps => do
  let rp := pArg ps 0
  let ap := pArg ps 1
  let an := pArg ps 2
  let bp := pArg ps 3
  let bn := pArg ps 4
  let c ← cI64 0
  let z ← cI64 0
  forUp z an fun i => do
    let ai ← ldDigit ap i
    let bi ← allocI64
    let zb ← cI64 0
    mov bi zb
    let lNoB ← freshLbl
    brCmp .uge i bn lNoB
    let bv ← ldDigit bp i
    mov bi bv
    label lNoB
    let s0 ← ibin .add ai bi
    let s ← ibin .add s0 c
    let lo ← mask32 s
    stDigit rp i lo
    let cn ← ibinImm .ushr s 32
    mov c cn
  stDigit rp an c
  retVoid

def buildMpnSub : IrFunc := buildFn 5 .unit fun ps => do
  let rp := pArg ps 0
  let ap := pArg ps 1
  let an := pArg ps 2
  let bp := pArg ps 3
  let bn := pArg ps 4
  let br ← cI64 0
  let z ← cI64 0
  forUp z an fun i => do
    let ai ← ldDigit ap i
    let bi ← allocI64
    let zb ← cI64 0
    mov bi zb
    let lNoB ← freshLbl
    brCmp .uge i bn lNoB
    let bv ← ldDigit bp i
    mov bi bv
    label lNoB
    let t0 ← ibin .sub ai bi
    let t ← ibin .sub t0 br
    let lo ← mask32 t
    stDigit rp i lo
    let bn2 ← ibinImm .ushr t 63
    mov br bn2
  retVoid

def buildMpnMul : IrFunc := buildFn 5 .unit fun ps => do
  let rp := pArg ps 0
  let ap := pArg ps 1
  let an := pArg ps 2
  let bp := pArg ps 3
  let bn := pArg ps 4
  let z ← cI64 0
  forUp z an fun i => do
    let ai ← ldDigit ap i
    let lSkip ← freshLbl
    brCmpImm .eq ai 0 lSkip
    let c ← cI64 0
    let z2 ← cI64 0
    forUp z2 bn fun j => do
      let bj ← ldDigit bp j
      let ij ← ibin .add i j
      let rij ← ldDigit rp ij
      let p ← ibin .mul ai bj
      let t0 ← ibin .add p rij
      let t ← ibin .add t0 c
      let lo ← mask32 t
      stDigit rp ij lo
      let cn ← ibinImm .ushr t 32
      mov c cn
    let ib ← ibin .add i bn
    stDigit rp ib c
    label lSkip
  retVoid

def buildMpnCmp : IrFunc := buildFn 4 .i64 fun ps => do
  let ap := pArg ps 0
  let an := pArg ps 1
  let bp := pArg ps 2
  let bn := pArg ps 3
  let lLt ← freshLbl
  let lGt ← freshLbl
  brCmp .ult an bn lLt
  brCmp .ugt an bn lGt
  let i ← allocI64
  mov i an
  let lTop ← freshLbl
  let lEq ← freshLbl
  label lTop
  brCmpImm .eq i 0 lEq
  let i1 ← ibinImm .sub i 1
  mov i i1
  let x ← ldDigit ap i
  let y ← ldDigit bp i
  brCmp .ult x y lLt
  brCmp .ugt x y lGt
  jmp lTop
  label lEq
  let z ← cI64 0
  ret z
  label lLt
  let m ← cI64 (-1)
  ret m
  label lGt
  let o ← cI64 1
  ret o

def buildMpnDivMod (rt : RtIds) : IrFunc := buildFn 6 .unit fun ps => do
  let qp := pArg ps 0
  let rp := pArg ps 1
  let ap := pArg ps 2
  let an := pArg ps 3
  let bp := pArg ps 4
  let bn := pArg ps 5
  let lLong ← freshLbl
  brCmpImm .ne bn 1 lLong
  let d ← ldDigit bp (← cI64 0)
  let r ← cI64 0
  let i ← allocI64
  mov i an
  let lsTop ← freshLbl
  let lsEnd ← freshLbl
  label lsTop
  brCmpImm .eq i 0 lsEnd
  let i1 ← ibinImm .sub i 1
  mov i i1
  let ai ← ldDigit ap i
  let rh ← ibinImm .shl r 32
  let cur ← ibin .or rh ai
  let q ← ibin .udiv cur d
  let qd ← ibin .mul q d
  let rn ← ibin .sub cur qd
  mov r rn
  let lNoQ ← freshLbl
  brCmpImm .eq qp 0 lNoQ
  stDigit qp i q
  label lNoQ
  jmp lsTop
  label lsEnd
  let lNoR ← freshLbl
  brCmpImm .eq rp 0 lNoR
  stDigit rp (← cI64 0) r
  label lNoR
  retVoid
  label lLong
  let bn1 ← ibinImm .sub bn 1
  let top0 ← ldDigit bp bn1
  let top ← allocI64
  mov top top0
  let s ← cI64 0
  let lClz ← freshLbl
  let lClzEnd ← freshLbl
  label lClz
  brTestImm top 0x80000000 false lClzEnd
  let t2 ← ibinImm .shl top 1
  mov top t2
  let s2 ← ibinImm .add s 1
  mov s s2
  jmp lClz
  label lClzEnd
  let c32 ← cI64 32
  let rs ← ibin .sub c32 s
  let an1 ← ibinImm .add an 1
  let tot ← ibin .add an1 bn
  let bytes ← ibinImm .shl tot 2
  let scratch ← call rt.alloc #[bytes]
  let un := scratch
  let anb ← ibinImm .shl an1 2
  let vn ← ibin .add scratch anb
  let z ← cI64 0
  forUp z bn fun k => do
    let bk ← ldDigit bp k
    let hi ← ibin .shl bk s
    let lo ← allocI64
    let zl ← cI64 0
    mov lo zl
    let lFirst ← freshLbl
    brCmpImm .eq k 0 lFirst
    let km ← ibinImm .sub k 1
    let bkm ← ldDigit bp km
    let lv ← ibin .ushr bkm rs
    mov lo lv
    label lFirst
    let v ← ibin .or hi lo
    let v32 ← mask32 v
    stDigit vn k v32
  let an1d ← ibinImm .sub an 1
  let atop ← ldDigit ap an1d
  let utop ← ibin .ushr atop rs
  stDigit un an utop
  let z1 ← cI64 0
  forUp z1 an fun k => do
    let ak ← ldDigit ap k
    let hi ← ibin .shl ak s
    let lo ← allocI64
    let zl ← cI64 0
    mov lo zl
    let lFirst ← freshLbl
    brCmpImm .eq k 0 lFirst
    let km ← ibinImm .sub k 1
    let akm ← ldDigit ap km
    let lv ← ibin .ushr akm rs
    mov lo lv
    label lFirst
    let v ← ibin .or hi lo
    let v32 ← mask32 v
    stDigit un k v32
  let vtop ← ldDigit vn bn1
  let bn2 ← ibinImm .sub bn 2
  let vsec ← ldDigit vn bn2
  let j0 ← ibin .sub an bn
  let j ← allocI64
  mov j j0
  let lJ ← freshLbl
  let lJEnd ← freshLbl
  label lJ
  brCmpImm .lt j 0 lJEnd
  let jb ← ibin .add j bn
  let ujb ← ldDigit un jb
  let jb1 ← ibinImm .sub jb 1
  let ujb1 ← ldDigit un jb1
  let jb2 ← ibinImm .sub jb 2
  let ujb2 ← ldDigit un jb2
  let numh ← ibinImm .shl ujb 32
  let num ← ibin .or numh ujb1
  let qh0 ← ibin .udiv num vtop
  let qhat ← allocI64
  mov qhat qh0
  let qv ← ibin .mul qh0 vtop
  let rh0 ← ibin .sub num qv
  let rhat ← allocI64
  mov rhat rh0
  let lAgain ← freshLbl
  let lFix ← freshLbl
  let lOk ← freshLbl
  let cB ← cI64 0x100000000
  label lAgain
  brCmp .uge qhat cB lFix
  let lhs ← ibin .mul qhat vsec
  let rsh ← ibinImm .shl rhat 32
  let rhs ← ibin .or rsh ujb2
  brCmp .ugt lhs rhs lFix
  jmp lOk
  label lFix
  let qd ← ibinImm .sub qhat 1
  mov qhat qd
  let ra ← ibin .add rhat vtop
  mov rhat ra
  brCmp .ult rhat cB lAgain
  label lOk
  let k ← cI64 0
  let z2 ← cI64 0
  forUp z2 bn fun ii => do
    let vi ← ldDigit vn ii
    let p ← ibin .mul qhat vi
    let ij ← ibin .add ii j
    let uij ← ldDigit un ij
    let pl ← mask32 p
    let t0 ← ibin .sub uij k
    let t ← ibin .sub t0 pl
    let t32 ← mask32 t
    stDigit un ij t32
    let ph ← ibinImm .ushr p 32
    let th ← ibinImm .shr t 32
    let kn ← ibin .sub ph th
    mov k kn
  let ujbN ← ldDigit un jb
  let tl ← ibin .sub ujbN k
  let tl32 ← mask32 tl
  stDigit un jb tl32
  let lNoAdd ← freshLbl
  brCmpImm .ge tl 0 lNoAdd
  let qd2 ← ibinImm .sub qhat 1
  mov qhat qd2
  let c ← cI64 0
  let z3 ← cI64 0
  forUp z3 bn fun ii => do
    let ij ← ibin .add ii j
    let uij ← ldDigit un ij
    let vi ← ldDigit vn ii
    let t0 ← ibin .add uij vi
    let t ← ibin .add t0 c
    let t32 ← mask32 t
    stDigit un ij t32
    let cn ← ibinImm .ushr t 32
    mov c cn
  let ujb2b ← ldDigit un jb
  let sm ← ibin .add ujb2b c
  let sm32 ← mask32 sm
  stDigit un jb sm32
  label lNoAdd
  let lNoQ ← freshLbl
  brCmpImm .eq qp 0 lNoQ
  let q32 ← mask32 qhat
  stDigit qp j q32
  label lNoQ
  let jn ← ibinImm .sub j 1
  mov j jn
  jmp lJ
  label lJEnd
  let lNoR2 ← freshLbl
  brCmpImm .eq rp 0 lNoR2
  let z4 ← cI64 0
  forUp z4 bn fun ii => do
    let ui ← ldDigit un ii
    let i1 ← ibinImm .add ii 1
    let ui1 ← ldDigit un i1
    let lo ← ibin .ushr ui s
    let hi ← ibin .shl ui1 rs
    let v ← ibin .or lo hi
    let v32 ← mask32 v
    stDigit rp ii v32
  label lNoR2
  callVoid rt.free #[scratch]
  retVoid

def limbsFor (nd : VReg) : BldM VReg := do
  let t ← ibinImm .add nd 1
  ibinImm .ushr t 1

def emitNatBinSlow (a b : VReg) : BldM (VReg × VReg × VReg × VReg) := do
  let off ← allocStack 16
  let sa ← stackAddr off
  let sb ← stackAddr (off + 8)
  let (ap, an) ← unpackNat a sa
  let (bp, bn) ← unpackNat b sb
  pure (ap, an, bp, bn)

def buildNatAdd (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let ua ← ibinImm .ushr a 1
  let ub ← ibinImm .ushr b 1
  let s ← ibin .add ua ub
  let top ← ibinImm .ushr s 63
  brCmpImm .ne top 0 lSlow
  let r ← boxRaw s
  ret r
  label lSlow
  let (ap0, an0, bp0, bn0) ← emitNatBinSlow a b
  let ap ← allocI64
  let an ← allocI64
  let bp ← allocI64
  let bn ← allocI64
  mov ap ap0
  mov an an0
  mov bp bp0
  mov bn bn0
  let lOrd ← freshLbl
  brCmp .uge an bn lOrd
  mov ap bp0
  mov an bn0
  mov bp ap0
  mov bn an0
  label lOrd
  let an1 ← ibinImm .add an 1
  let nl ← limbsFor an1
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  callVoid rt.mpnAdd #[rp, ap, an, bp, bn]
  let res ← call rt.mpzNormNat #[obj]
  ret res

def buildNatSub (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  let lZero ← freshLbl
  brTestImm both 1 true lSlow
  brCmp .ult a b lZero
  let d ← ibin .sub a b
  let r ← ibinImm .or d 1
  ret r
  label lZero
  let one ← cI64 1
  ret one
  label lSlow
  let (ap, an, bp, bn) ← emitNatBinSlow a b
  let c ← call rt.mpnCmp #[ap, an, bp, bn]
  brCmpImm .le c 0 lZero
  let nl ← limbsFor an
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  callVoid rt.mpnSub #[rp, ap, an, bp, bn]
  let res ← call rt.mpzNormNat #[obj]
  ret res

def buildNatMul (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  let lZero ← freshLbl
  brTestImm both 1 true lSlow
  let ua ← ibinImm .ushr a 1
  let ub ← ibinImm .ushr b 1
  let orv ← ibin .or ua ub
  let hi ← ibinImm .ushr orv 31
  brCmpImm .ne hi 0 lSlow
  let p ← ibin .mul ua ub
  let r ← boxRaw p
  ret r
  label lZero
  let one ← cI64 1
  ret one
  label lSlow
  let (ap, an, bp, bn) ← emitNatBinSlow a b
  brCmpImm .eq an 0 lZero
  brCmpImm .eq bn 0 lZero
  let tot ← ibin .add an bn
  let nl ← limbsFor tot
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  callVoid rt.mpnMul #[rp, ap, an, bp, bn]
  let res ← call rt.mpzNormNat #[obj]
  ret res

def buildNatDivMod (rt : RtIds) (isMod : Bool) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  let lDiv0 ← freshLbl
  let lSmall ← freshLbl
  brTestImm both 1 true lSlow
  let ua ← ibinImm .ushr a 1
  let ub ← ibinImm .ushr b 1
  brCmpImm .eq ub 0 lDiv0
  let q ← ibin (if isMod then .umod else .udiv) ua ub
  let r ← boxRaw q
  ret r
  label lSlow
  let (ap, an, bp, bn) ← emitNatBinSlow a b
  brCmpImm .eq bn 0 lDiv0
  let c ← call rt.mpnCmp #[ap, an, bp, bn]
  brCmpImm .lt c 0 lSmall
  let z ← cI64 0
  if isMod then
    let nl ← limbsFor bn
    let obj ← call rt.mpzNew #[nl]
    let rp ← ibinImm .add obj mpzLimbs
    callVoid rt.mpnDivMod #[z, rp, ap, an, bp, bn]
    let res ← call rt.mpzNormNat #[obj]
    ret res
  else
    let d0 ← ibin .sub an bn
    let d1 ← ibinImm .add d0 1
    let nl ← limbsFor d1
    let obj ← call rt.mpzNew #[nl]
    let qp ← ibinImm .add obj mpzLimbs
    callVoid rt.mpnDivMod #[qp, z, ap, an, bp, bn]
    let res ← call rt.mpzNormNat #[obj]
    ret res
  label lSmall
  if isMod then
    emitIncInline rt a 1
    ret a
  else
    let one ← cI64 1
    ret one
  label lDiv0
  if isMod then
    emitIncInline rt a 1
    ret a
  else
    let one ← cI64 1
    ret one

def buildNatCmp (rt : RtIds) (op : CmpOp) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let uop : CmpOp := match op with
    | .lt => .ult
    | .le => .ule
    | o => o
  let r ← icmp uop a b
  ret r
  label lSlow
  let (ap, an, bp, bn) ← emitNatBinSlow a b
  let c ← call rt.mpnCmp #[ap, an, bp, bn]
  let r2 ← icmpImm op c 0
  ret r2

def buildNatShift (rt : RtIds) (isRight : Bool) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let lZero ← freshLbl
  let lSlow ← freshLbl
  let k ← allocI64
  let lKs ← freshLbl
  let lK ← freshLbl
  brTestImm b 1 false lKs
  if isRight then
    jmp lZero
  else
    let big ← cI64 0x7fffffff
    mov k big
    jmp lK
  label lKs
  let kv ← ibinImm .ushr b 1
  mov k kv
  label lK
  brTestImm a 1 true lSlow
  let ua ← ibinImm .ushr a 1
  if isRight then
    brCmpImm .uge k 64 lZero
    let v ← ibin .ushr ua k
    let r ← boxRaw v
    ret r
  else
    brCmpImm .ugt k 62 lSlow
    let c63 ← cI64 63
    let sh ← ibin .sub c63 k
    let hi ← ibin .ushr ua sh
    brCmpImm .ne hi 0 lSlow
    let v ← ibin .shl ua k
    let r ← boxRaw v
    ret r
  label lSlow
  let off ← allocStack 8
  let sa ← stackAddr off
  let (ap, an) ← unpackNat a sa
  brCmpImm .eq an 0 lZero
  let ds ← ibinImm .ushr k 5
  let bs ← ibinImm .and k 31
  let c32 ← cI64 32
  let rbs ← ibin .sub c32 bs
  if isRight then
    brCmp .uge ds an lZero
    let rd ← ibin .sub an ds
    let nl ← limbsFor rd
    let obj ← call rt.mpzNew #[nl]
    let rp ← ibinImm .add obj mpzLimbs
    let z ← cI64 0
    forUp z rd fun i => do
      let src ← ibin .add i ds
      let lo0 ← ldDigit ap src
      let lo ← ibin .ushr lo0 bs
      let hi ← allocI64
      let zh ← cI64 0
      mov hi zh
      let src1 ← ibinImm .add src 1
      let lNoHi ← freshLbl
      brCmp .uge src1 an lNoHi
      let h0 ← ldDigit ap src1
      mov hi h0
      label lNoHi
      let hs ← ibin .shl hi rbs
      let v ← ibin .or lo hs
      let v32 ← mask32 v
      stDigit rp i v32
    let res ← call rt.mpzNormNat #[obj]
    ret res
  else
    let rd0 ← ibin .add an ds
    let rd ← ibinImm .add rd0 1
    let nl ← limbsFor rd
    let obj ← call rt.mpzNew #[nl]
    let rp ← ibinImm .add obj mpzLimbs
    let c ← cI64 0
    let z ← cI64 0
    forUp z an fun i => do
      let ai ← ldDigit ap i
      let sh ← ibin .shl ai bs
      let v ← ibin .or sh c
      let v32 ← mask32 v
      let dst ← ibin .add i ds
      stDigit rp dst v32
      let cn ← ibinImm .ushr v 32
      mov c cn
    let dl ← ibin .add an ds
    stDigit rp dl c
    let res ← call rt.mpzNormNat #[obj]
    ret res
  label lZero
  let one ← cI64 1
  ret one

def buildNatBitop (rt : RtIds) (op : IBinOp) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let r0 ← ibin op a b
  let r ← ibinImm .or r0 1
  ret r
  label lSlow
  let (ap, an, bp, bn) ← emitNatBinSlow a b
  let n ← allocI64
  mov n an
  let lN ← freshLbl
  if op == .and then
    brCmp .ule an bn lN
    mov n bn
  else
    brCmp .uge an bn lN
    mov n bn
  label lN
  let nl ← limbsFor n
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  let z ← cI64 0
  forUp z n fun i => do
    let x ← allocI64
    let y ← allocI64
    let zx ← cI64 0
    mov x zx
    mov y zx
    let lNx ← freshLbl
    brCmp .uge i an lNx
    let xv ← ldDigit ap i
    mov x xv
    label lNx
    let lNy ← freshLbl
    brCmp .uge i bn lNy
    let yv ← ldDigit bp i
    mov y yv
    label lNy
    let v ← ibin op x y
    stDigit rp i v
  let res ← call rt.mpzNormNat #[obj]
  ret res

def buildNatPow (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let base := pArg ps 0
  let ex := pArg ps 1
  let e ← call rt.uintOfNat #[ex]
  let acc ← cI64 3
  let cur ← allocI64
  mov cur base
  emitIncInline rt base 1
  let lLoop ← freshLbl
  let lDone ← freshLbl
  let c1 ← cI64 1
  label lLoop
  brCmpImm .eq e 0 lDone
  let lEven ← freshLbl
  brTestImm e 1 true lEven
  let acc2 ← call rt.natMul #[acc, cur]
  callVoid rt.dec #[acc, c1]
  mov acc acc2
  label lEven
  let e2 ← ibinImm .ushr e 1
  mov e e2
  brCmpImm .eq e 0 lDone
  let cur2 ← call rt.natMul #[cur, cur]
  callVoid rt.dec #[cur, c1]
  mov cur cur2
  jmp lLoop
  label lDone
  callVoid rt.dec #[cur, c1]
  ret acc

def emitLog2U64 (v : VReg) : BldM VReg := do
  let r ← cI64 0
  let x ← allocI64
  mov x v
  let lTop ← freshLbl
  let lEnd ← freshLbl
  label lTop
  let x1 ← ibinImm .ushr x 1
  brCmpImm .eq x1 0 lEnd
  mov x x1
  let r1 ← ibinImm .add r 1
  mov r r1
  jmp lTop
  label lEnd
  pure r

def buildNatLog2 : IrFunc := buildFn 1 .i64 fun ps => do
  let a := pArg ps 0
  let off ← allocStack 8
  let sa ← stackAddr off
  let (ap, an) ← unpackNat a sa
  let lZero ← freshLbl
  brCmpImm .eq an 0 lZero
  let an1 ← ibinImm .sub an 1
  let top ← ldDigit ap an1
  let lg ← emitLog2U64 top
  let base ← ibinImm .shl an1 5
  let res ← ibin .add base lg
  let r ← boxRaw res
  ret r
  label lZero
  let one ← cI64 1
  ret one

def buildUintOfNat : IrFunc := buildFn 1 .i64 fun ps => do
  let x := pArg ps 0
  let lBig ← freshLbl
  brTestImm x 1 true lBig
  let v ← ibinImm .ushr x 1
  ret v
  label lBig
  let lo ← load .i64 x mpzLimbs
  let sz ← load .u32 x 12
  let lPos ← freshLbl
  brTestImm sz 0x80000000 true lPos
  let z ← cI64 0
  let ng ← ibin .sub z lo
  ret ng
  label lPos
  ret lo

def buildUint64ToNat (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let v := pArg ps 0
  let lBig ← freshLbl
  let top ← ibinImm .ushr v 63
  brCmpImm .ne top 0 lBig
  let r ← boxRaw v
  ret r
  label lBig
  let one ← cI64 1
  let obj ← call rt.mpzNew #[one]
  store .i64 obj mpzLimbs v
  storeImm .u32 obj 12 1
  ret obj

def buildIntFromI64 (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let v := pArg ps 0
  let lBig ← freshLbl
  let cmin ← cI64 (-0x80000000)
  let cmax ← cI64 0x7fffffff
  brCmp .lt v cmin lBig
  brCmp .gt v cmax lBig
  let r ← intBox v
  ret r
  label lBig
  let one ← cI64 1
  let obj ← call rt.mpzNew #[one]
  let lPos ← freshLbl
  brCmpImm .ge v 0 lPos
  let z ← cI64 0
  let m ← ibin .sub z v
  store .i64 obj mpzLimbs m
  storeImm .u32 obj 12 (-1)
  ret obj
  label lPos
  store .i64 obj mpzLimbs v
  storeImm .u32 obj 12 1
  ret obj

def emitIntIsNeg (x : VReg) : BldM VReg := do
  let out ← allocI64
  let lBig ← freshLbl
  let lDone ← freshLbl
  brTestImm x 1 true lBig
  let v ← intUnbox x
  let n ← icmpImm .lt v 0
  mov out n
  jmp lDone
  label lBig
  let sz ← load .u32 x 12
  let n2 ← ibinImm .ushr sz 31
  mov out n2
  label lDone
  pure out

def buildIntMag (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let x := pArg ps 0
  let lBig ← freshLbl
  brTestImm x 1 true lBig
  let v ← intUnbox x
  let lPos ← freshLbl
  brCmpImm .ge v 0 lPos
  let z ← cI64 0
  let m ← ibin .sub z v
  let r ← boxRaw m
  ret r
  label lPos
  let r2 ← boxRaw v
  ret r2
  label lBig
  let off ← allocStack 8
  let sa ← stackAddr off
  let (ap, an) ← unpackNat x sa
  let nl ← limbsFor an
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  let z2 ← cI64 0
  forUp z2 an fun i => do
    let d ← ldDigit ap i
    stDigit rp i d
  let res ← call rt.mpzNormNat #[obj]
  ret res

def buildIntFromSignNat (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let neg := pArg ps 0
  let n := pArg ps 1
  let off ← allocStack 8
  let sa ← stackAddr off
  let (ap, an) ← unpackNat n sa
  let nl ← limbsFor an
  let obj ← call rt.mpzNew #[nl]
  let rp ← ibinImm .add obj mpzLimbs
  let z ← cI64 0
  forUp z an fun i => do
    let d ← ldDigit ap i
    stDigit rp i d
  let res ← call rt.mpzNormInt #[obj, neg]
  ret res

def buildIntOfNat (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let n := pArg ps 0
  let lBig ← freshLbl
  brTestImm n 1 true lBig
  let v ← ibinImm .ushr n 1
  let cmax ← cI64 0x7fffffff
  let lWide ← freshLbl
  brCmp .ugt v cmax lWide
  ret n
  label lWide
  let one ← cI64 1
  let obj ← call rt.mpzNew #[one]
  store .i64 obj mpzLimbs v
  storeImm .u32 obj 12 1
  ret obj
  label lBig
  ret n

def emitIntSlowPrep (rt : RtIds) (a b : VReg) : BldM (VReg × VReg × VReg × VReg) := do
  let na ← emitIntIsNeg a
  let nb ← emitIntIsNeg b
  let ma ← call rt.intMag #[a]
  let mb ← call rt.intMag #[b]
  pure (na, nb, ma, mb)

def emitDec1 (rt : RtIds) (x : VReg) : BldM Unit := do
  let c1 ← cI64 1
  callVoid rt.dec #[x, c1]

def emitIntAddCore (rt : RtIds) (na nb ma mb : VReg) : BldM VReg := do
  let res ← allocI64
  let lDiff ← freshLbl
  let lDone ← freshLbl
  brCmp .ne na nb lDiff
  let s ← call rt.natAdd #[ma, mb]
  let r ← call rt.intFromSignNat #[na, s]
  emitDec1 rt s
  mov res r
  jmp lDone
  label lDiff
  let lt ← call rt.natLt #[ma, mb]
  let lBgt ← freshLbl
  brCmpImm .ne lt 0 lBgt
  let d ← call rt.natSub #[ma, mb]
  let r2 ← call rt.intFromSignNat #[na, d]
  emitDec1 rt d
  mov res r2
  jmp lDone
  label lBgt
  let d2 ← call rt.natSub #[mb, ma]
  let r3 ← call rt.intFromSignNat #[nb, d2]
  emitDec1 rt d2
  mov res r3
  label lDone
  pure res

def buildIntAddSub (rt : RtIds) (isSub : Bool) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let va ← intUnbox a
  let vb ← intUnbox b
  let s ← ibin (if isSub then .sub else .add) va vb
  let r ← call rt.intFromI64 #[s]
  ret r
  label lSlow
  let (na, nb0, ma, mb) ← emitIntSlowPrep rt a b
  let nb ← if isSub then ibinImm .xor nb0 1 else pure nb0
  let lNz ← freshLbl
  let nbf ← allocI64
  mov nbf nb
  brCmpImm .ne mb 1 lNz
  mov nbf na
  label lNz
  let r ← emitIntAddCore rt na nbf ma mb
  emitDec1 rt ma
  emitDec1 rt mb
  ret r

def buildIntMul (rt : RtIds) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let va ← intUnbox a
  let vb ← intUnbox b
  let p ← ibin .mul va vb
  let r ← call rt.intFromI64 #[p]
  ret r
  label lSlow
  let (na, nb, ma, mb) ← emitIntSlowPrep rt a b
  let m ← call rt.natMul #[ma, mb]
  let sg ← ibin .xor na nb
  let r ← call rt.intFromSignNat #[sg, m]
  emitDec1 rt m
  emitDec1 rt ma
  emitDec1 rt mb
  ret r

def buildIntEdivEmod (rt : RtIds) (isMod : Bool) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  let lZeroDiv ← freshLbl
  brTestImm both 1 true lSlow
  let va ← intUnbox a
  let vb ← intUnbox b
  brCmpImm .eq vb 0 lZeroDiv
  let q ← ibin .div va vb
  let qb ← ibin .mul q vb
  let rr ← ibin .sub va qb
  let lNonNeg ← freshLbl
  if isMod then
    let rv ← allocI64
    mov rv rr
    brCmpImm .ge rr 0 lNonNeg
    let lBneg ← freshLbl
    brCmpImm .lt vb 0 lBneg
    let r1 ← ibin .add rr vb
    mov rv r1
    jmp lNonNeg
    label lBneg
    let r2 ← ibin .sub rr vb
    mov rv r2
    label lNonNeg
    let res ← call rt.intFromI64 #[rv]
    ret res
  else
    let qv ← allocI64
    mov qv q
    brCmpImm .ge rr 0 lNonNeg
    let lBneg ← freshLbl
    brCmpImm .lt vb 0 lBneg
    let q1 ← ibinImm .sub q 1
    mov qv q1
    jmp lNonNeg
    label lBneg
    let q2 ← ibinImm .add q 1
    mov qv q2
    label lNonNeg
    let res ← call rt.intFromI64 #[qv]
    ret res
  label lZeroDiv
  if isMod then
    emitIncInline rt a 1
    ret a
  else
    let one ← cI64 1
    ret one
  label lSlow
  let (na, nb, ma, mb) ← emitIntSlowPrep rt a b
  let lMbNz ← freshLbl
  brCmpImm .ne mb 1 lMbNz
  emitDec1 rt ma
  emitDec1 rt mb
  jmp lZeroDiv
  label lMbNz
  let r0 ← call rt.natMod #[ma, mb]
  let res ← allocI64
  let lOut ← freshLbl
  if isMod then
    let lPlain ← freshLbl
    brCmpImm .eq na 0 lPlain
    brCmpImm .eq r0 1 lPlain
    let t ← call rt.natSub #[mb, r0]
    let z ← cI64 0
    let rv ← call rt.intFromSignNat #[z, t]
    emitDec1 rt t
    mov res rv
    jmp lOut
    label lPlain
    let z2 ← cI64 0
    let rv2 ← call rt.intFromSignNat #[z2, r0]
    mov res rv2
  else
    let q0 ← call rt.natDiv #[ma, mb]
    let lAneg ← freshLbl
    brCmpImm .ne na 0 lAneg
    let rv ← call rt.intFromSignNat #[nb, q0]
    mov res rv
    emitDec1 rt q0
    jmp lOut
    label lAneg
    let nnb ← ibinImm .xor nb 1
    let lExact ← freshLbl
    brCmpImm .eq r0 1 lExact
    let one ← cI64 3
    let q1 ← call rt.natAdd #[q0, one]
    let rv2 ← call rt.intFromSignNat #[nnb, q1]
    emitDec1 rt q1
    emitDec1 rt q0
    mov res rv2
    jmp lOut
    label lExact
    let rv3 ← call rt.intFromSignNat #[nnb, q0]
    emitDec1 rt q0
    mov res rv3
  label lOut
  emitDec1 rt r0
  emitDec1 rt ma
  emitDec1 rt mb
  ret res

def buildIntNeg (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let x := pArg ps 0
  let lBig ← freshLbl
  brTestImm x 1 true lBig
  let v ← intUnbox x
  let z ← cI64 0
  let n ← ibin .sub z v
  let r ← call rt.intFromI64 #[n]
  ret r
  label lBig
  let ng ← emitIntIsNeg x
  let m ← call rt.intMag #[x]
  let s ← ibinImm .xor ng 1
  let r2 ← call rt.intFromSignNat #[s, m]
  emitDec1 rt m
  ret r2

def buildIntNegSucc (rt : RtIds) : IrFunc := buildFn 1 .i64 fun ps => do
  let n := pArg ps 0
  let lSlow ← freshLbl
  brTestImm n 1 true lSlow
  let v ← ibinImm .ushr n 1
  let cmax ← cI64 0x7fffffff
  brCmp .ugt v cmax lSlow
  let z ← cI64 (-1)
  let r0 ← ibin .sub z v
  let r ← intBox r0
  ret r
  label lSlow
  let c3 ← cI64 3
  let t ← call rt.natAdd #[n, c3]
  let one ← cI64 1
  let r2 ← call rt.intFromSignNat #[one, t]
  emitDec1 rt t
  emitDec1 rt n
  ret r2

def buildIntCmp (rt : RtIds) (op : CmpOp) : IrFunc := buildFn 2 .i64 fun ps => do
  let a := pArg ps 0
  let b := pArg ps 1
  let both ← ibin .and a b
  let lSlow ← freshLbl
  brTestImm both 1 true lSlow
  let va ← intUnbox a
  let vb ← intUnbox b
  let r ← icmp op va vb
  ret r
  label lSlow
  let (na, nb, ma, mb) ← emitIntSlowPrep rt a b
  let res ← allocI64
  let lSame ← freshLbl
  let lOut ← freshLbl
  brCmp .eq na nb lSame
  match op with
  | .eq =>
    let z ← cI64 0
    mov res z
  | _ => mov res na
  jmp lOut
  label lSame
  match op with
  | .eq =>
    let r1 ← call rt.natEq #[ma, mb]
    mov res r1
  | _ =>
    let target := if op == .lt then rt.natLt else rt.natLe
    let lNeg ← freshLbl
    brCmpImm .ne na 0 lNeg
    let r2 ← call target #[ma, mb]
    mov res r2
    jmp lOut
    label lNeg
    let r3 ← call target #[mb, ma]
    mov res r3
  label lOut
  emitDec1 rt ma
  emitDec1 rt mb
  ret res

end Martel.LeanIr
