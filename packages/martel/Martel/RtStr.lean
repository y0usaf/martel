import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def emitCountUtf8Chars (ptr : VReg) (len : VReg) : BldM VReg := do
  let i ← cI64 0
  let cnt ← cI64 0
  let hi ← cU64 0x8080808080808080
  let lbl_word ← freshLbl
  let lbl_loop ← freshLbl
  let lbl_done ← freshLbl
  label lbl_word
  let iw ← ibinImm .add i 8
  brCmp .ugt iw len lbl_loop
  let w ← loadIdx .i64 ptr i 1 0
  let w1 ← ibinImm .shl w 1
  let nw1 ← ibinImm .xor w1 (-1)
  let c0 ← ibin .and w nw1
  let cont ← ibin .and c0 hi
  let nc ← un .popcnt64 cont
  let add ← ibinImm .add cnt 8
  let cnt_w ← ibin .sub add nc
  mov cnt cnt_w
  mov i iw
  jmp lbl_word
  label lbl_loop
  brCmp .uge i len lbl_done
  let by_ ← loadIdx .u8 ptr i 1 0
  let masked ← ibinImm .and by_ 0xc0
  let lbl_cont ← freshLbl
  brCmpImm .eq masked 0x80 lbl_cont
  let cnt2 ← ibinImm .add cnt 1
  mov cnt cnt2
  label lbl_cont
  let i2 ← ibinImm .add i 1
  mov i i2
  jmp lbl_loop
  label lbl_done
  pure cnt

def emitMemcpy (dst : VReg) (src : VReg) (len : VReg) : BldM Unit := do
  let i ← cI64 0
  let lbl_q ← freshLbl
  let lbl_b ← freshLbl
  let lbl_done ← freshLbl
  label lbl_q
  let i8 ← ibinImm .add i 8
  brCmp .ugt i8 len lbl_b
  let w ← loadIdx .i64 src i 1 0
  storeIdx .i64 dst i 1 0 w
  mov i i8
  jmp lbl_q
  label lbl_b
  brCmp .uge i len lbl_done
  let by_ ← loadIdx .u8 src i 1 0
  storeIdx .u8 dst i 1 0 by_
  let inxt ← ibinImm .add i 1
  mov i inxt
  jmp lbl_b
  label lbl_done

def buildStrFromBuf (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let src ← allocI64
    let len ← allocI64
    let m_size ← ibinImm .add len 1
    let cap ← allocI64
    mov cap m_size
    let lbl_cap_ok ← freshLbl
    brCmpImm .uge cap 16 lbl_cap_ok
    let c16 ← cI64 16
    mov cap c16
    label lbl_cap_ok
    let total ← ibinImm .add cap 32
    let s ← call rt.alloc #[total]
    storeImm .u32 s 0 1
    storeImm .u16 s 4 0
    storeImm .u8 s 6 0
    storeImm .u8 s 7 tagString.toNat
    store .i64 s 8 m_size
    store .i64 s 16 cap
    let nchars ← emitCountUtf8Chars src len
    store .i64 s 24 nchars
    let dst ← ibinImm .add s 32
    emitMemcpy dst src len
    let z ← cI64 0
    storeIdx .u8 dst len 1 0 z
    ret s
    pure (#[(src, .i64), (len, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrAppend (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let a ← allocI64
    let bv ← allocI64
    let sa ← load .i64 a 8
    let sb ← load .i64 bv 8
    let la ← ibinImm .sub sa 1
    let lb ← ibinImm .sub sb 1
    let lbl_b_nz ← freshLbl
    brCmpImm .ne lb 0 lbl_b_nz
    ret a
    label lbl_b_nz
    let new_len ← ibin .add la lb
    let new_msz ← ibinImm .add new_len 1
    let ca ← load .i64 a 24
    let cb ← load .i64 bv 24
    let new_ch ← ibin .add ca cb
    let shared ← call rt.isShared #[a]
    let cap_a ← load .i64 a 16
    let lbl_alloc ← freshLbl
    brCmpImm .ne shared 0 lbl_alloc
    brCmp .ugt new_msz cap_a lbl_alloc
    let dst_in ← lea a la 1 32
    let src_b ← ibinImm .add bv 32
    emitMemcpy dst_in src_b sb
    store .i64 a 8 new_msz
    store .i64 a 24 new_ch
    ret a
    label lbl_alloc
    let cap2 ← ibinImm .shl new_msz 1
    let cap ← allocI64
    mov cap new_msz
    let lbl_cap_big ← freshLbl
    brCmp .uge cap cap2 lbl_cap_big
    mov cap cap2
    label lbl_cap_big
    let lbl_cap_min ← freshLbl
    brCmpImm .uge cap 32 lbl_cap_min
    let c32 ← cI64 32
    mov cap c32
    label lbl_cap_min
    let total ← ibinImm .add cap 32
    let ns ← call rt.alloc #[total]
    storeImm .u32 ns 0 1
    storeImm .u16 ns 4 0
    storeImm .u8 ns 6 0
    storeImm .u8 ns 7 tagString.toNat
    store .i64 ns 8 new_msz
    store .i64 ns 16 cap
    store .i64 ns 24 new_ch
    let d0 ← ibinImm .add ns 32
    let s0 ← ibinImm .add a 32
    emitMemcpy d0 s0 la
    let d1 ← ibin .add d0 la
    let s1 ← ibinImm .add bv 32
    emitMemcpy d1 s1 sb
    let c1 ← cI64 1
    callVoid rt.dec #[a, c1]
    ret ns
    pure (#[(a, .i64), (bv, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def emitEncodeUtf8 (ch : VReg) (dst : VReg) : BldM VReg := do
  let nbytes ← allocI64
  let lbl_2 ← freshLbl
  let lbl_3 ← freshLbl
  let lbl_4 ← freshLbl
  let lbl_done ← freshLbl
  brCmpImm .ugt ch 0x7f lbl_2
  store .u8 dst 0 ch
  let c1 ← cI64 1
  mov nbytes c1
  jmp lbl_done
  label lbl_2
  brCmpImm .ugt ch 0x7ff lbl_3
  let b0a ← ibinImm .ushr ch 6
  let b0 ← ibinImm .or b0a 0xc0
  let b1a ← ibinImm .and ch 0x3f
  let b1 ← ibinImm .or b1a 0x80
  store .u8 dst 0 b0
  store .u8 dst 1 b1
  let c2 ← cI64 2
  mov nbytes c2
  jmp lbl_done
  label lbl_3
  brCmpImm .ugt ch 0xffff lbl_4
  let b0a ← ibinImm .ushr ch 12
  let b0 ← ibinImm .or b0a 0xe0
  let b1a ← ibinImm .ushr ch 6
  let b1b ← ibinImm .and b1a 0x3f
  let b1 ← ibinImm .or b1b 0x80
  let b2a ← ibinImm .and ch 0x3f
  let b2 ← ibinImm .or b2a 0x80
  store .u8 dst 0 b0
  store .u8 dst 1 b1
  store .u8 dst 2 b2
  let c3 ← cI64 3
  mov nbytes c3
  jmp lbl_done
  label lbl_4
  let b0a ← ibinImm .ushr ch 18
  let b0 ← ibinImm .or b0a 0xf0
  let b1a ← ibinImm .ushr ch 12
  let b1b ← ibinImm .and b1a 0x3f
  let b1 ← ibinImm .or b1b 0x80
  let b2a ← ibinImm .ushr ch 6
  let b2b ← ibinImm .and b2a 0x3f
  let b2 ← ibinImm .or b2b 0x80
  let b3a ← ibinImm .and ch 0x3f
  let b3 ← ibinImm .or b3a 0x80
  store .u8 dst 0 b0
  store .u8 dst 1 b1
  store .u8 dst 2 b2
  store .u8 dst 3 b3
  let c4 ← cI64 4
  mov nbytes c4
  label lbl_done
  pure nbytes

def buildStrPush (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let s ← allocI64
    let ch ← allocI64
    let tmp_off ← allocStack 8
    let tmp ← stackAddr tmp_off
    let nb ← emitEncodeUtf8 ch tmp
    let msz ← load .i64 s 8
    let len ← ibinImm .sub msz 1
    let nlen ← ibin .add len nb
    let nmsz ← ibinImm .add nlen 1
    let nch ← load .i64 s 24
    let nch1 ← ibinImm .add nch 1
    let shared ← call rt.isShared #[s]
    let cap ← load .i64 s 16
    let lbl_grow ← freshLbl
    brCmpImm .ne shared 0 lbl_grow
    brCmp .ugt nmsz cap lbl_grow
    let dst ← lea s len 1 32
    emitMemcpy dst tmp nb
    let z ← cI64 0
    storeIdx .u8 dst nb 1 0 z
    store .i64 s 8 nmsz
    store .i64 s 24 nch1
    ret s
    label lbl_grow
    let cap2 ← ibinImm .shl nmsz 1
    let ncap ← allocI64
    mov ncap nmsz
    let lbl_ok1 ← freshLbl
    brCmp .uge ncap cap2 lbl_ok1
    mov ncap cap2
    label lbl_ok1
    let lbl_ok2 ← freshLbl
    brCmpImm .uge ncap 32 lbl_ok2
    let c32 ← cI64 32
    mov ncap c32
    label lbl_ok2
    let total ← ibinImm .add ncap 32
    let ns ← call rt.alloc #[total]
    storeImm .u32 ns 0 1
    storeImm .u16 ns 4 0
    storeImm .u8 ns 6 0
    storeImm .u8 ns 7 tagString.toNat
    store .i64 ns 8 nmsz
    store .i64 ns 16 ncap
    store .i64 ns 24 nch1
    let d0 ← ibinImm .add ns 32
    let s0 ← ibinImm .add s 32
    emitMemcpy d0 s0 len
    let d1 ← ibin .add d0 len
    emitMemcpy d1 tmp nb
    let z2 ← cI64 0
    storeIdx .u8 d1 nb 1 0 z2
    let c1 ← cI64 1
    callVoid rt.dec #[s, c1]
    ret ns
    pure (#[(s, .i64), (ch, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrEq : IrFunc :=
  let (ps, b) := (do
    let a ← allocI64
    let bv ← allocI64
    let lbl_true ← freshLbl
    let lbl_false ← freshLbl
    brCmp .eq a bv lbl_true
    let sa ← load .i64 a 8
    let sb ← load .i64 bv 8
    brCmp .ne sa sb lbl_false
    let len ← ibinImm .sub sa 1
    let i ← cI64 0
    let lbl_q ← freshLbl
    let lbl_b ← freshLbl
    label lbl_q
    let i8 ← ibinImm .add i 8
    brCmp .ugt i8 len lbl_b
    let wa ← loadIdx .i64 a i 1 32
    let wb ← loadIdx .i64 bv i 1 32
    brCmp .ne wa wb lbl_false
    mov i i8
    jmp lbl_q
    label lbl_b
    brCmp .uge i len lbl_true
    let ba ← loadIdx .u8 a i 1 32
    let bb ← loadIdx .u8 bv i 1 32
    brCmp .ne ba bb lbl_false
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_b
    label lbl_true
    let c1 ← cI64 1
    ret c1
    label lbl_false
    let c0 ← cI64 0
    ret c0
    pure (#[(a, .i64), (bv, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrLt : IrFunc :=
  let (ps, b) := (do
    let a ← allocI64
    let bv ← allocI64
    let sa ← load .i64 a 8
    let sb ← load .i64 bv 8
    let la ← ibinImm .sub sa 1
    let lb ← ibinImm .sub sb 1
    let mlen ← allocI64
    mov mlen la
    let lbl_m ← freshLbl
    brCmp .ule la lb lbl_m
    mov mlen lb
    label lbl_m
    let i ← cI64 0
    let lbl_loop ← freshLbl
    let lbl_end ← freshLbl
    let lbl_true ← freshLbl
    let lbl_false ← freshLbl
    label lbl_loop
    brCmp .uge i mlen lbl_end
    let ba ← loadIdx .u8 a i 1 32
    let bb ← loadIdx .u8 bv i 1 32
    brCmp .ult ba bb lbl_true
    brCmp .ugt ba bb lbl_false
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_loop
    label lbl_end
    let res ← icmp .ult la lb
    ret res
    label lbl_true
    let c1 ← cI64 1
    ret c1
    label lbl_false
    let c0 ← cI64 0
    ret c0
    pure (#[(a, .i64), (bv, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrOfList (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let lst ← allocI64
    let cur ← allocI64
    mov cur lst
    let nbytes ← cI64 0
    let nchars ← cI64 0
    let lbl_cnt ← freshLbl
    let lbl_alloc ← freshLbl
    label lbl_cnt
    brTestImm cur 1 false lbl_alloc
    let hd ← load .i64 cur 8
    let ch ← ibinImm .ushr hd 1
    let add ← cI64 1
    let lbl_c2 ← freshLbl
    let lbl_c3 ← freshLbl
    let lbl_c4 ← freshLbl
    let lbl_cd ← freshLbl
    brCmpImm .ule ch 0x7f lbl_cd
    label lbl_c2
    brCmpImm .ugt ch 0x7ff lbl_c3
    let c2 ← cI64 2
    mov add c2
    jmp lbl_cd
    label lbl_c3
    brCmpImm .ugt ch 0xffff lbl_c4
    let c3 ← cI64 3
    mov add c3
    jmp lbl_cd
    label lbl_c4
    let c4 ← cI64 4
    mov add c4
    label lbl_cd
    let nb2 ← ibin .add nbytes add
    mov nbytes nb2
    let nc2 ← ibinImm .add nchars 1
    mov nchars nc2
    let tl ← load .i64 cur 16
    mov cur tl
    jmp lbl_cnt
    label lbl_alloc
    let msz ← ibinImm .add nbytes 1
    let cap ← allocI64
    mov cap msz
    let lbl_cap ← freshLbl
    brCmpImm .uge cap 16 lbl_cap
    let c16 ← cI64 16
    mov cap c16
    label lbl_cap
    let total ← ibinImm .add cap 32
    let s ← call rt.alloc #[total]
    storeImm .u32 s 0 1
    storeImm .u16 s 4 0
    storeImm .u8 s 6 0
    storeImm .u8 s 7 tagString.toNat
    store .i64 s 8 msz
    store .i64 s 16 cap
    store .i64 s 24 nchars
    let dst ← ibinImm .add s 32
    mov cur lst
    let lbl_w ← freshLbl
    let lbl_wd ← freshLbl
    label lbl_w
    brTestImm cur 1 false lbl_wd
    let hd ← load .i64 cur 8
    let ch ← ibinImm .ushr hd 1
    let step ← emitEncodeUtf8 ch dst
    let dst2 ← ibin .add dst step
    mov dst dst2
    let tl ← load .i64 cur 16
    mov cur tl
    jmp lbl_w
    label lbl_wd
    let z ← cI64 0
    store .u8 dst 0 z
    let c1 ← cI64 1
    callVoid rt.dec #[lst, c1]
    ret s
    pure (#[(lst, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def emitDecodeUtf8At (ptr : VReg) : BldM (VReg × VReg) := do
  let b0 ← load .u8 ptr 0
  let cp ← allocI64
  let step ← allocI64
  let lbl_2 ← freshLbl
  let lbl_3 ← freshLbl
  let lbl_4 ← freshLbl
  let lbl_done ← freshLbl
  brCmpImm .uge b0 0x80 lbl_2
  mov cp b0
  let c1 ← cI64 1
  mov step c1
  jmp lbl_done
  label lbl_2
  let m2 ← ibinImm .and b0 0xe0
  brCmpImm .ne m2 0xc0 lbl_3
  let b1 ← load .u8 ptr 1
  let p0 ← ibinImm .and b0 0x1f
  let p0s ← ibinImm .shl p0 6
  let p1 ← ibinImm .and b1 0x3f
  let r2 ← ibin .or p0s p1
  mov cp r2
  let c2 ← cI64 2
  mov step c2
  jmp lbl_done
  label lbl_3
  let m3 ← ibinImm .and b0 0xf0
  brCmpImm .ne m3 0xe0 lbl_4
  let b1 ← load .u8 ptr 1
  let b2 ← load .u8 ptr 2
  let p0 ← ibinImm .and b0 0x0f
  let p0s ← ibinImm .shl p0 12
  let p1 ← ibinImm .and b1 0x3f
  let p1s ← ibinImm .shl p1 6
  let p2 ← ibinImm .and b2 0x3f
  let t0 ← ibin .or p0s p1s
  let r3 ← ibin .or t0 p2
  mov cp r3
  let c3 ← cI64 3
  mov step c3
  jmp lbl_done
  label lbl_4
  let m4 ← ibinImm .and b0 0xf8
  let lbl_bad ← freshLbl
  brCmpImm .ne m4 0xf0 lbl_bad
  let b1 ← load .u8 ptr 1
  let b2 ← load .u8 ptr 2
  let b3 ← load .u8 ptr 3
  let p0 ← ibinImm .and b0 0x07
  let p0s ← ibinImm .shl p0 18
  let p1 ← ibinImm .and b1 0x3f
  let p1s ← ibinImm .shl p1 12
  let p2 ← ibinImm .and b2 0x3f
  let p2s ← ibinImm .shl p2 6
  let p3 ← ibinImm .and b3 0x3f
  let t0 ← ibin .or p0s p1s
  let t1 ← ibin .or t0 p2s
  let r4 ← ibin .or t1 p3
  mov cp r4
  let c4 ← cI64 4
  mov step c4
  jmp lbl_done
  label lbl_bad
  let rep ← cI64 0xfffd
  mov cp rep
  let c1b ← cI64 1
  mov step c1b
  label lbl_done
  pure (cp, step)

def buildStrToList (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let s ← allocI64
    let msz ← load .i64 s 8
    let len ← ibinImm .sub msz 1
    let head ← cI64 1
    let tail_cell ← cI64 0
    let i ← cI64 0
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    brCmp .uge i len lbl_done
    let p ← lea s i 1 32
    let (cp, step) ← emitDecodeUtf8At p
    let sh ← ibinImm .shl cp 1
    let boxed ← ibinImm .or sh 1
    let c1 ← cI64 1
    let c2 ← cI64 2
    let c24 ← cI64 24
    let node ← call rt.allocCtor #[c1, c2, c24]
    store .i64 node 8 boxed
    store .i64 node 16 c1
    let lbl_has_tail ← freshLbl
    let lbl_after_link ← freshLbl
    brCmpImm .ne tail_cell 0 lbl_has_tail
    mov head node
    jmp lbl_after_link
    label lbl_has_tail
    store .i64 tail_cell 16 node
    label lbl_after_link
    mov tail_cell node
    let inxt ← ibin .add i step
    mov i inxt
    jmp lbl_loop
    label lbl_done
    let c1d ← cI64 1
    callVoid rt.dec #[s, c1d]
    ret head
    pure (#[(s, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrOfByteArray (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let ba ← allocI64
    let sz ← load .i64 ba 8
    let src ← ibinImm .add ba 24
    let s ← call rt.strFromBuf #[src, sz]
    let c1 ← cI64 1
    callVoid rt.dec #[ba, c1]
    ret s
    pure (#[(ba, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrExtract (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (empty_off, ro') := ro.internLeanString ""
  ro := ro'
  let (ps, b) := (do
      let s ← allocI64
      let bn ← allocI64
      let en ← allocI64
      let msz ← load .i64 s 8
      let blen ← ibinImm .sub msz 1
      let bv ← call rt.uintOfNat #[bn]
      let ev ← call rt.uintOfNat #[en]
      let lbl_empty ← freshLbl
      brCmp .uge bv ev lbl_empty
      brCmp .uge bv blen lbl_empty
      let lbl_ec ← freshLbl
      brCmp .ule ev blen lbl_ec
      mov ev blen
      label lbl_ec
      let len ← ibin .sub ev bv
      let src ← lea s bv 1 32
      let res ← call rt.strFromBuf #[src, len]
      ret res
      label lbl_empty
      let es ← leaRodata empty_off
      ret es
      pure (#[(s, .i64), (bn, .i64), (en, .i64)] : Array (VReg × Ty))).run {}
  let f : IrFunc := { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }
  return (f, ro)

def buildStrDecodeChar : IrFunc :=
  let (ps, b) := (do
    let s ← allocI64
    let pn ← allocI64
    let pos ← ibinImm .ushr pn 1
    let msz ← load .i64 s 8
    let blen ← ibinImm .sub msz 1
    let lbl_oob ← freshLbl
    brCmp .uge pos blen lbl_oob
    let p ← lea s pos 1 32
    let (cp, _) ← emitDecodeUtf8At p
    ret cp
    label lbl_oob
    let z ← cI64 0
    ret z
    pure (#[(s, .i64), (pn, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrNext : IrFunc :=
  let (ps, b) := (do
    let s ← allocI64
    let pn ← allocI64
    let pos ← ibinImm .ushr pn 1
    let msz ← load .i64 s 8
    let blen ← ibinImm .sub msz 1
    let lbl_oob ← freshLbl
    brCmp .uge pos blen lbl_oob
    let b0 ← loadIdx .u8 s pos 1 32
    let step ← cI64 1
    let lbl_done ← freshLbl
    brCmpImm .ult b0 0x80 lbl_done
    let m2 ← ibinImm .and b0 0xe0
    let lbl_n2 ← freshLbl
    brCmpImm .ne m2 0xc0 lbl_n2
    let c2 ← cI64 2
    mov step c2
    jmp lbl_done
    label lbl_n2
    let m3 ← ibinImm .and b0 0xf0
    let lbl_n3 ← freshLbl
    brCmpImm .ne m3 0xe0 lbl_n3
    let c3 ← cI64 3
    mov step c3
    jmp lbl_done
    label lbl_n3
    let m4 ← ibinImm .and b0 0xf8
    brCmpImm .ne m4 0xf0 lbl_done
    let c4 ← cI64 4
    mov step c4
    label lbl_done
    let nxt ← ibin .add pos step
    let sh ← ibinImm .shl nxt 1
    let res ← ibinImm .or sh 1
    ret res
    label lbl_oob
    let nxt2 ← ibinImm .add pos 1
    let sh2 ← ibinImm .shl nxt2 1
    let res2 ← ibinImm .or sh2 1
    ret res2
    pure (#[(s, .i64), (pn, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrSet (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let s ← allocI64
    let pn ← allocI64
    let ch ← allocI64
    let pos ← call rt.uintOfNat #[pn]
    let msz ← load .i64 s 8
    let blen ← ibinImm .sub msz 1
    let lbl_oob ← freshLbl
    brCmp .uge pos blen lbl_oob
    let p_cur ← lea s pos 1 32
    let (_, old_w) ← emitDecodeUtf8At p_cur
    let tmp_off ← allocStack 8
    let tmp ← stackAddr tmp_off
    let new_w ← emitEncodeUtf8 ch tmp
    let tail_start ← ibin .add pos old_w
    let tail_len ← ibin .sub blen tail_start
    let nlen0 ← ibin .add pos new_w
    let nlen ← ibin .add nlen0 tail_len
    let nmsz ← ibinImm .add nlen 1
    let total ← ibinImm .add nmsz 32
    let ns ← call rt.alloc #[total]
    storeImm .u32 ns 0 1
    storeImm .u16 ns 4 0
    storeImm .u8 ns 6 0
    storeImm .u8 ns 7 tagString.toNat
    store .i64 ns 8 nmsz
    store .i64 ns 16 nmsz
    let old_ch ← load .i64 s 24
    store .i64 ns 24 old_ch
    let d0 ← ibinImm .add ns 32
    let s0 ← ibinImm .add s 32
    emitMemcpy d0 s0 pos
    let d1 ← ibin .add d0 pos
    emitMemcpy d1 tmp new_w
    let d2 ← ibin .add d1 new_w
    let s2 ← ibin .add s0 tail_start
    emitMemcpy d2 s2 tail_len
    let z ← cI64 0
    storeIdx .u8 d2 tail_len 1 0 z
    let c1 ← cI64 1
    callVoid rt.dec #[s, c1]
    ret ns
    label lbl_oob
    ret s
    pure (#[(s, .i64), (pn, .i64), (ch, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStrMemcmp : IrFunc :=
  let (ps, b) := (do
    let lhs ← allocI64
    let rhs ← allocI64
    let ls_n ← allocI64
    let rs_n ← allocI64
    let len_n ← allocI64
    let ls ← ibinImm .ushr ls_n 1
    let rs ← ibinImm .ushr rs_n 1
    let len ← ibinImm .ushr len_n 1
    let lp ← lea lhs ls 1 32
    let rp ← lea rhs rs 1 32
    let i ← cI64 0
    let lbl_loop ← freshLbl
    let lbl_true ← freshLbl
    let lbl_false ← freshLbl
    label lbl_loop
    brCmp .uge i len lbl_true
    let ba ← loadIdx .u8 lp i 1 0
    let bb ← loadIdx .u8 rp i 1 0
    brCmp .ne ba bb lbl_false
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_loop
    label lbl_true
    let c1 ← cI64 1
    ret c1
    label lbl_false
    let c0 ← cI64 0
    ret c0
    pure (#[(lhs, .i64), (rhs, .i64), (ls_n, .i64), (rs_n, .i64), (len_n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildBaEmpty (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let cap_n ← allocI64
    let cap ← call rt.uintOfNat #[cap_n]
    let total ← ibinImm .add cap 24
    let ba ← call rt.alloc #[total]
    storeImm .u32 ba 0 1
    storeImm .u16 ba 4 1
    storeImm .u8 ba 6 0
    storeImm .u8 ba 7 tagSArray.toNat
    let z ← cI64 0
    store .i64 ba 8 z
    store .i64 ba 16 cap
    ret ba
    pure (#[(cap_n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildBaMk (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let arr ← allocI64
    let sz ← load .i64 arr 8
    let total ← ibinImm .add sz 24
    let ba ← call rt.alloc #[total]
    storeImm .u32 ba 0 1
    storeImm .u16 ba 4 1
    storeImm .u8 ba 6 0
    storeImm .u8 ba 7 tagSArray.toNat
    store .i64 ba 8 sz
    store .i64 ba 16 sz
    let i ← cI64 0
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    brCmp .uge i sz lbl_done
    let elem ← loadIdx .i64 arr i 8 24
    let byte ← ibinImm .ushr elem 1
    storeIdx .u8 ba i 1 24 byte
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_loop
    label lbl_done
    let c1 ← cI64 1
    callVoid rt.dec #[arr, c1]
    ret ba
    pure (#[(arr, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildBaCopySlice (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let src ← allocI64
    let soff_n ← allocI64
    let dest ← allocI64
    let doff_n ← allocI64
    let len_n ← allocI64
    let exact ← allocI64
    let soff ← call rt.uintOfNat #[soff_n]
    let doff ← call rt.uintOfNat #[doff_n]
    let len ← call rt.uintOfNat #[len_n]
    let ssz ← load .i64 src 8
    let lbl_ret_dest ← freshLbl
    brCmp .uge soff ssz lbl_ret_dest
    let avail ← ibin .sub ssz soff
    let lbl_len_ok ← freshLbl
    brCmp .ule len avail lbl_len_ok
    mov len avail
    label lbl_len_ok
    brCmpImm .eq len 0 lbl_ret_dest
    let dsz ← load .i64 dest 8
    let dcap ← load .i64 dest 16
    let lbl_doff_ok ← freshLbl
    brCmp .ule doff dsz lbl_doff_ok
    mov doff dsz
    label lbl_doff_ok
    let req ← ibin .add doff len
    let new_sz ← allocI64
    mov new_sz dsz
    let lbl_nsz ← freshLbl
    brCmp .uge new_sz req lbl_nsz
    mov new_sz req
    label lbl_nsz
    let shared ← call rt.isShared #[dest]
    let lbl_realloc ← freshLbl
    brCmpImm .ne shared 0 lbl_realloc
    brCmp .ugt new_sz dcap lbl_realloc
    let dp ← lea dest doff 1 24
    let sp ← lea src soff 1 24
    emitMemcpy dp sp len
    store .i64 dest 8 new_sz
    ret dest
    label lbl_realloc
    let ncap ← allocI64
    mov ncap new_sz
    let lbl_ex ← freshLbl
    brCmpImm .ne exact 0 lbl_ex
    let dbl ← ibinImm .shl dcap 1
    brCmp .uge ncap dbl lbl_ex
    mov ncap dbl
    label lbl_ex
    let total ← ibinImm .add ncap 24
    let nba ← call rt.alloc #[total]
    storeImm .u32 nba 0 1
    storeImm .u16 nba 4 1
    storeImm .u8 nba 6 0
    storeImm .u8 nba 7 tagSArray.toNat
    store .i64 nba 8 new_sz
    store .i64 nba 16 ncap
    let nd ← ibinImm .add nba 24
    let od ← ibinImm .add dest 24
    emitMemcpy nd od dsz
    let nd2 ← ibin .add nd doff
    let sp2 ← lea src soff 1 24
    emitMemcpy nd2 sp2 len
    let c1 ← cI64 1
    callVoid rt.dec #[dest, c1]
    ret nba
    label lbl_ret_dest
    ret dest
    pure (#[(src, .i64), (soff_n, .i64), (dest, .i64), (doff_n, .i64), (len_n, .i64), (exact, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildBaValidateUtf8 : IrFunc :=
  let (ps, b) := (do
    let ba ← allocI64
    let sz ← load .i64 ba 8
    let i ← cI64 0
    let hi ← cU64 0x8080808080808080
    let lbl_loop ← freshLbl
    let lbl_byte ← freshLbl
    let lbl_ok ← freshLbl
    let lbl_bad ← freshLbl
    label lbl_loop
    let iw ← ibinImm .add i 8
    brCmp .ugt iw sz lbl_byte
    let w ← loadIdx .i64 ba i 1 24
    let wh ← ibin .and w hi
    brCmpImm .ne wh 0 lbl_byte
    mov i iw
    jmp lbl_loop
    label lbl_byte
    brCmp .uge i sz lbl_ok
    let b0 ← loadIdx .u8 ba i 1 24
    let lbl_multi ← freshLbl
    brCmpImm .uge b0 0x80 lbl_multi
    let i1 ← ibinImm .add i 1
    mov i i1
    jmp lbl_loop
    label lbl_multi
    let lbl_3 ← freshLbl
    brCmpImm .ult b0 0xc2 lbl_bad
    brCmpImm .uge b0 0xe0 lbl_3
    let i2 ← ibinImm .add i 2
    brCmp .ugt i2 sz lbl_bad
    let b1 ← loadIdx .u8 ba i 1 25
    let m1 ← ibinImm .and b1 0xc0
    brCmpImm .ne m1 0x80 lbl_bad
    mov i i2
    jmp lbl_loop
    label lbl_3
    let lbl_4 ← freshLbl
    brCmpImm .uge b0 0xf0 lbl_4
    let i3 ← ibinImm .add i 3
    brCmp .ugt i3 sz lbl_bad
    let b1 ← loadIdx .u8 ba i 1 25
    let b2 ← loadIdx .u8 ba i 1 26
    let m1 ← ibinImm .and b1 0xc0
    let m2 ← ibinImm .and b2 0xc0
    brCmpImm .ne m1 0x80 lbl_bad
    brCmpImm .ne m2 0x80 lbl_bad
    let lbl_n_e0 ← freshLbl
    brCmpImm .ne b0 0xe0 lbl_n_e0
    brCmpImm .ult b1 0xa0 lbl_bad
    label lbl_n_e0
    let lbl_n_ed ← freshLbl
    brCmpImm .ne b0 0xed lbl_n_ed
    brCmpImm .uge b1 0xa0 lbl_bad
    label lbl_n_ed
    mov i i3
    jmp lbl_loop
    label lbl_4
    brCmpImm .ugt b0 0xf4 lbl_bad
    let i4 ← ibinImm .add i 4
    brCmp .ugt i4 sz lbl_bad
    let b1 ← loadIdx .u8 ba i 1 25
    let b2 ← loadIdx .u8 ba i 1 26
    let b3 ← loadIdx .u8 ba i 1 27
    let m1 ← ibinImm .and b1 0xc0
    let m2 ← ibinImm .and b2 0xc0
    let m3 ← ibinImm .and b3 0xc0
    brCmpImm .ne m1 0x80 lbl_bad
    brCmpImm .ne m2 0x80 lbl_bad
    brCmpImm .ne m3 0x80 lbl_bad
    let lbl_n_f0 ← freshLbl
    brCmpImm .ne b0 0xf0 lbl_n_f0
    brCmpImm .ult b1 0x90 lbl_bad
    label lbl_n_f0
    let lbl_n_f4 ← freshLbl
    brCmpImm .ne b0 0xf4 lbl_n_f4
    brCmpImm .uge b1 0x90 lbl_bad
    label lbl_n_f4
    mov i i4
    jmp lbl_loop
    label lbl_ok
    let c1 ← cI64 1
    ret c1
    label lbl_bad
    let c0 ← cI64 0
    ret c0
    pure (#[(ba, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrEmpty (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let cap_n ← allocI64
    let cap ← call rt.uintOfNat #[cap_n]
    let b24 ← cI64 24
    let bytes ← lea b24 cap 8 0
    let arr ← call rt.alloc #[bytes]
    storeImm .u32 arr 0 1
    storeImm .u16 arr 4 0
    storeImm .u8 arr 6 0
    storeImm .u8 arr 7 tagArray.toNat
    let z ← cI64 0
    store .i64 arr 8 z
    store .i64 arr 16 cap
    ret arr
    pure (#[(cap_n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrMk (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let lst ← allocI64
    let cur ← allocI64
    mov cur lst
    let n ← cI64 0
    let lbl_c ← freshLbl
    let lbl_a ← freshLbl
    label lbl_c
    brTestImm cur 1 false lbl_a
    let n1 ← ibinImm .add n 1
    mov n n1
    let tl ← load .i64 cur 16
    mov cur tl
    jmp lbl_c
    label lbl_a
    let b24 ← cI64 24
    let bytes ← lea b24 n 8 0
    let arr ← call rt.alloc #[bytes]
    storeImm .u32 arr 0 1
    storeImm .u16 arr 4 0
    storeImm .u8 arr 6 0
    storeImm .u8 arr 7 tagArray.toNat
    store .i64 arr 8 n
    store .i64 arr 16 n
    mov cur lst
    let i ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_done ← freshLbl
    label lbl_cp
    brTestImm cur 1 false lbl_done
    let hd ← load .i64 cur 8
    emitIncInline rt hd 1
    storeIdx .i64 arr i 8 24 hd
    let i1 ← ibinImm .add i 1
    mov i i1
    let tl ← load .i64 cur 16
    mov cur tl
    jmp lbl_cp
    label lbl_done
    let c1 ← cI64 1
    callVoid rt.dec #[lst, c1]
    ret arr
    pure (#[(lst, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrToList (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let arr ← allocI64
    let sz ← load .i64 arr 8
    let res ← cI64 1
    let i ← allocI64
    mov i sz
    let c1 ← cI64 1
    let c2 ← cI64 2
    let c24 ← cI64 24
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    brCmpImm .eq i 0 lbl_done
    let im1 ← ibinImm .sub i 1
    mov i im1
    let elem ← loadIdx .i64 arr i 8 24
    emitIncInline rt elem 1
    let node ← call rt.allocCtor #[c1, c2, c24]
    store .i64 node 8 elem
    store .i64 node 16 res
    mov res node
    jmp lbl_loop
    label lbl_done
    callVoid rt.dec #[arr, c1]
    ret res
    pure (#[(arr, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrPush (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let arr ← allocI64
    let val ← allocI64
    let sz ← load .i64 arr 8
    let cap ← load .i64 arr 16
    let shared ← call rt.isShared #[arr]
    let lbl_grow ← freshLbl
    brCmpImm .ne shared 0 lbl_grow
    brCmp .uge sz cap lbl_grow
    storeIdx .i64 arr sz 8 24 val
    let sz1 ← ibinImm .add sz 1
    store .i64 arr 8 sz1
    ret arr
    label lbl_grow
    let ncap ← ibinImm .shl sz 1
    let lbl_cmin ← freshLbl
    brCmpImm .uge ncap 8 lbl_cmin
    let c8 ← cI64 8
    mov ncap c8
    label lbl_cmin
    let sz1g ← ibinImm .add sz 1
    let lbl_cfit ← freshLbl
    brCmp .uge ncap sz1g lbl_cfit
    mov ncap sz1g
    label lbl_cfit
    let b24 ← cI64 24
    let bytes ← lea b24 ncap 8 0
    let na ← call rt.alloc #[bytes]
    storeImm .u32 na 0 1
    storeImm .u16 na 4 0
    storeImm .u8 na 6 0
    storeImm .u8 na 7 tagArray.toNat
    store .i64 na 8 sz1g
    store .i64 na 16 ncap
    let i ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_cp_done ← freshLbl
    label lbl_cp
    brCmp .uge i sz lbl_cp_done
    let el ← loadIdx .i64 arr i 8 24
    let lbl_noinc ← freshLbl
    brCmpImm .eq shared 0 lbl_noinc
    emitIncInline rt el 1
    label lbl_noinc
    storeIdx .i64 na i 8 24 el
    let i1 ← ibinImm .add i 1
    mov i i1
    jmp lbl_cp
    label lbl_cp_done
    storeIdx .i64 na sz 8 24 val
    let lbl_ret ← freshLbl
    let lbl_move_free ← freshLbl
    brCmpImm .eq shared 0 lbl_move_free
    let c1 ← cI64 1
    callVoid rt.dec #[arr, c1]
    jmp lbl_ret
    label lbl_move_free
    callVoid rt.free #[arr]
    label lbl_ret
    ret na
    pure (#[(arr, .i64), (val, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrPop (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let arr ← allocI64
    let sz ← load .i64 arr 8
    let lbl_empty ← freshLbl
    brCmpImm .eq sz 0 lbl_empty
    let nsz ← ibinImm .sub sz 1
    let shared ← call rt.isShared #[arr]
    let lbl_copy ← freshLbl
    brCmpImm .ne shared 0 lbl_copy
    let last ← loadIdx .i64 arr nsz 8 24
    let c1 ← cI64 1
    callVoid rt.dec #[last, c1]
    store .i64 arr 8 nsz
    ret arr
    label lbl_copy
    let b24 ← cI64 24
    let bytes ← lea b24 nsz 8 0
    let na ← call rt.alloc #[bytes]
    storeImm .u32 na 0 1
    storeImm .u16 na 4 0
    storeImm .u8 na 6 0
    storeImm .u8 na 7 tagArray.toNat
    store .i64 na 8 nsz
    store .i64 na 16 nsz
    let i ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_done ← freshLbl
    label lbl_cp
    brCmp .uge i nsz lbl_done
    let el ← loadIdx .i64 arr i 8 24
    emitIncInline rt el 1
    storeIdx .i64 na i 8 24 el
    let i1 ← ibinImm .add i 1
    mov i i1
    jmp lbl_cp
    label lbl_done
    let c1b ← cI64 1
    callVoid rt.dec #[arr, c1b]
    ret na
    label lbl_empty
    ret arr
    pure (#[(arr, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildArrSwap (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let arr ← allocI64
    let in_ ← allocI64
    let jn ← allocI64
    let iv ← call rt.uintOfNat #[in_]
    let jv ← call rt.uintOfNat #[jn]
    let sz ← load .i64 arr 8
    let lbl_ret_arr ← freshLbl
    brCmp .eq iv jv lbl_ret_arr
    brCmp .uge iv sz lbl_ret_arr
    brCmp .uge jv sz lbl_ret_arr
    let shared ← call rt.isShared #[arr]
    let out ← allocI64
    mov out arr
    let lbl_do_swap ← freshLbl
    brCmpImm .eq shared 0 lbl_do_swap
    let b24 ← cI64 24
    let bytes ← lea b24 sz 8 0
    let na ← call rt.alloc #[bytes]
    storeImm .u32 na 0 1
    storeImm .u16 na 4 0
    storeImm .u8 na 6 0
    storeImm .u8 na 7 tagArray.toNat
    store .i64 na 8 sz
    store .i64 na 16 sz
    let k ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_cpd ← freshLbl
    label lbl_cp
    brCmp .uge k sz lbl_cpd
    let el ← loadIdx .i64 arr k 8 24
    emitIncInline rt el 1
    storeIdx .i64 na k 8 24 el
    let k1 ← ibinImm .add k 1
    mov k k1
    jmp lbl_cp
    label lbl_cpd
    let c1 ← cI64 1
    callVoid rt.dec #[arr, c1]
    mov out na
    label lbl_do_swap
    let ei ← loadIdx .i64 out iv 8 24
    let ej ← loadIdx .i64 out jv 8 24
    storeIdx .i64 out iv 8 24 ej
    storeIdx .i64 out jv 8 24 ei
    ret out
    label lbl_ret_arr
    ret arr
    pure (#[(arr, .i64), (in_, .i64), (jn, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStMkRef (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let val ← allocI64
    let c16 ← cI64 16
    let r ← call rt.alloc #[c16]
    storeImm .u32 r 0 1
    storeImm .u16 r 4 16
    storeImm .u8 r 6 1
    storeImm .u8 r 7 tagRef.toNat
    store .i64 r 8 val
    ret r
    pure (#[(val, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStRefGet (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let r ← allocI64
    let v ← load .i64 r 8
    emitIncInline rt v 1
    ret v
    pure (#[(r, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStRefSwap : IrFunc :=
  let (ps, b) := (do
    let r ← allocI64
    let nv ← allocI64
    let old ← load .i64 r 8
    store .i64 r 8 nv
    ret old
    pure (#[(r, .i64), (nv, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildPanicCore : IrFunc :=
  let (ps, b) := (do
    let dflt ← allocI64
    let msg ← allocI64
    let msz ← load .i64 msg 8
    let len ← ibinImm .sub msz 1
    let ptr ← ibinImm .add msg 32
    let fd2 ← cI64 2
    let _ ← syscall 1 #[fd2, ptr, len]
    ret dflt
    pure (#[(dflt, .i64), (msg, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildDbgSleep (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let ms ← allocI64
    let f ← allocI64
    let ts_off ← allocStack 16
    let ts ← stackAddr ts_off
    let c1000 ← cI64 1000
    let sec ← ibin .udiv ms c1000
    let rem ← ibin .umod ms c1000
    let c1m ← cI64 1000000
    let nsec ← ibin .mul rem c1m
    store .i64 ts 0 sec
    store .i64 ts 8 nsec
    let z ← cI64 0
    let _ ← syscall 35 #[ts, z]
    let u ← cI64 1
    let r ← call (arrGetD rt.apply 0 0) #[f, u]
    ret r
    pure (#[(ms, .i64), (f, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

end Martel.LeanIr
