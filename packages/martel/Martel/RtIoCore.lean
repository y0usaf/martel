import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def buildIoMakeOk (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let v ← allocI64
    let c0 ← cI64 0
    let c1 ← cI64 1
    let c16 ← cI64 16
    let o ← call rt.allocCtor #[c0, c1, c16]
    store .i64 o 8 v
    ret o
    pure (#[(v, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildIoMakeErr (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let e ← allocI64
    let c1 ← cI64 1
    let c16 ← cI64 16
    let o ← call rt.allocCtor #[c1, c1, c16]
    store .i64 o 8 e
    ret o
    pure (#[(e, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildIoErrnoErr (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (s_enoent, ro') := ro.internLeanString "no such file or directory"
  ro := ro'
  let (s_eacces, ro') := ro.internLeanString "permission denied"
  ro := ro'
  let (s_eexist, ro') := ro.internLeanString "file exists"
  ro := ro'
  let (s_other, ro') := ro.internLeanString "system error"
  ro := ro'
  let (ps, b) := (do
      let errno ← allocI64
      let path ← allocI64
      let c1_inc ← cI64 1
      callVoid rt.inc #[path, c1_inc]
      let lbl_chk_perm ← freshLbl
      let lbl_chk_exist ← freshLbl
      let lbl_other ← freshLbl
      brCmpImm .ne errno 2 lbl_chk_perm
      let c11 ← cI64 11
      let c2 ← cI64 2
      let c32 ← cI64 32
      let e1 ← call rt.allocCtor #[c11, c2, c32]
      let d1 ← leaRodata s_enoent
      store .i64 e1 8 path
      store .i64 e1 16 d1
      store .u32 e1 24 errno
      let r1 ← call rt.ioMakeErr #[e1]
      ret r1
      label lbl_chk_perm
      let lbl_is_perm ← freshLbl
      brCmpImm .eq errno 13 lbl_is_perm
      brCmpImm .eq errno 1 lbl_is_perm
      jmp lbl_chk_exist
      label lbl_is_perm
      let c1 ← cI64 1
      let c16 ← cI64 16
      let some_p ← call rt.allocCtor #[c1, c1, c16]
      store .i64 some_p 8 path
      let c13 ← cI64 13
      let c2p ← cI64 2
      let c32p ← cI64 32
      let e2 ← call rt.allocCtor #[c13, c2p, c32p]
      let d2 ← leaRodata s_eacces
      store .i64 e2 8 some_p
      store .i64 e2 16 d2
      store .u32 e2 24 errno
      let r2 ← call rt.ioMakeErr #[e2]
      ret r2
      label lbl_chk_exist
      brCmpImm .ne errno 17 lbl_other
      let c1e ← cI64 1
      let c16e ← cI64 16
      let some_pe ← call rt.allocCtor #[c1e, c1e, c16e]
      store .i64 some_pe 8 path
      let c0e ← cI64 0
      let c2e ← cI64 2
      let c32e ← cI64 32
      let e3 ← call rt.allocCtor #[c0e, c2e, c32e]
      let d3 ← leaRodata s_eexist
      store .i64 e3 8 some_pe
      store .i64 e3 16 d3
      store .u32 e3 24 errno
      let r3 ← call rt.ioMakeErr #[e3]
      ret r3
      label lbl_other
      let c1o ← cI64 1
      let c24o ← cI64 24
      let e4 ← call rt.allocCtor #[c1o, c1o, c24o]
      let d4 ← leaRodata s_other
      store .i64 e4 8 d4
      store .u32 e4 16 errno
      let r4 ← call rt.ioMakeErr #[e4]
      ret r4
      pure (#[(errno, .i64), (path, .i64)] : Array (VReg × Ty))).run {}
  let f : IrFunc := { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }
  return (f, ro)

def emitWriteAll (fd : VReg) (ptr : VReg) (len : VReg) : BldM VReg := do
  let off ← cI64 0
  let rc_out ← cI64 0
  let lbl_loop ← freshLbl
  let lbl_done ← freshLbl
  label lbl_loop
  brCmp .uge off len lbl_done
  let p ← ibin .add ptr off
  let rem ← ibin .sub len off
  let w ← syscall 1 #[fd, p, rem]
  let lbl_pos ← freshLbl
  brCmpImm .gt w 0 lbl_pos
  let lbl_eintr ← freshLbl
  brCmpImm .eq w (-4) lbl_eintr
  mov rc_out w
  jmp lbl_done
  label lbl_eintr
  jmp lbl_loop
  label lbl_pos
  let off2 ← ibin .add off w
  mov off off2
  jmp lbl_loop
  label lbl_done
  pure rc_out

def buildStreamFlush (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let w ← allocI64
    let u ← cI64 1
    let r ← call rt.ioMakeOk #[u]
    ret r
    pure (#[(h, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStreamRead (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let boxed_n ← allocI64
    let w ← allocI64
    let n ← load .i64 boxed_n 8
    let c1 ← cI64 1
    callVoid rt.dec #[boxed_n, c1]
    let r ← call rt.ioHandleRead #[h, n]
    ret r
    pure (#[(h, .i64), (boxed_n, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStreamWrite (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let ba ← allocI64
    let w ← allocI64
    let r ← call rt.ioHandleWrite #[h, ba]
    let c1 ← cI64 1
    callVoid rt.dec #[ba, c1]
    ret r
    pure (#[(h, .i64), (ba, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStreamPutstr (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let s ← allocI64
    let w ← allocI64
    let r ← call rt.ioHandlePutstr #[h, s]
    let c1 ← cI64 1
    callVoid rt.dec #[s, c1]
    ret r
    pure (#[(h, .i64), (s, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStreamGetline (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let w ← allocI64
    let fd ← load .i64 h 8
    let cap ← cI64 256
    let buf ← call rt.alloc #[cap]
    let len ← cI64 0
    let ch_off ← allocStack 8
    let ch_ptr ← stackAddr ch_off
    let c1 ← cI64 1
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    let n ← syscall 0 #[fd, ch_ptr, c1]
    brCmpImm .eq n (-4) lbl_loop
    brCmpImm .le n 0 lbl_done
    let lbl_fit ← freshLbl
    brCmp .ult len cap lbl_fit
    let ncap ← ibinImm .shl cap 1
    let nbuf ← call rt.alloc #[ncap]
    let i ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_cpd ← freshLbl
    label lbl_cp
    brCmp .uge i len lbl_cpd
    let by_ ← loadIdx .u8 buf i 1 0
    storeIdx .u8 nbuf i 1 0 by_
    let i1 ← ibinImm .add i 1
    mov i i1
    jmp lbl_cp
    label lbl_cpd
    callVoid rt.free #[buf]
    mov buf nbuf
    mov cap ncap
    label lbl_fit
    let byte ← load .u8 ch_ptr 0
    storeIdx .u8 buf len 1 0 byte
    let len1 ← ibinImm .add len 1
    mov len len1
    brCmpImm .eq byte 10 lbl_done
    jmp lbl_loop
    label lbl_done
    let s ← call rt.strFromBuf #[buf, len]
    callVoid rt.free #[buf]
    let r ← call rt.ioMakeOk #[s]
    ret r
    pure (#[(h, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildStreamIstty : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let w ← allocI64
    let fd ← load .i64 h 8
    let t_off ← allocStack 64
    let t_ptr ← stackAddr t_off
    let req ← cI64 0x5401
    let rc ← syscall 16 #[fd, req, t_ptr]
    let lbl_yes ← freshLbl
    brCmpImm .eq rc 0 lbl_yes
    let f ← cI64 1
    ret f
    label lbl_yes
    let t ← cI64 3
    ret t
    pure (#[(h, .i64), (w, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def emitClosure1 (rt : RtIds) (fn_id : UInt32) (arity : Int) (fixed0 : VReg) : BldM VReg := do
  let c24 ← cI64 24
  let c ← call rt.alloc #[c24]
  storeImm .u32 c 0 0
  storeImm .u16 c 4 1
  storeImm .u8 c 6 arity
  storeImm .u8 c 7 tagClosure.toNat
  let fp ← leaFunc fn_id
  store .i64 c 8 fp
  store .i64 c 16 fixed0
  pure c

def buildMakeStream (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let c0 ← cI64 0
    let c6 ← cI64 6
    let c56 ← cI64 56
    let st ← call rt.allocCtor #[c0, c6, c56]
    storeImm .u32 st 0 0
    let f0 ← emitClosure1 rt rt.ioStreamFlush 2 h
    let f1 ← emitClosure1 rt rt.ioStreamRead 3 h
    let f2 ← emitClosure1 rt rt.ioStreamWrite 3 h
    let f3 ← emitClosure1 rt rt.ioStreamGetline 2 h
    let f4 ← emitClosure1 rt rt.ioStreamPutstr 3 h
    let f5 ← emitClosure1 rt rt.ioStreamIstty 2 h
    store .i64 st 8 f0
    store .i64 st 16 f1
    store .i64 st 24 f2
    store .i64 st 32 f3
    store .i64 st 40 f4
    store .i64 st 48 f5
    ret st
    pure (#[(h, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildGetStdStream (rt : RtIds) (fd : Int) : IrFunc :=
  let (ps, b) := (do
    let slot ← leaBss (bssStdStreams + (if fd == 0 then 0 else if fd == 1 then 8 else 16))
    let cur ← load .i64 slot 0
    let lbl_default ← freshLbl
    brCmpImm .eq cur 0 lbl_default
    emitIncInline rt cur 1
    ret cur
    label lbl_default
    let fdv ← cI64 fd
    let z ← cI64 0
    let h ← call rt.allocHandle #[fdv, z]
    let st ← call rt.ioMakeStream #[h]
    ret st
    pure (#[] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildHandleMk (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let mode ← allocI64
    let flags ← cI64 0
    let lbl_open ← freshLbl
    let lbl_m1 ← freshLbl
    let lbl_m2 ← freshLbl
    let lbl_m3 ← freshLbl
    let lbl_m4 ← freshLbl
    brCmpImm .eq mode 0 lbl_open
    label lbl_m1
    brCmpImm .ne mode 1 lbl_m2
    let f1 ← cI64 0x241
    mov flags f1
    jmp lbl_open
    label lbl_m2
    brCmpImm .ne mode 2 lbl_m3
    let f2 ← cI64 0xc1
    mov flags f2
    jmp lbl_open
    label lbl_m3
    brCmpImm .ne mode 3 lbl_m4
    let f3 ← cI64 0x42
    mov flags f3
    jmp lbl_open
    label lbl_m4
    let f4 ← cI64 0x441
    mov flags f4
    label lbl_open
    let dirfd ← cI64 (-100)
    let cstr ← ibinImm .add path 32
    let perm ← cI64 438
    let fd ← syscall 257 #[dirfd, cstr, flags, perm]
    let lbl_err ← freshLbl
    brCmpImm .lt fd 0 lbl_err
    let c1h ← cI64 1
    let h ← call rt.allocHandle #[fd, c1h]
    let ok ← call rt.ioMakeOk #[h]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z fd
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64), (mode, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildHandleRead (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let n ← allocI64
    let fd ← load .i64 h 8
    let total ← ibinImm .add n 24
    let ba ← call rt.alloc #[total]
    storeImm .u32 ba 0 1
    storeImm .u16 ba 4 1
    storeImm .u8 ba 6 0
    storeImm .u8 ba 7 tagSArray.toNat
    let dst ← ibinImm .add ba 24
    let lbl_retry ← freshLbl
    label lbl_retry
    let got ← syscall 0 #[fd, dst, n]
    brCmpImm .eq got (-4) lbl_retry
    let lbl_err ← freshLbl
    brCmpImm .lt got 0 lbl_err
    store .i64 ba 8 got
    store .i64 ba 16 n
    let ok ← call rt.ioMakeOk #[ba]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z got
    let empty_p ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, empty_p]
    ret err
    pure (#[(h, .i64), (n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildHandleWrite (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let ba ← allocI64
    let fd ← load .i64 h 8
    let sz ← load .i64 ba 8
    let ptr ← ibinImm .add ba 24
    let rc ← emitWriteAll fd ptr sz
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z rc
    let ep ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, ep]
    ret err
    pure (#[(h, .i64), (ba, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildHandlePutstr (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let s ← allocI64
    let fd ← load .i64 h 8
    let msz ← load .i64 s 8
    let len ← ibinImm .sub msz 1
    let ptr ← ibinImm .add s 32
    let rc ← emitWriteAll fd ptr len
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z rc
    let ep ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, ep]
    ret err
    pure (#[(h, .i64), (s, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildHandleFlush (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let h ← allocI64
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    pure (#[(h, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildCreateDir (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let dirfd ← cI64 (-100)
    let cstr ← ibinImm .add path 32
    let mode ← cI64 511
    let rc ← syscall 258 #[dirfd, cstr, mode]
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z rc
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildRemoveFile (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let dirfd ← cI64 (-100)
    let cstr ← ibinImm .add path 32
    let z ← cI64 0
    let rc ← syscall 263 #[dirfd, cstr, z]
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let u ← cI64 1
    let ok ← call rt.ioMakeOk #[u]
    ret ok
    label lbl_err
    let eno ← ibin .sub z rc
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildCurrentDir (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let buf_off ← allocStack 4096
    let buf ← stackAddr buf_off
    let sz ← cI64 4096
    let rc ← syscall 79 #[buf, sz]
    let lbl_err ← freshLbl
    brCmpImm .le rc 0 lbl_err
    let len ← ibinImm .sub rc 1
    let s ← call rt.strFromBuf #[buf, len]
    let ok ← call rt.ioMakeOk #[s]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z rc
    let ep ← cI64 1
    let err ← call rt.ioErrnoErr #[eno, ep]
    ret err
    pure (#[] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildAppPath (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (proc_exe, ro') := ro.internCStr "/proc/self/exe"
  ro := ro'
  let (ps, b) := (do
      let buf_off ← allocStack 4096
      let buf ← stackAddr buf_off
      let sz ← cI64 4095
      let p ← leaRodata proc_exe
      let rc ← syscall 89 #[p, buf, sz]
      let lbl_err ← freshLbl
      brCmpImm .lt rc 0 lbl_err
      let s ← call rt.strFromBuf #[buf, rc]
      let ok ← call rt.ioMakeOk #[s]
      ret ok
      label lbl_err
      let z ← cI64 0
      let eno ← ibin .sub z rc
      let ep ← cI64 1
      let err ← call rt.ioErrnoErr #[eno, ep]
      ret err
      pure (#[] : Array (VReg × Ty))).run {}
  let f : IrFunc := { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }
  return (f, ro)

def buildRealPath (rt : RtIds) (ro : RodataPool) : IrFunc × RodataPool :=
  Id.run do
  let mut ro := ro
  let (proc_fd_prefix, ro') := ro.internCStr "/proc/self/fd/"
  ro := ro'
  let (ps, b) := (do
      let path ← allocI64
      let dirfd ← cI64 (-100)
      let cstr ← ibinImm .add path 32
      let flags ← cI64 0x200000
      let mode ← cI64 0
      let fd ← syscall 257 #[dirfd, cstr, flags, mode]
      let lbl_err ← freshLbl
      brCmpImm .lt fd 0 lbl_err
      let pbuf_off ← allocStack 64
      let pbuf ← stackAddr pbuf_off
      let pref ← leaRodata proc_fd_prefix
      let i ← cI64 0
      let lbl_cp ← freshLbl
      let lbl_cpd ← freshLbl
      label lbl_cp
      brCmpImm .uge i 14 lbl_cpd
      let ch ← loadIdx .u8 pref i 1 0
      storeIdx .u8 pbuf i 1 0 ch
      let i1 ← ibinImm .add i 1
      mov i i1
      jmp lbl_cp
      label lbl_cpd
      let d_off ← allocStack 32
      let dbuf ← stackAddr d_off
      let dpos ← cI64 24
      let cur ← allocI64
      mov cur fd
      let c10 ← cI64 10
      let lbl_nz ← freshLbl
      let lbl_dd ← freshLbl
      brCmpImm .ne cur 0 lbl_nz
      let dp0 ← ibinImm .sub dpos 1
      mov dpos dp0
      let c48 ← cI64 48
      storeIdx .u8 dbuf dpos 1 0 c48
      jmp lbl_dd
      label lbl_nz
      let lbl_dl ← freshLbl
      label lbl_dl
      brCmpImm .eq cur 0 lbl_dd
      let rem ← ibin .umod cur c10
      let q ← ibin .udiv cur c10
      let dg ← ibinImm .add rem 48
      let dpn ← ibinImm .sub dpos 1
      mov dpos dpn
      storeIdx .u8 dbuf dpos 1 0 dg
      mov cur q
      jmp lbl_dl
      label lbl_dd
      let wpos ← cI64 14
      let lbl_w ← freshLbl
      let lbl_wd ← freshLbl
      label lbl_w
      brCmpImm .uge dpos 24 lbl_wd
      let ch ← loadIdx .u8 dbuf dpos 1 0
      storeIdx .u8 pbuf wpos 1 0 ch
      let d1 ← ibinImm .add dpos 1
      let w1 ← ibinImm .add wpos 1
      mov dpos d1
      mov wpos w1
      jmp lbl_w
      label lbl_wd
      let z ← cI64 0
      storeIdx .u8 pbuf wpos 1 0 z
      let out_off ← allocStack 4096
      let out_buf ← stackAddr out_off
      let c4095 ← cI64 4095
      let rl ← syscall 89 #[pbuf, out_buf, c4095]
      let _ ← syscall 3 #[fd]
      let lbl_rerr ← freshLbl
      brCmpImm .lt rl 0 lbl_rerr
      let res ← call rt.strFromBuf #[out_buf, rl]
      let c1 ← cI64 1
      callVoid rt.dec #[path, c1]
      let ok ← call rt.ioMakeOk #[res]
      ret ok
      label lbl_rerr
      let eno2 ← ibin .sub z rl
      let err2 ← call rt.ioErrnoErr #[eno2, path]
      ret err2
      label lbl_err
      let z2 ← cI64 0
      let eno ← ibin .sub z2 fd
      let err ← call rt.ioErrnoErr #[eno, path]
      ret err
      pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  let f : IrFunc := { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }
  return (f, ro)

def buildGetEnv (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let name ← allocI64
    let nmsz ← load .i64 name 8
    let nlen ← ibinImm .sub nmsz 1
    let nptr ← ibinImm .add name 32
    let envp_slot ← leaBss bssEnvp
    let envp ← load .i64 envp_slot 0
    let lbl_none ← freshLbl
    brCmpImm .eq envp 0 lbl_none
    let idx ← cI64 0
    let lbl_outer ← freshLbl
    label lbl_outer
    let entry ← loadIdx .i64 envp idx 8 0
    brCmpImm .eq entry 0 lbl_none
    let j ← cI64 0
    let lbl_cmp ← freshLbl
    let lbl_next_e ← freshLbl
    let lbl_chk_eq ← freshLbl
    label lbl_cmp
    brCmp .uge j nlen lbl_chk_eq
    let ea ← loadIdx .u8 entry j 1 0
    let eb ← loadIdx .u8 nptr j 1 0
    brCmp .ne ea eb lbl_next_e
    let j1 ← ibinImm .add j 1
    mov j j1
    jmp lbl_cmp
    label lbl_chk_eq
    let eq_ch ← loadIdx .u8 entry nlen 1 0
    brCmpImm .ne eq_ch 61 lbl_next_e
    let val_start ← lea entry nlen 1 1
    let vlen ← cI64 0
    let lbl_vl ← freshLbl
    let lbl_vd ← freshLbl
    label lbl_vl
    let vc ← loadIdx .u8 val_start vlen 1 0
    brCmpImm .eq vc 0 lbl_vd
    let v1 ← ibinImm .add vlen 1
    mov vlen v1
    jmp lbl_vl
    label lbl_vd
    let vstr ← call rt.strFromBuf #[val_start, vlen]
    let c1 ← cI64 1
    let c16 ← cI64 16
    let some_v ← call rt.allocCtor #[c1, c1, c16]
    store .i64 some_v 8 vstr
    ret some_v
    label lbl_next_e
    let idx1 ← ibinImm .add idx 1
    mov idx idx1
    jmp lbl_outer
    label lbl_none
    let none ← cI64 1
    ret none
    pure (#[(name, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildMonoTime (rt : RtIds) (nanos : Bool) : IrFunc :=
  let (ps, b) := (do
    let ts_off ← allocStack 16
    let ts ← stackAddr ts_off
    let clk ← cI64 1
    let _ ← syscall 228 #[clk, ts]
    let sec ← load .i64 ts 0
    let nsec ← load .i64 ts 8
    let val ←
      if nanos then do
        let c1e9 ← cI64 1000000000
        let s1 ← ibin .mul sec c1e9
        ibin .add s1 nsec
      else do
        let c1e3 ← cI64 1000
        let c1e6 ← cI64 1000000
        let s1 ← ibin .mul sec c1e3
        let n1 ← ibin .udiv nsec c1e6
        ibin .add s1 n1
    let nat ← call rt.uint64ToNat #[val]
    ret nat
    pure (#[] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildMetadata (rt : RtIds) (sys_nr : Int) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let st_off ← allocStack 160
    let st ← stackAddr st_off
    let cstr ← ibinImm .add path 32
    let rc ← syscall sys_nr #[cstr, st]
    let lbl_err ← freshLbl
    brCmpImm .lt rc 0 lbl_err
    let nlink ← load .i64 st 16
    let mode ← load .u32 st 24
    let fsize ← load .i64 st 48
    let asec ← load .i64 st 72
    let ansec ← load .i64 st 80
    let msec ← load .i64 st 88
    let mnsec ← load .i64 st 96
    let ft ← cI64 3
    let fmt ← ibinImm .and mode 61440
    let lbl_ft_done ← freshLbl
    let lbl_chk_reg ← freshLbl
    let lbl_chk_lnk ← freshLbl
    brCmpImm .ne fmt 16384 lbl_chk_reg
    let f0 ← cI64 0
    mov ft f0
    jmp lbl_ft_done
    label lbl_chk_reg
    brCmpImm .ne fmt 32768 lbl_chk_lnk
    let f1 ← cI64 1
    mov ft f1
    jmp lbl_ft_done
    label lbl_chk_lnk
    brCmpImm .ne fmt 40960 lbl_ft_done
    let f2 ← cI64 2
    mov ft f2
    label lbl_ft_done
    let asec_i ← call rt.intFromI64 #[asec]
    let msec_i ← call rt.intFromI64 #[msec]
    let c0 ← cI64 0
    let c1 ← cI64 1
    let c24 ← cI64 24
    let atime ← call rt.allocCtor #[c0, c1, c24]
    store .i64 atime 8 asec_i
    store .u32 atime 16 ansec
    let mtime ← call rt.allocCtor #[c0, c1, c24]
    store .i64 mtime 8 msec_i
    store .u32 mtime 16 mnsec
    let c2 ← cI64 2
    let c48 ← cI64 48
    let md ← call rt.allocCtor #[c0, c2, c48]
    store .i64 md 8 atime
    store .i64 md 16 mtime
    store .i64 md 24 fsize
    store .i64 md 32 nlink
    store .u8 md 40 ft
    let ok ← call rt.ioMakeOk #[md]
    ret ok
    label lbl_err
    let z ← cI64 0
    let eno ← ibin .sub z rc
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildReadDir (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let dirfd ← cI64 (-100)
    let cstr ← ibinImm .add path 32
    let flags ← cI64 0x10000
    let z ← cI64 0
    let fd ← syscall 257 #[dirfd, cstr, flags, z]
    let lbl_err ← freshLbl
    brCmpImm .lt fd 0 lbl_err
    let cap0 ← cI64 33
    let arr ← call rt.arrEmpty #[cap0]
    let dbuf_off ← allocStack 4096
    let dbuf ← stackAddr dbuf_off
    let c4096 ← cI64 4096
    let lbl_rd ← freshLbl
    let lbl_done ← freshLbl
    label lbl_rd
    let nread ← syscall 217 #[fd, dbuf, c4096]
    brCmpImm .le nread 0 lbl_done
    let pos ← cI64 0
    let lbl_ent ← freshLbl
    label lbl_ent
    brCmp .uge pos nread lbl_rd
    let ent ← ibin .add dbuf pos
    let reclen ← load .u16 ent 16
    let nm ← ibinImm .add ent 19
    let nlen ← cI64 0
    let lbl_sl ← freshLbl
    let lbl_sd ← freshLbl
    label lbl_sl
    let ch ← loadIdx .u8 nm nlen 1 0
    brCmpImm .eq ch 0 lbl_sd
    let nl1 ← ibinImm .add nlen 1
    mov nlen nl1
    jmp lbl_sl
    label lbl_sd
    let lbl_skip ← freshLbl
    let b0 ← load .u8 nm 0
    let lbl_keep ← freshLbl
    brCmpImm .ne b0 46 lbl_keep
    brCmpImm .eq nlen 1 lbl_skip
    brCmpImm .ne nlen 2 lbl_keep
    let b1 ← load .u8 nm 1
    brCmpImm .eq b1 46 lbl_skip
    label lbl_keep
    let fstr ← call rt.strFromBuf #[nm, nlen]
    let c0 ← cI64 0
    let c2 ← cI64 2
    let c24 ← cI64 24
    let de ← call rt.allocCtor #[c0, c2, c24]
    let lbl_noinc ← freshLbl
    let prc ← load .u32 path 0
    brCmpImm .eq prc 0 lbl_noinc
    let prc1 ← ibinImm .add prc 1
    store .u32 path 0 prc1
    label lbl_noinc
    store .i64 de 8 path
    store .i64 de 16 fstr
    let arr2 ← call rt.arrPush #[arr, de]
    mov arr arr2
    label lbl_skip
    let pos1 ← ibin .add pos reclen
    mov pos pos1
    jmp lbl_ent
    label lbl_done
    let _ ← syscall 3 #[fd]
    let ok ← call rt.ioMakeOk #[arr]
    ret ok
    label lbl_err
    let eno ← ibin .sub z fd
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildReadBinFileFast (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let path ← allocI64
    let dirfd ← cI64 (-100)
    let cstr ← ibinImm .add path 32
    let z ← cI64 0
    let fd ← syscall 257 #[dirfd, cstr, z, z]
    let lbl_err ← freshLbl
    brCmpImm .lt fd 0 lbl_err
    let st_off ← allocStack 160
    let st ← stackAddr st_off
    let frc ← syscall 5 #[fd, st]
    let fsize ← load .i64 st 48
    let lbl_stream ← freshLbl
    brCmpImm .lt frc 0 lbl_stream
    brCmpImm .le fsize 0 lbl_stream
    let total ← ibinImm .add fsize 24
    let ba ← call rt.alloc #[total]
    storeImm .u32 ba 0 1
    storeImm .u16 ba 4 1
    storeImm .u8 ba 6 0
    storeImm .u8 ba 7 tagSArray.toNat
    store .i64 ba 16 fsize
    let dst ← ibinImm .add ba 24
    let off ← cI64 0
    let lbl_rl ← freshLbl
    let lbl_rd ← freshLbl
    label lbl_rl
    brCmp .uge off fsize lbl_rd
    let p ← ibin .add dst off
    let rem ← ibin .sub fsize off
    let got ← syscall 0 #[fd, p, rem]
    let lbl_rpos ← freshLbl
    brCmpImm .gt got 0 lbl_rpos
    brCmpImm .eq got (-4) lbl_rl
    jmp lbl_rd
    label lbl_rpos
    let off1 ← ibin .add off got
    mov off off1
    jmp lbl_rl
    label lbl_rd
    store .i64 ba 8 off
    let _ ← syscall 3 #[fd]
    let ok ← call rt.ioMakeOk #[ba]
    ret ok
    label lbl_stream
    let cap ← cI64 65536
    let sbuf ← call rt.alloc #[cap]
    let slen ← cI64 0
    let lbl_sl ← freshLbl
    let lbl_sd ← freshLbl
    label lbl_sl
    let rem_cap ← ibin .sub cap slen
    let lbl_sfit ← freshLbl
    brCmpImm .uge rem_cap 4096 lbl_sfit
    let ncap ← ibinImm .shl cap 1
    let nbuf ← call rt.alloc #[ncap]
    let ci ← cI64 0
    let lbl_cp ← freshLbl
    let lbl_cpd ← freshLbl
    label lbl_cp
    brCmp .uge ci slen lbl_cpd
    let by_ ← loadIdx .u8 sbuf ci 1 0
    storeIdx .u8 nbuf ci 1 0 by_
    let ci1 ← ibinImm .add ci 1
    mov ci ci1
    jmp lbl_cp
    label lbl_cpd
    callVoid rt.free #[sbuf]
    mov sbuf nbuf
    mov cap ncap
    label lbl_sfit
    let sp ← ibin .add sbuf slen
    let srem ← ibin .sub cap slen
    let sg ← syscall 0 #[fd, sp, srem]
    let lbl_spos ← freshLbl
    brCmpImm .gt sg 0 lbl_spos
    brCmpImm .eq sg (-4) lbl_sl
    jmp lbl_sd
    label lbl_spos
    let slen1 ← ibin .add slen sg
    mov slen slen1
    jmp lbl_sl
    label lbl_sd
    let _ ← syscall 3 #[fd]
    let stot ← ibinImm .add slen 24
    let sba ← call rt.alloc #[stot]
    storeImm .u32 sba 0 1
    storeImm .u16 sba 4 1
    storeImm .u8 sba 6 0
    storeImm .u8 sba 7 tagSArray.toNat
    store .i64 sba 8 slen
    store .i64 sba 16 slen
    let sdst ← ibinImm .add sba 24
    let si ← cI64 0
    let lbl_sc ← freshLbl
    let lbl_scd ← freshLbl
    label lbl_sc
    brCmp .uge si slen lbl_scd
    let by_ ← loadIdx .u8 sbuf si 1 0
    storeIdx .u8 sdst si 1 0 by_
    let si1 ← ibinImm .add si 1
    mov si si1
    jmp lbl_sc
    label lbl_scd
    callVoid rt.free #[sbuf]
    let ok2 ← call rt.ioMakeOk #[sba]
    ret ok2
    label lbl_err
    let eno ← ibin .sub z fd
    let err ← call rt.ioErrnoErr #[eno, path]
    ret err
    pure (#[(path, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

end Martel.LeanIr
