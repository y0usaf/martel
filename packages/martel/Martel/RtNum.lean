import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def buildUsizeRepr (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let val ← allocI64
    let buf_off ← allocStack 32
    let buf ← stackAddr buf_off
    let pos ← cI64 24
    let cur ← allocI64
    mov cur val
    let c10 ← cI64 10
    let lbl_nz ← freshLbl
    brCmpImm .ne cur 0 lbl_nz
    let p0 ← ibinImm .sub pos 1
    mov pos p0
    let c48 ← cI64 48
    storeIdx .u8 buf pos 1 0 c48
    let lbl_done ← freshLbl
    jmp lbl_done
    label lbl_nz
    let lbl_loop ← freshLbl
    label lbl_loop
    brCmpImm .eq cur 0 lbl_done
    let q ← ibin .udiv cur c10
    let q10 ← ibinImm .mul q 10
    let rem ← ibin .sub cur q10
    let ch ← ibinImm .add rem 48
    let pn ← ibinImm .sub pos 1
    mov pos pn
    storeIdx .u8 buf pos 1 0 ch
    mov cur q
    jmp lbl_loop
    label lbl_done
    let start ← ibin .add buf pos
    let c24 ← cI64 24
    let len ← ibin .sub c24 pos
    let s ← call rt.strFromBuf #[start, len]
    ret s
    pure (#[(val, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

end Martel.LeanIr
