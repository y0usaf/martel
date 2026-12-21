import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def heapDirectMin : Int := 64 * 1024
def heapDirectCache : Int := 2048 * 1024

def buildIdentity1 : IrFunc :=
  let (ps, b) := (do
    let x ← allocI64
    ret x
    pure (#[(x, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildAlloc : IrFunc :=
  let (ps, b) := (do
    let raw_sz ← allocI64
    let sz_tmp ← ibinImm .add raw_sz 15
    let sz ← ibinImm .and sz_tmp (-16)
    let lbl_min_ok ← freshLbl
    brCmpImm .uge sz 16 lbl_min_ok
    let c16 ← cI64 16
    mov sz c16
    label lbl_min_ok
    let lbl_direct ← freshLbl
    brCmpImm .ugt sz heapDirectMin lbl_direct
    let cls ← allocI64
    let bsz ← allocI64
    let lbl_have ← freshLbl
    let lbl_big ← freshLbl
    brCmpImm .ugt sz 512 lbl_big
    let small_cls ← ibinImm .ushr sz 4
    mov cls small_cls
    let small_bsz ← ibinImm .add sz 16
    mov bsz small_bsz
    jmp lbl_have
    label lbl_big
    let pow ← cI64 1024
    let c33 ← cI64 33
    mov cls c33
    let lbl_pow ← freshLbl
    let lbl_pow_done ← freshLbl
    label lbl_pow
    brCmp .uge pow sz lbl_pow_done
    let pow2 ← ibinImm .shl pow 1
    mov pow pow2
    let cls1 ← ibinImm .add cls 1
    mov cls cls1
    jmp lbl_pow
    label lbl_pow_done
    let big_bsz ← ibinImm .add pow 16
    mov bsz big_bsz
    label lbl_have
    let locked ← emitHeapLock
    let blk ← allocI64
    let fl_base ← leaBss bssFreelist
    let head ← loadIdx .i64 fl_base cls 8 0
    let lbl_bump ← freshLbl
    let lbl_out ← freshLbl
    brCmpImm .eq head 0 lbl_bump
    let next ← load .i64 head 8
    storeIdx .i64 fl_base cls 8 0 next
    mov blk head
    jmp lbl_out
    label lbl_bump
    let cur_addr ← leaBss bssHeapCur
    let end_addr ← leaBss bssHeapEnd
    let cur ← load .i64 cur_addr 0
    let end_ ← load .i64 end_addr 0
    let nxt ← ibin .add cur bsz
    let lbl_refill ← freshLbl
    brCmpImm .eq cur 0 lbl_refill
    brCmp .ugt nxt end_ lbl_refill
    store .i64 cur_addr 0 nxt
    mov blk cur
    jmp lbl_out
    label lbl_refill
    let chunk_sz ← cI64 (16 * 1024 * 1024)
    let p ← allocI64
    emit (.mmapAnon p chunk_sz)
    let new_end ← ibin .add p chunk_sz
    let new_cur ← ibin .add p bsz
    store .i64 cur_addr 0 new_cur
    store .i64 end_addr 0 new_end
    mov blk p
    label lbl_out
    emitHeapUnlock locked
    store .i64 blk 0 cls
    let obj ← ibinImm .add blk 16
    ret obj
    label lbl_direct
    let dsz ← ibinImm .add sz (32 + 4095)
    let dal ← ibinImm .and dsz (-4096)
    let dp ← allocI64
    let dlocked ← emitHeapLock
    let link ← allocI64
    let dc_head ← leaBss bssFreelist
    mov link dc_head
    let best ← allocI64
    let zero ← cI64 0
    mov best zero
    let best_len ← allocI64
    let dq ← ibinImm .ushr dal 2
    let dcap ← ibin .add dal dq
    mov best_len dcap
    let lbl_scan ← freshLbl
    let lbl_next ← freshLbl
    let lbl_scanned ← freshLbl
    let lbl_miss ← freshLbl
    let lbl_dhave ← freshLbl
    label lbl_scan
    let cur ← load .i64 link 0
    brCmpImm .eq cur 0 lbl_scanned
    let clen ← load .i64 cur 8
    brCmp .ult clen dal lbl_next
    brCmp .ugt clen best_len lbl_next
    mov best link
    mov best_len clen
    label lbl_next
    let nl ← ibinImm .add cur 24
    mov link nl
    jmp lbl_scan
    label lbl_scanned
    brCmpImm .eq best 0 lbl_miss
    let hit ← load .i64 best 0
    let hnext ← load .i64 hit 24
    store .i64 best 0 hnext
    mov dp hit
    jmp lbl_dhave
    label lbl_miss
    emitHeapUnlock dlocked
    let dbase ← allocI64
    emit (.mmapAnon dbase dal)
    let dblk ← ibinImm .add dbase 16
    let z ← cI64 0
    store .i64 dblk 0 z
    store .i64 dblk 8 dal
    let dobj ← ibinImm .add dbase 32
    ret dobj
    label lbl_dhave
    emitHeapUnlock dlocked
    let hobj ← ibinImm .add dp 16
    ret hobj
    pure (#[(raw_sz, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildFree : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let lbl_ret ← freshLbl
    brCmpImm .eq obj 0 lbl_ret
    brTestImm obj 15 false lbl_ret
    let blk ← ibinImm .sub obj 16
    let cls ← load .i64 blk 0
    let lbl_class ← freshLbl
    brCmpImm .ne cls 0 lbl_class
    let len ← load .i64 blk 8
    let lbl_unmap ← freshLbl
    brCmpImm .ugt len heapDirectCache lbl_unmap
    let locked_d ← emitHeapLock
    let head_addr ← leaBss bssFreelist
    let old_head ← load .i64 head_addr 0
    store .i64 blk 24 old_head
    store .i64 head_addr 0 blk
    let total ← allocI64
    mov total len
    let link ← allocI64
    let first_link ← ibinImm .add blk 24
    mov link first_link
    let victim ← allocI64
    let zero ← cI64 0
    mov victim zero
    let lbl_walk ← freshLbl
    let lbl_cut ← freshLbl
    let lbl_walked ← freshLbl
    label lbl_walk
    let cur ← load .i64 link 0
    brCmpImm .eq cur 0 lbl_walked
    let clen ← load .i64 cur 8
    let t2 ← ibin .add total clen
    mov total t2
    brCmpImm .ugt total heapDirectCache lbl_cut
    let nl ← ibinImm .add cur 24
    mov link nl
    jmp lbl_walk
    label lbl_cut
    mov victim cur
    store .i64 link 0 zero
    label lbl_walked
    emitHeapUnlock locked_d
    let lbl_vloop ← freshLbl
    label lbl_vloop
    brCmpImm .eq victim 0 lbl_ret
    let vnext ← load .i64 victim 24
    let vlen ← load .i64 victim 8
    let vbase ← ibinImm .sub victim 16
    emit (.munmap vbase vlen)
    mov victim vnext
    jmp lbl_vloop
    label lbl_unmap
    let ubase ← ibinImm .sub blk 16
    emit (.munmap ubase len)
    retVoid
    label lbl_class
    brCmpImm .uge cls heapClasses lbl_ret
    let z ← cI64 0
    store .u32 obj 0 z
    let locked ← emitHeapLock
    let fl_base ← leaBss bssFreelist
    let head ← loadIdx .i64 fl_base cls 8 0
    store .i64 blk 8 head
    storeIdx .i64 fl_base cls 8 0 blk
    emitHeapUnlock locked
    label lbl_ret
    retVoid
    pure (#[(obj, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildDel (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let lbl_ret ← freshLbl
    brCmpImm .eq obj 0 lbl_ret
    brTestImm obj 1 false lbl_ret
    let tag ← load .u8 obj 7
    brCmpImm .eq tag tagTask.toNat lbl_ret
    brCmpImm .eq tag tagHandle.toNat lbl_ret
    callVoid rt.free #[obj]
    label lbl_ret
    retVoid
    pure (#[(obj, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildAllocHandle (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let fd ← allocI64
    let closeable ← allocI64
    let c24 ← cI64 24
    let h ← call rt.alloc #[c24]
    store .u32 h 0 closeable
    storeImm .u16 h 4 24
    storeImm .u8 h 6 0
    storeImm .u8 h 7 tagHandle.toNat
    store .i64 h 8 fd
    store .i64 h 16 closeable
    ret h
    pure (#[(fd, .i64), (closeable, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildInc : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let n ← allocI64
    let lbl_ret ← freshLbl
    brCmpImm .eq obj 0 lbl_ret
    brTestImm obj 1 false lbl_ret
    let rc ← load .u32 obj 0
    brCmpImm .eq rc 0 lbl_ret
    let mt_addr ← leaBss bssMtFlag
    let mt ← load .i64 mt_addr 0
    let lbl_mt ← freshLbl
    brCmpImm .ne mt 0 lbl_mt
    let rc2 ← ibin .add rc n
    store .u32 obj 0 rc2
    retVoid
    label lbl_mt
    let d2 ← allocI64
    mov d2 n
    emit (.atomicAdd { base := obj, index := VReg.none, disp := I32.ofInt 0, scale := 1 } d2)
    label lbl_ret
    retVoid
    pure (#[(obj, .i64), (n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def emitDecFields (rt : RtIds) (obj : VReg) (count : VReg) (disp : Int) (mt : VReg) : BldM Unit := do
  let c1 ← cI64 1
  let i ← cI64 0
  let lbl_loop ← freshLbl
  let lbl_done ← freshLbl
  label lbl_loop
  brCmp .uge i count lbl_done
  let child ← loadIdx .i64 obj i 8 disp
  let lNext ← freshLbl
  let lCall ← freshLbl
  brTestImm child 1 false lNext
  brCmpImm .eq child 0 lNext
  brCmpImm .ne mt 0 lCall
  let rc ← load .u32 child 0
  brCmpImm .eq rc 0 lNext
  brCmpImm .ule rc 1 lCall
  let rc2 ← ibinImm .sub rc 1
  store .u32 child 0 rc2
  jmp lNext
  label lCall
  callVoid rt.dec #[child, c1]
  label lNext
  let inxt ← ibinImm .add i 1
  mov i inxt
  jmp lbl_loop
  label lbl_done

def buildDec (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let n ← allocI64
    let lbl_top ← freshLbl
    let lbl_ret ← freshLbl
    label lbl_top
    brCmpImm .eq obj 0 lbl_ret
    brTestImm obj 1 false lbl_ret
    let tag ← load .u8 obj 7
    let rc ← load .u32 obj 0
    brCmpImm .eq rc 0 lbl_ret
    let mt_addr ← leaBss bssMtFlag
    let mt ← load .i64 mt_addr 0
    let lbl_free ← freshLbl
    let lbl_mt_dec ← freshLbl
    brCmpImm .ne mt 0 lbl_mt_dec
    brCmp .ule rc n lbl_free
    let rc2 ← ibin .sub rc n
    store .u32 obj 0 rc2
    retVoid
    label lbl_mt_dec
    let z1 ← cI64 0
    let neg_n2 ← ibin .sub z1 n
    let old_w ← allocI64
    mov old_w neg_n2
    emit (.atomicAdd { base := obj, index := VReg.none, disp := I32.ofInt 0, scale := 1 } old_w)
    let m32 ← cI64 0xffffffff
    let old_rc2 ← ibin .and old_w m32
    brCmp .ugt old_rc2 n lbl_ret
    label lbl_free
    let lbl_not_ctor ← freshLbl
    brCmpImm .ugt tag 243 lbl_not_ctor
    let nobjs ← load .u8 obj 6
    let lbl_ctor_has ← freshLbl
    brCmpImm .ne nobjs 0 lbl_ctor_has
    tailCall rt.free #[obj]
    label lbl_ctor_has
    let lastIdx ← ibinImm .sub nobjs 1
    emitDecFields rt obj lastIdx 8 mt
    let lastChild ← loadIdx .i64 obj lastIdx 8 8
    callVoid rt.free #[obj]
    mov obj lastChild
    let c1_tail ← cI64 1
    mov n c1_tail
    jmp lbl_top
    label lbl_not_ctor
    let lbl_not_clo ← freshLbl
    brCmpImm .ne tag tagClosure.toNat lbl_not_clo
    let nf ← load .u16 obj 4
    emitDecFields rt obj nf 16 mt
    tailCall rt.free #[obj]
    label lbl_not_clo
    let lbl_not_arr ← freshLbl
    brCmpImm .ne tag tagArray.toNat lbl_not_arr
    let asz ← load .i64 obj 8
    emitDecFields rt obj asz 24 mt
    tailCall rt.free #[obj]
    label lbl_not_arr
    let lbl_not_ref ← freshLbl
    brCmpImm .ne tag tagRef.toNat lbl_not_ref
    let rv ← load .i64 obj 8
    let c1r ← cI64 1
    callVoid rt.dec #[rv, c1r]
    callVoid rt.free #[obj]
    retVoid
    label lbl_not_ref
    let lbl_not_task ← freshLbl
    brCmpImm .ne tag tagTask.toNat lbl_not_task
    let done ← allocI64
    emit (.atomicLoad done { base := obj, index := VReg.none, disp := I32.ofInt 8, scale := 1 })
    brCmpImm .eq done 0 lbl_ret
    let stk ← load .i64 obj 32
    let lbl_nostk ← freshLbl
    brCmpImm .eq stk 0 lbl_nostk
    let ctid ← ibinImm .add stk (taskStackBytes - 8)
    let lbl_wait ← freshLbl
    let lbl_exited ← freshLbl
    label lbl_wait
    let tidv ← allocI64
    emit (.atomicLoad tidv { base := ctid, index := VReg.none, disp := I32.ofInt 0, scale := 1 })
    brCmpImm .eq tidv 0 lbl_exited
    let zw ← cI64 0
    let _ ← syscall 202 #[ctid, zw, tidv, zw, zw, zw]
    jmp lbl_wait
    label lbl_exited
    let stk_len ← cI64 taskStackBytes
    emit (.munmap stk stk_len)
    label lbl_nostk
    let res ← load .i64 obj 16
    let c1t ← cI64 1
    callVoid rt.dec #[res, c1t]
    callVoid rt.free #[obj]
    retVoid
    label lbl_not_task
    let lbl_not_handle ← freshLbl
    brCmpImm .ne tag tagHandle.toNat lbl_not_handle
    let fd ← load .i64 obj 8
    let lbl_hfree ← freshLbl
    brCmpImm .lt fd 3 lbl_hfree
    let _ ← syscall 3 #[fd]
    label lbl_hfree
    tailCall rt.free #[obj]
    label lbl_not_handle
    let lbl_plain ← freshLbl
    brCmpImm .eq tag tagString.toNat lbl_plain
    brCmpImm .eq tag tagSArray.toNat lbl_plain
    brCmpImm .ne tag tagBigInt.toNat lbl_ret
    label lbl_plain
    callVoid rt.free #[obj]
    label lbl_ret
    retVoid
    pure (#[(obj, .i64), (n, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildMemoSet (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let v ← allocI64
    let slot ← allocI64
    callVoid rt.markPersistent #[v]
    store .i64 slot 0 v
    ret v
    pure (#[(v, .i64), (slot, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildMarkPersistent (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let lbl_ret ← freshLbl
    brCmpImm .eq obj 0 lbl_ret
    brTestImm obj 1 false lbl_ret
    let rc ← load .u32 obj 0
    brCmpImm .eq rc 0 lbl_ret
    storeImm .u32 obj 0 0
    let tag ← load .u8 obj 7
    let lbl_not_ctor ← freshLbl
    brCmpImm .ugt tag 243 lbl_not_ctor
    let nobjs ← load .u8 obj 6
    let i ← cI64 0
    let lbl_cloop ← freshLbl
    label lbl_cloop
    brCmp .uge i nobjs lbl_ret
    let ch ← loadIdx .i64 obj i 8 8
    callVoid rt.markPersistent #[ch]
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_cloop
    label lbl_not_ctor
    let lbl_not_clo ← freshLbl
    brCmpImm .ne tag tagClosure.toNat lbl_not_clo
    let nf ← load .u16 obj 4
    let ci ← cI64 0
    let lbl_floop ← freshLbl
    label lbl_floop
    brCmp .uge ci nf lbl_ret
    let ch ← loadIdx .i64 obj ci 8 16
    callVoid rt.markPersistent #[ch]
    let cinxt ← ibinImm .add ci 1
    mov ci cinxt
    jmp lbl_floop
    label lbl_not_clo
    brCmpImm .ne tag tagArray.toNat lbl_ret
    let asz ← load .i64 obj 8
    let ai ← cI64 0
    let lbl_aloop ← freshLbl
    label lbl_aloop
    brCmp .uge ai asz lbl_ret
    let ch ← loadIdx .i64 obj ai 8 24
    callVoid rt.markPersistent #[ch]
    let ainxt ← ibinImm .add ai 1
    mov ai ainxt
    jmp lbl_aloop
    label lbl_ret
    retVoid
    pure (#[(obj, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .unit, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildIsShared : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let lbl_shared ← freshLbl
    brCmpImm .eq obj 0 lbl_shared
    brTestImm obj 1 false lbl_shared
    let rc ← load .u32 obj 0
    brCmpImm .ne rc 1 lbl_shared
    let z ← cI64 0
    ret z
    label lbl_shared
    let one ← cI64 1
    ret one
    pure (#[(obj, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildReset (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let obj ← allocI64
    let nobjs ← allocI64
    let shared ← call rt.isShared #[obj]
    let lbl_shared ← freshLbl
    brCmpImm .ne shared 0 lbl_shared
    let i ← cI64 0
    let c1 ← cI64 1
    let lbl_loop ← freshLbl
    let lbl_done ← freshLbl
    label lbl_loop
    brCmp .uge i nobjs lbl_done
    let ch ← loadIdx .i64 obj i 8 8
    callVoid rt.dec #[ch, c1]
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lbl_loop
    label lbl_done
    ret obj
    label lbl_shared
    let c1b ← cI64 1
    callVoid rt.dec #[obj, c1b]
    let z ← cI64 0
    ret z
    pure (#[(obj, .i64), (nobjs, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildAllocCtor (rt : RtIds) : IrFunc :=
  let (ps, b) := (do
    let tag ← allocI64
    let nobjs ← allocI64
    let total_bytes ← allocI64
    let al_tmp ← ibinImm .add total_bytes 15
    let al_sz ← ibinImm .and al_tmp (-16)
    let ptr ← call rt.alloc #[al_sz]
    storeImm .u32 ptr 0 1
    store .u16 ptr 4 al_sz
    store .u8 ptr 6 nobjs
    store .u8 ptr 7 tag
    ret ptr
    pure (#[(tag, .i64), (nobjs, .i64), (total_bytes, .i64)] : Array (VReg × Ty))).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys, insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

def buildApplyN (rt : RtIds) (n : Nat) (papArities : Array Nat) : IrFunc :=
  let arities := Id.run do
    let mut a : Array Nat := papArities
    for k in [1:9] do
      if !a.contains k then a := a.push k
    a := arrStableSort a (· < ·)
    let mut dedup : Array Nat := #[]
    for i in [0:a.size] do
      let v := arrGetD a i 0
      if dedup.size == 0 || arrGetD dedup (dedup.size - 1) 0 != v then
        dedup := dedup.push v
    return dedup
  let maxArity := arities.foldl Nat.max (Nat.max 8 n)
  let (ps, b) := (do
    let clo ← allocI64
    let mut newArgs : Array VReg := Array.mkEmpty n
    let mut params : Array (VReg × Ty) := #[(clo, .i64)]
    for _ in [0:n] do
      let a ← allocI64
      newArgs := newArgs.push a
      params := params.push (a, .i64)
    let bufOff ← allocStack (maxArity * 8).toUInt32
    let bufPtr ← stackAddr bufOff
    let arity ← load .u8 clo 6
    let nf ← load .u16 clo 4
    let fnPtr ← load .i64 clo 8
    let total ← ibinImm .add nf n
    let lblUnder ← freshLbl
    let lblOver ← freshLbl
    brCmp .ult total arity lblUnder
    brCmp .ugt total arity lblOver
    let shared ← call rt.isShared #[clo]
    let i ← cI64 0
    let lblCp ← freshLbl
    let lblCpDone ← freshLbl
    label lblCp
    brCmp .uge i nf lblCpDone
    let fv ← loadIdx .i64 clo i 8 16
    let lblNoInc ← freshLbl
    brCmpImm .eq shared 0 lblNoInc
    emitIncInline rt fv 1
    label lblNoInc
    storeIdx .i64 bufPtr i 8 0 fv
    let inxt ← ibinImm .add i 1
    mov i inxt
    jmp lblCp
    label lblCpDone
    for k in [0:newArgs.size] do
      let a := arrGetD newArgs k VReg.none
      storeIdx .i64 bufPtr nf 8 (k * 8) a
    let lblFreeShared ← freshLbl
    let lblDispatch ← freshLbl
    brCmpImm .ne shared 0 lblFreeShared
    callVoid rt.free #[clo]
    jmp lblDispatch
    label lblFreeShared
    let c1 ← cI64 1
    callVoid rt.dec #[clo, c1]
    label lblDispatch
    for idx in [0:arities.size] do
      let aCnt := arrGetD arities idx 0
      if aCnt ≥ n then
        let lblNext ← freshLbl
        brCmpImm .ne arity aCnt lblNext
        let mut callV : Array VReg := Array.mkEmpty aCnt
        for j in [0:aCnt] do
          callV := callV.push (← load .i64 bufPtr (j * 8))
        let res ← indirectCall fnPtr callV
        ret res
        label lblNext
    let bad ← cI64 1
    ret bad
    label lblUnder
    let b16 ← cI64 16
    let bytes ← lea b16 total 8 0
    let c2 ← call rt.alloc #[bytes]
    storeImm .u32 c2 0 1
    store .u16 c2 4 total
    store .u8 c2 6 arity
    storeImm .u8 c2 7 tagClosure.toNat
    store .i64 c2 8 fnPtr
    let sharedU ← call rt.isShared #[clo]
    let iu ← cI64 0
    let lblUcp ← freshLbl
    let lblUdone ← freshLbl
    label lblUcp
    brCmp .uge iu nf lblUdone
    let fv ← loadIdx .i64 clo iu 8 16
    let lblUnoinc ← freshLbl
    brCmpImm .eq sharedU 0 lblUnoinc
    emitIncInline rt fv 1
    label lblUnoinc
    storeIdx .i64 c2 iu 8 16 fv
    let iunxt ← ibinImm .add iu 1
    mov iu iunxt
    jmp lblUcp
    label lblUdone
    for k in [0:newArgs.size] do
      let a := arrGetD newArgs k VReg.none
      storeIdx .i64 c2 nf 8 (16 + k * 8) a
    let lblUret ← freshLbl
    let lblUfree ← freshLbl
    brCmpImm .eq sharedU 0 lblUfree
    let c1u ← cI64 1
    callVoid rt.dec #[clo, c1u]
    jmp lblUret
    label lblUfree
    callVoid rt.free #[clo]
    label lblUret
    ret c2
    label lblOver
    if n == 1 then
      let z ← cI64 1
      ret z
    else
      let mut cur := clo
      for k in [0:newArgs.size] do
        let a := arrGetD newArgs k VReg.none
        cur ← call (arrGetD rt.apply 0 0) #[cur, a]
      ret cur
    pure params).run {}
  { params := ps, retTy := .i64, vregClasses := b.vregClasses, vregTys := b.vregTys,
    insts := b.insts, loopDepths := b.loopDepths, callArgs := b.callArgs, stackBytes := b.stackBytes }

end Martel.LeanIr
