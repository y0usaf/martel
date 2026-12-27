import Martel.Builder

namespace Martel.LeanIr

open Martel.Ir Bld

def unitBytes : Nat := 1024
def smallMax : Nat := 512
def spanMax : Nat := 65520
def smallClasses : Nat := 32
def classes : Nat := 97
def largeCache : Int := 2048 * 1024
def unitFree : Int := 4
def unitBlocks : Int := 6
def unitChunk : Int := 8
def chunkWords : Nat := 64
def chunkBytes : Nat := chunkWords * 64 * unitBytes
def chunkUsed : Int := 64
def chunkTouched : Int := 576
def chunkHead : Nat := 3
def sweepLeast : Nat := 256
def sweepShift : Nat := 2
def hugeLeast : Nat := 12288
def restLeast : Int := 16
def restAfter : Int := 20

def emitUnitOf (obj : VReg) : BldM VReg := ibinImm .and obj (-unitBytes : Int)

def emitSpanBits (units bit : VReg) : BldM VReg := do
  let width ← cI64 64
  let spare ← ibin .sub width units
  let all ← cI64 (-1)
  let ones ← ibin .ushr all spare
  ibin .shl ones bit

def emitPlace (chunk word bit : VReg) : BldM VReg := do
  let row ← ibinImm .shl word 6
  let place ← ibin .add row bit
  let off ← ibinImm .shl place 10
  ibin .add chunk off

def emitNewChunk (last : VReg) : BldM VReg := do
  let chunk ← allocI64
  let bytes ← cI64 chunkBytes
  emit (.mmapAnon chunk bytes)
  let usedAt ← leaBss bssUnitsUsed
  let used ← load .i64 usedAt 0
  let lPlain ← freshLbl
  brCmpImm .ult used hugeLeast lPlain
  let huge ← cI64 14
  let _ ← syscall 28 #[chunk, bytes, huge]
  label lPlain
  let lEnd ← freshLbl
  let lEnded ← freshLbl
  label lEnd
  let after ← load .i64 last 0
  brCmpImm .eq after 0 lEnded
  mov last after
  jmp lEnd
  label lEnded
  store .i64 last 0 chunk
  storeImm .i64 chunk chunkUsed chunkHead
  storeImm .i64 chunk chunkTouched chunkHead
  pure chunk

def buildTakeUnits (rt : RtIds) : IrFunc := mkFn .i64 do
    let units ← allocI64
    let search ← leaBss bssSearch
    let leftAt ← leaBss bssUnitsLeft
    let bits ← allocI64
    let k ← allocI64
    let lSearch ← freshLbl
    let lChunk ← freshLbl
    let lWord ← freshLbl
    let lShrink ← freshLbl
    let lShrunk ← freshLbl
    let lNextWord ← freshLbl
    let lFound ← freshLbl
    label lSearch
    let chunk ← load .i64 search 0
    let word ← load .i64 search 8
    let last ← leaBss bssChunks
    let full ← cI64 1
    label lChunk
    let lSome ← freshLbl
    brCmpImm .ne chunk 0 lSome
    let fresh ← emitNewChunk last
    mov chunk fresh
    label lSome
    label lWord
    let taken ← loadIdx .i64 chunk word 8 chunkUsed
    let free ← ibinImm .xor taken (-1)
    brCmpImm .eq free 0 lNextWord
    let lKnown ← freshLbl
    brCmpImm .eq full 0 lKnown
    store .i64 search 0 chunk
    store .i64 search 8 word
    let no ← cI64 0
    mov full no
    label lKnown
    mov bits free
    mov k units
    label lShrink
    brCmpImm .ule k 1 lShrunk
    let half ← ibinImm .ushr k 1
    let moved ← ibin .ushr bits half
    let both ← ibin .and bits moved
    mov bits both
    let rest ← ibin .sub k half
    mov k rest
    jmp lShrink
    label lShrunk
    brCmpImm .ne bits 0 lFound
    label lNextWord
    let word1 ← ibinImm .add word 1
    mov word word1
    brCmpImm .ult word chunkWords lWord
    let first ← cI64 0
    mov word first
    mov last chunk
    let next ← load .i64 chunk 0
    mov chunk next
    jmp lChunk
    label lFound
    let bit ← un .tzcnt bits
    let span ← emitSpanBits units bit
    let left ← load .i64 leftAt 0
    let touched ← loadIdx .i64 chunk word 8 chunkTouched
    let known ← ibin .and touched span
    let lTake ← freshLbl
    brCmp .eq known span lTake
    brCmpImm .gt left 0 lTake
    callVoid rt.sweep #[]
    jmp lSearch
    label lTake
    let touched1 ← ibin .or touched span
    storeIdx .i64 chunk word 8 chunkTouched touched1
    let used ← loadIdx .i64 chunk word 8 chunkUsed
    let used1 ← ibin .or used span
    storeIdx .i64 chunk word 8 chunkUsed used1
    let less ← ibin .sub left units
    store .i64 leftAt 0 less
    for count in [bssUnitsNew, bssUnitsUsed] do
      let countAt ← leaBss count
      let old ← load .i64 countAt 0
      let more ← ibin .add old units
      store .i64 countAt 0 more
    let unit ← emitPlace chunk word bit
    store .i64 unit unitChunk chunk
    ret unit
    pure #[(units, .i64)]

def buildSweep : IrFunc := mkFn .unit do
    let usedAt ← leaBss bssUnitsUsed
    let lists ← leaBss bssFreelist
    let zero ← cI64 0
    let cls ← cI64 1
    let p ← allocI64
    let link ← allocI64
    let lClass ← freshLbl
    let lCount ← freshLbl
    let lPick ← freshLbl
    let lKeep ← freshLbl
    let lDrop ← freshLbl
    let lNext ← freshLbl
    label lClass
    let list ← lea lists cls 8 0
    let start ← load .i64 list 0
    brCmpImm .eq start 0 lNext
    let units ← ibinImm .sub cls smallClasses
    let lUnits ← freshLbl
    brCmpImm .gt units 0 lUnits
    let one ← cI64 1
    mov units one
    label lUnits
    mov p start
    label lCount
    let unit ← emitUnitOf p
    let n ← load .u16 unit unitFree
    let n1 ← ibinImm .add n 1
    store .u16 unit unitFree n1
    let q ← load .i64 p 8
    mov p q
    brCmpImm .ne p 0 lCount
    mov p start
    mov link list
    label lPick
    let unit ← emitUnitOf p
    let q ← load .i64 p 8
    let n ← load .u16 unit unitFree
    brCmpImm .eq n 0 lKeep
    brCmpImm .eq n 0xffff lDrop
    storeImm .u16 unit unitFree 0
    let blocks ← load .u16 unit unitBlocks
    brCmp .ne n blocks lKeep
    storeImm .u16 unit unitFree 0xffff
    let chunk ← load .i64 unit unitChunk
    let off ← ibin .sub unit chunk
    let place ← ibinImm .ushr off 10
    let word ← ibinImm .ushr place 6
    let bit ← ibinImm .and place 63
    let span ← emitSpanBits units bit
    let old ← loadIdx .i64 chunk word 8 chunkUsed
    let left ← ibin .sub old span
    storeIdx .i64 chunk word 8 chunkUsed left
    let used ← load .i64 usedAt 0
    let fewer ← ibin .sub used units
    store .i64 usedAt 0 fewer
    jmp lDrop
    label lKeep
    store .i64 link 0 p
    let tail ← ibinImm .add p 8
    mov link tail
    label lDrop
    mov p q
    brCmpImm .ne p 0 lPick
    store .i64 link 0 zero
    label lNext
    let cls1 ← ibinImm .add cls 1
    mov cls cls1
    brCmpImm .ult cls classes lClass
    let chunks ← leaBss bssChunks
    let first ← load .i64 chunks 0
    let search ← leaBss bssSearch
    store .i64 search 0 first
    store .i64 search 8 zero
    let used ← load .i64 usedAt 0
    let left ← ibinImm .ushr used sweepShift
    let lLeft ← freshLbl
    brCmpImm .uge left sweepLeast lLeft
    let least ← cI64 sweepLeast
    mov left least
    label lLeft
    let leftAt ← leaBss bssUnitsLeft
    store .i64 leftAt 0 left
    retVoid
    pure #[]

def emitWholePages (bits : VReg) (op : IBinOp) : BldM VReg := do
  let one ← ibinImm .ushr bits 1
  let two ← ibin op bits one
  let next ← ibinImm .ushr two 2
  let four ← ibin op two next
  let firsts ← cU64 0x1111111111111111
  let pages ← ibin .and four firsts
  let pair ← ibinImm .shl pages 1
  let pairs ← ibin .or pages pair
  let rest ← ibinImm .shl pairs 2
  ibin .or pairs rest

def emitSpare (used touched : VReg) : BldM VReg := do
  let unused ← ibinImm .xor used (-1)
  let empty ← emitWholePages unused .and
  let resident ← emitWholePages touched .or
  ibin .and empty resident

def buildGiveBack (rt : RtIds) : IrFunc := mkFn .unit do
    let locked ← emitHeapLock
    callVoid rt.sweep #[]
    let zero ← cI64 0
    let newAt ← leaBss bssUnitsNew
    store .i64 newAt 0 zero
    let cache ← leaBss bssFreelist
    let large ← load .i64 cache 0
    store .i64 cache 0 zero
    let chunks ← leaBss bssChunks
    let chunk ← load .i64 chunks 0
    let advice ← cI64 4
    let lChunk ← freshLbl
    let lWord ← freshLbl
    let lRun ← freshLbl
    let lNextWord ← freshLbl
    let lDone ← freshLbl
    label lChunk
    brCmpImm .eq chunk 0 lDone
    let word ← cI64 0
    label lWord
    let used ← loadIdx .i64 chunk word 8 chunkUsed
    let touched ← loadIdx .i64 chunk word 8 chunkTouched
    let give ← emitSpare used touched
    let kept ← ibinImm .xor give (-1)
    let touched1 ← ibin .and touched kept
    storeIdx .i64 chunk word 8 chunkTouched touched1
    label lRun
    brCmpImm .eq give 0 lNextWord
    let bit ← un .tzcnt give
    let one ← cI64 1
    let low ← ibin .shl one bit
    let carried ← ibin .add give low
    let end_ ← cI64 64
    let lEnd ← freshLbl
    brCmpImm .eq carried 0 lEnd
    let stop ← un .tzcnt carried
    mov end_ stop
    label lEnd
    let start ← emitPlace chunk word bit
    let run ← ibin .sub end_ bit
    let bytes ← ibinImm .shl run 10
    let _ ← syscall 28 #[start, bytes, advice]
    let rest ← ibin .and give carried
    mov give rest
    jmp lRun
    label lNextWord
    let word1 ← ibinImm .add word 1
    mov word word1
    brCmpImm .ult word chunkWords lWord
    let nextChunk ← load .i64 chunk 0
    mov chunk nextChunk
    jmp lChunk
    label lDone
    emitHeapUnlock locked
    let lLarge ← freshLbl
    let lRet ← freshLbl
    label lLarge
    brCmpImm .eq large 0 lRet
    let after ← load .i64 large 24
    let bytes ← load .i64 large 8
    emit (.munmap large bytes)
    mov large after
    jmp lLarge
    label lRet
    retVoid
    pure #[]

def buildWait (rt : RtIds) : IrFunc := mkFn .i64 do
    let fds ← allocI64
    let count ← allocI64
    let ms ← allocI64
    let lWait ← freshLbl
    let newAt ← leaBss bssUnitsNew
    let new ← load .i64 newAt 0
    brCmpImm .ult new restLeast lWait
    brCmpImm .ule ms restAfter lWait
    let short ← cI64 restAfter
    let got ← syscall 7 #[fds, count, short]
    let lQuiet ← freshLbl
    brCmpImm .eq got 0 lQuiet
    ret got
    label lQuiet
    callVoid rt.giveBack #[]
    let sign ← ibinImm .and ms 0x80000000
    brCmpImm .ne sign 0 lWait
    let less ← ibinImm .sub ms restAfter
    mov ms less
    label lWait
    let r ← syscall 7 #[fds, count, ms]
    ret r
    pure #[(fds, .i64), (count, .i64), (ms, .i64)]

def buildAlloc (rt : RtIds) : IrFunc := mkFn .i64 do
    let raw ← allocI64
    let up ← ibinImm .add raw 15
    let sz ← ibinImm .and up (-16)
    let lSized ← freshLbl
    brCmpImm .uge sz 16 lSized
    let c16 ← cI64 16
    mov sz c16
    label lSized
    let lLarge ← freshLbl
    brCmpImm .ugt sz spanMax lLarge
    let cls ← ibinImm .ushr sz 4
    let units ← cI64 1
    let lHave ← freshLbl
    brCmpImm .ule sz smallMax lHave
    let whole ← ibinImm .add sz (16 + unitBytes - 1)
    let span ← ibinImm .ushr whole 10
    mov units span
    let wide ← ibinImm .add span smallClasses
    mov cls wide
    label lHave
    let locked ← emitHeapLock
    let lists ← leaBss bssFreelist
    let obj ← loadIdx .i64 lists cls 8 0
    let lEmpty ← freshLbl
    let lOut ← freshLbl
    brCmpImm .eq obj 0 lEmpty
    let next ← load .i64 obj 8
    storeIdx .i64 lists cls 8 0 next
    jmp lOut
    label lEmpty
    let unit ← call rt.takeUnits #[units]
    store .i64 unit 0 cls
    let first ← ibinImm .add unit 16
    mov obj first
    let blocks ← cI64 1
    let end_ ← ibinImm .add unit unitBytes
    let link ← lea lists cls 8 0
    let p ← ibin .add first sz
    let lThread ← freshLbl
    let lLast ← freshLbl
    label lThread
    let q ← ibin .add p sz
    brCmp .ugt q end_ lLast
    store .i64 link 0 p
    let tail ← ibinImm .add p 8
    mov link tail
    mov p q
    let blocks1 ← ibinImm .add blocks 1
    mov blocks blocks1
    jmp lThread
    label lLast
    storeImm .i64 link 0 0
    store .u16 unit unitBlocks blocks
    label lOut
    emitHeapUnlock locked
    ret obj
    label lLarge
    let wide ← ibinImm .add sz (16 + 4095)
    let bytes ← ibinImm .and wide (-4096)
    let locked ← emitHeapLock
    let link ← allocI64
    let cache ← leaBss bssFreelist
    mov link cache
    let best ← cI64 0
    let quarter ← ibinImm .ushr bytes 2
    let bestLen ← ibin .add bytes quarter
    let lScan ← freshLbl
    let lNext ← freshLbl
    let lScanned ← freshLbl
    let lMiss ← freshLbl
    label lScan
    let cur ← load .i64 link 0
    brCmpImm .eq cur 0 lScanned
    let len ← load .i64 cur 8
    brCmp .ult len bytes lNext
    brCmp .ugt len bestLen lNext
    mov best link
    mov bestLen len
    label lNext
    let after ← ibinImm .add cur 24
    mov link after
    jmp lScan
    label lScanned
    brCmpImm .eq best 0 lMiss
    let hit ← load .i64 best 0
    let after ← load .i64 hit 24
    store .i64 best 0 after
    emitHeapUnlock locked
    let obj ← ibinImm .add hit 16
    ret obj
    label lMiss
    emitHeapUnlock locked
    let base ← allocI64
    emit (.mmapAnon base bytes)
    store .i64 base 8 bytes
    let obj ← ibinImm .add base 16
    ret obj
    pure #[(raw, .i64)]

def emitPutBack (obj cls : VReg) : BldM Unit := do
  storeImm .u32 obj 0 0
  let lists ← leaBss bssFreelist
  let head ← loadIdx .i64 lists cls 8 0
  store .i64 obj 8 head
  storeIdx .i64 lists cls 8 0 obj

def buildFree : IrFunc := mkFn .unit do
    let obj ← allocI64
    let lRet ← freshLbl
    brCmpImm .eq obj 0 lRet
    brTestImm obj 15 false lRet
    let page ← emitUnitOf obj
    let cls ← load .u32 page 0
    let lLarge ← freshLbl
    brCmpImm .eq cls 0 lLarge
    let locked ← emitHeapLock
    emitPutBack obj cls
    emitHeapUnlock locked
    retVoid
    label lLarge
    let len ← load .i64 page 8
    let lUnmap ← freshLbl
    brCmpImm .ugt len largeCache lUnmap
    let locked ← emitHeapLock
    let cache ← leaBss bssFreelist
    let head ← load .i64 cache 0
    store .i64 page 24 head
    store .i64 cache 0 page
    let total ← allocI64
    mov total len
    let link ← allocI64
    let after ← ibinImm .add page 24
    mov link after
    let victim ← cI64 0
    let lWalk ← freshLbl
    let lCut ← freshLbl
    let lWalked ← freshLbl
    label lWalk
    let cur ← load .i64 link 0
    brCmpImm .eq cur 0 lWalked
    let curLen ← load .i64 cur 8
    let more ← ibin .add total curLen
    mov total more
    brCmpImm .ugt total largeCache lCut
    let after ← ibinImm .add cur 24
    mov link after
    jmp lWalk
    label lCut
    mov victim cur
    storeImm .i64 link 0 0
    label lWalked
    emitHeapUnlock locked
    let lDrop ← freshLbl
    label lDrop
    brCmpImm .eq victim 0 lRet
    let next ← load .i64 victim 24
    let bytes ← load .i64 victim 8
    emit (.munmap victim bytes)
    mov victim next
    jmp lDrop
    label lUnmap
    emit (.munmap page len)
    label lRet
    retVoid
    pure #[(obj, .i64)]

def buildDel (rt : RtIds) : IrFunc := mkFn .unit do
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
    pure #[(obj, .i64)]

def buildAllocHandle (rt : RtIds) : IrFunc := mkFn .i64 do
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
    pure #[(fd, .i64), (closeable, .i64)]

def buildInc : IrFunc := mkFn .unit do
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
    pure #[(obj, .i64), (n, .i64)]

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

def emitFreeUnshared (rt : RtIds) (obj mt : VReg) : BldM Unit := do
  let lSlow ← freshLbl
  let lDone ← freshLbl
  brCmpImm .ne mt 0 lSlow
  let page ← emitUnitOf obj
  let cls ← load .u32 page 0
  brCmpImm .eq cls 0 lSlow
  emitPutBack obj cls
  jmp lDone
  label lSlow
  callVoid rt.free #[obj]
  label lDone

def buildDec (rt : RtIds) : IrFunc := mkFn .unit do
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
    emitFreeUnshared rt obj mt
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
    pure #[(obj, .i64), (n, .i64)]

def buildMemoSet (rt : RtIds) : IrFunc := mkFn .i64 do
    let v ← allocI64
    let slot ← allocI64
    callVoid rt.markPersistent #[v]
    store .i64 slot 0 v
    ret v
    pure #[(v, .i64), (slot, .i64)]

def buildMarkPersistent (rt : RtIds) : IrFunc := mkFn .unit do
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
    pure #[(obj, .i64)]

def buildIsShared : IrFunc := mkFn .i64 do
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
    pure #[(obj, .i64)]

def buildReset (rt : RtIds) : IrFunc := mkFn .i64 do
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
    pure #[(obj, .i64), (nobjs, .i64)]

def buildAllocCtor (rt : RtIds) : IrFunc := mkFn .i64 do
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
    pure #[(tag, .i64), (nobjs, .i64), (total_bytes, .i64)]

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
  mkFn .i64 do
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
    pure params

end Martel.LeanIr
