import Martel.Compat
import Martel.Bits

namespace Martel.Ir

inductive ElemTy where
  | i64
  | f32
  | f64
  | u8
  deriving BEq, Inhabited, Repr

def ElemTy.size : ElemTy → Int
  | .i64 | .f64 => 8
  | .f32 => 4
  | .u8 => 1

inductive RegClass where
  | gpr
  | vec
  | mask
  deriving BEq, Inhabited, Repr

inductive Ty where
  | i64
  | f32
  | f64
  | u8
  | bool
  | unit
  | ptr (e : ElemTy)
  | mutPtr (e : ElemTy)
  | v16f32
  | v16i32
  | v64u8
  | k64
  deriving BEq, Inhabited, Repr

def Ty.regClass : Ty → RegClass
  | .f32 | .f64 | .v16f32 | .v16i32 | .v64u8 => .vec
  | .k64 => .mask
  | _ => .gpr

def Ty.elemTy? : Ty → Option ElemTy
  | .ptr e | .mutPtr e => some e
  | _ => none

def Ty.isPtr (t : Ty) : Bool := t.elemTy?.isSome

structure VReg where
  id : UInt32
  deriving Hashable, Inhabited, Repr

instance : BEq VReg := ⟨fun a b => a.id == b.id⟩

@[inline] def VReg.none : VReg := ⟨0xFFFFFFFF⟩

@[inline] def VReg.isNone (v : VReg) : Bool := v.id == 0xFFFFFFFF

@[inline] def VReg.isSome (v : VReg) : Bool := v.id != 0xFFFFFFFF

@[inline] def VReg.idx (v : VReg) : Nat := v.id.toNat

abbrev FnId := UInt32

inductive CmpOp where
  | eq | ne | lt | le | gt | ge | ult | ule | ugt | uge
  deriving BEq, Inhabited, Repr

inductive IBinOp where
  | add | sub | mul | div | mod | udiv | umod | and | or | xor | shl | shr | ushr | ror32
  | fadd64 | fsub64 | fmul64 | fdiv64 | flt64
  deriving BEq, Inhabited, Repr

inductive FBinOp where
  | add | sub | mul | div | min | max
  deriving BEq, Inhabited, Repr

inductive VBitOp where
  | and | or | xor
  deriving BEq, Inhabited, Repr

inductive UnOp where
  | ineg | zeroExt32 | not32 | fsqrt32 | f32ToF64 | f64ToF32 | i64ToF32 | i64ToF64 | f32ToI64 | f64ToI64
  | vsqrt16F | vrsqrt16F | vhsum16F | vsplat16F | vsplat64U8 | kpopcnt | kToI64 | tzcnt | blsr
  | clrBit63 | vabs16F | vneg16F | popcnt64 | vcvt16I32F32 | cvtI64F64
  deriving BEq, Inhabited, Repr

inductive LoadKind where
  | i64 | f32 | f64 | u8 | u16 | u32 | u32Be | v16F | vbcst16F | vbcst32U8 | v64U8
  deriving BEq, Inhabited, Repr

inductive StoreKind where
  | i64 | f32 | f64 | u8 | u16 | u32 | u32Be | v16F | v64U8
  deriving BEq, Inhabited, Repr

structure MemAddr where
  base : VReg
  index : VReg := VReg.none
  disp : I32 := 0
  scale : UInt8 := 1
  deriving BEq, Inhabited, Repr

inductive Inst where
  | label (id : UInt32)
  | mov (dst src : VReg) (isVec : Bool)
  | constI64 (dst : VReg) (val : I64)
  | constF32 (dst : VReg) (bits : UInt32)
  | constF64 (dst : VReg) (bits : UInt64)
  | ibin (dst : VReg) (op : IBinOp) (a b : VReg)
  | ibinImm (dst : VReg) (op : IBinOp) (a : VReg) (imm : I32)
  | iaddInPlaceImm (reg : VReg) (imm : I32)
  | idivModConst (dst : VReg) (op : IBinOp) (a : VReg) (divisor : I32)
  | un (dst : VReg) (op : UnOp) (src : VReg)
  | fbin (dst : VReg) (f64 : Bool) (op : FBinOp) (a b : VReg)
  | icmp (dst : VReg) (op : CmpOp) (a b : VReg)
  | icmpImm (dst : VReg) (op : CmpOp) (a : VReg) (imm : I32)
  | fcmp (dst : VReg) (f64 : Bool) (op : CmpOp) (a b : VReg)
  | selectICmp (dst : VReg) (op : CmpOp) (a b t f : VReg)
  | selectICmpImm (dst : VReg) (op : CmpOp) (a t f : VReg) (imm : I16)
  | load (dst : VReg) (kind : LoadKind) (addr : MemAddr)
  | store (kind : StoreKind) (addr : MemAddr) (val : VReg)
  | storeImm (kind : StoreKind) (base index : VReg) (scale : UInt8) (disp imm : I32)
  | vzero (dst : VReg)
  | vbin16F (dst : VReg) (op : FBinOp) (a b : VReg)
  | vconstBits (dst : VReg) (bits : UInt32)
  | vand16F (dst a b : VReg)
  | vxor16F (dst a b : VReg)
  | vcmp16F (dst : VReg) (op : CmpOp) (a b : VReg)
  | vmask (dst merge : VReg) (op : FBinOp) (a b mask : VReg)
  | vblendM16F (dst a b mask : VReg)
  | vfnmadd231 (acc a b : VReg)
  | vmulK16F (acc src mask : VReg)
  | vsubRK16F (acc src mask : VReg)
  | vfmadd231 (acc a b : VReg)
  | vfmadd231Bcst (acc a base index : VReg) (disp : I32) (scale : UInt8)
  | vdpbusd (acc a b : VReg)
  | vcmpEq64U8 (dst a b : VReg)
  | vbit (dst : VReg) (op : VBitOp) (a b : VReg)
  | memOr8 (addr : MemAddr) (val : VReg)
  | memOr8Imm (addr : MemAddr) (imm : UInt8)
  | memOr64 (addr : MemAddr) (val : VReg)
  | prefetchT0 (addr : MemAddr)
  | jmp (target : UInt32)
  | branchZ (cond : VReg) (target : UInt32)
  | branchICmp (op : CmpOp) (a b : VReg) (target : UInt32)
  | branchICmpImm (op : CmpOp) (a : VReg) (imm : I32) (target : UInt32)
  | branchTest (a b : VReg) (zero : Bool) (target : UInt32)
  | branchTestImm (a : VReg) (imm : I32) (zero : Bool) (target : UInt32)
  | branchFCmp (f64 : Bool) (op : CmpOp) (a b : VReg) (target : UInt32)
  | clockNs (dst : VReg)
  | mmapAnon (dst bytes : VReg)
  | munmap (ptr bytes : VReg)
  | printI64 (val : VReg)
  | printF64 (val : VReg)
  | printStr (roOffset len : UInt32)
  | printHexBytes (ptr len : VReg)
  | sha256Blocks (state data nblocks : VReg)
  | memsetU8 (base start stop : VReg) (immEnd : I32) (val : UInt8)
  | leaRodata (dst : VReg) (roOffset : UInt32)
  | leaBss (dst : VReg) (bssOffset : UInt32)
  | stackAddr (dst : VReg) (off : UInt32)
  | lea (dst : VReg) (addr : MemAddr)
  | fence
  | exit (code : VReg)
  | syscall (dst num : VReg) (argStart : UInt32) (argLen : UInt8)
  | call (dst : VReg) (dstClass : RegClass) (target : FnId) (argStart : UInt32) (argLen : UInt8)
  | indirectCall (dst : VReg) (dstClass : RegClass) (func : VReg) (argStart : UInt32) (argLen : UInt8)
  | tailCall (target : FnId) (argStart : UInt32) (argLen : UInt8)
  | ret (val : Option (VReg × RegClass))
  | leaFunc (dst : VReg) (target : FnId)
  | spawnThread (dst func arg stackTop : VReg)
  | atomicLoad (dst : VReg) (addr : MemAddr)
  | atomicStore (addr : MemAddr) (val : VReg)
  | atomicAdd (addr : MemAddr) (val : VReg)
  | cpuPause
  deriving BEq, Inhabited, Repr

abbrev CallArgs := Array (VReg × RegClass)

def MemAddr.pushUses (a : MemAddr) (acc : Array VReg) : Array VReg :=
  let acc := if a.base.isSome then acc.push a.base else acc
  if a.index.isSome then acc.push a.index else acc

def MemAddr.mapRegs (f : VReg → VReg) (a : MemAddr) : MemAddr :=
  { a with base := if a.base.isSome then f a.base else a.base,
           index := if a.index.isSome then f a.index else a.index }

def pushArgs (args : CallArgs) (start : UInt32) (len : UInt8) (acc : Array VReg) : Array VReg :=
  (args.extract start.toNat (start.toNat + len.toNat)).foldl (fun a (v, _) => a.push v) acc

def mapArgs (f : VReg → VReg) (args : CallArgs) (start : UInt32) (len : UInt8) : CallArgs := Id.run do
  let mut a := args
  for k in [0:len.toNat] do
    let i := start.toNat + k
    match a[i]? with
    | some (v, c) =>
      let v' := f v
      if v' != v then a := aset a i (v', c)
    | none => pure ()
  return a

def optSome (v : VReg) (acc : Array VReg) : Array VReg := if v.isSome then acc.push v else acc

def optMap (f : VReg → VReg) (v : VReg) : VReg := if v.isSome then f v else v

def Inst.usesRw (rw : Bool) (args : CallArgs) (i : Inst) : Array VReg :=
  match i with
  | .iaddInPlaceImm reg _ => if rw then #[reg] else #[]
  | .atomicAdd addr val => let u := addr.pushUses #[]; if rw then u.push val else u
  | .atomicLoad _ addr => addr.pushUses #[]
  | .atomicStore addr val => (addr.pushUses #[]).push val
  | .spawnThread _ func arg st => #[func, arg, st]
  | .memOr8 addr val | .memOr64 addr val => (addr.pushUses #[]).push val
  | .memOr8Imm addr _ => addr.pushUses #[]
  | .mov _ v _ | .un _ _ v | .ibinImm _ _ v _ | .icmpImm _ _ v _ | .branchZ v _ | .branchICmpImm _ v _ _
  | .branchTestImm v _ _ _ | .mmapAnon _ v | .idivModConst _ _ v _ | .printI64 v | .printF64 v | .exit v
  | .ret (some (v, _)) => #[v]
  | .ibin _ _ a b | .fbin _ _ _ a b | .icmp _ _ a b | .fcmp _ _ _ a b | .vbin16F _ _ a b | .vand16F _ a b
  | .vxor16F _ a b | .vcmpEq64U8 _ a b | .vcmp16F _ _ a b | .vbit _ _ a b | .branchICmp _ a b _
  | .branchTest a b _ _ | .branchFCmp _ _ a b _ | .munmap a b | .printHexBytes a b => #[a, b]
  | .selectICmp _ _ a b t f => #[a, b, t, f]
  | .vblendM16F _ a b m => #[a, b, m]
  | .vmask _ mg _ a b m => #[mg, a, b, m]
  | .selectICmpImm _ _ a t f _ => #[a, t, f]
  | .vfmadd231 acc a b | .vfnmadd231 acc a b | .vdpbusd acc a b => if rw then #[acc, a, b] else #[a, b]
  | .vmulK16F acc s m | .vsubRK16F acc s m => if rw then #[acc, s, m] else #[s, m]
  | .load _ _ addr | .lea _ addr | .prefetchT0 addr => addr.pushUses #[]
  | .store _ addr val => (addr.pushUses #[]).push val
  | .storeImm _ base index _ _ _ => optSome index (optSome base #[])
  | .vfmadd231Bcst acc a base index _ _ =>
    optSome index (optSome base (if rw then #[acc, a] else #[a]))
  | .sha256Blocks s d n => #[s, d, n]
  | .memsetU8 base start stop _ _ => optSome stop #[base, start]
  | .call _ _ _ st len | .tailCall _ st len => pushArgs args st len #[]
  | .syscall _ num st len => pushArgs args st len #[num]
  | .indirectCall _ _ func st len => pushArgs args st len #[func]
  | _ => #[]

def Inst.uses (args : CallArgs) (i : Inst) : Array VReg := i.usesRw true args

@[inline] def MemAddr.foldUses {β : Type} (a : MemAddr) (acc : β) (f : β → VReg → β) : β :=
  let acc := if a.base.isSome then f acc a.base else acc
  if a.index.isSome then f acc a.index else acc

@[specialize] def foldArgsGo {β : Type} (args : CallArgs) (f : β → VReg → β) (i stop : Nat) (acc : β) : β :=
  if h : i < stop then
    if h2 : i < args.size then foldArgsGo args f (i + 1) stop (f acc args[i].1) else acc
  else acc
  termination_by stop - i

@[inline] def foldArgs {β : Type} (args : CallArgs) (start : UInt32) (len : UInt8) (acc : β) (f : β → VReg → β) : β :=
  foldArgsGo args f start.toNat (start.toNat + len.toNat) acc

@[inline] def optFold {β : Type} (v : VReg) (acc : β) (f : β → VReg → β) : β := if v.isSome then f acc v else acc

@[specialize] def Inst.foldUsesRw {β : Type} (rw : Bool) (args : CallArgs) (i : Inst) (acc : β) (f : β → VReg → β) : β :=
  match i with
  | .iaddInPlaceImm reg _ => if rw then f acc reg else acc
  | .atomicAdd addr val => let u := addr.foldUses acc f; if rw then f u val else u
  | .atomicLoad _ addr => addr.foldUses acc f
  | .atomicStore addr val => f (addr.foldUses acc f) val
  | .spawnThread _ func arg st => f (f (f acc func) arg) st
  | .memOr8 addr val | .memOr64 addr val => f (addr.foldUses acc f) val
  | .memOr8Imm addr _ => addr.foldUses acc f
  | .mov _ v _ | .un _ _ v | .ibinImm _ _ v _ | .icmpImm _ _ v _ | .branchZ v _ | .branchICmpImm _ v _ _
  | .branchTestImm v _ _ _ | .mmapAnon _ v | .idivModConst _ _ v _ | .printI64 v | .printF64 v | .exit v
  | .ret (some (v, _)) => f acc v
  | .ibin _ _ a b | .fbin _ _ _ a b | .icmp _ _ a b | .fcmp _ _ _ a b | .vbin16F _ _ a b | .vand16F _ a b
  | .vxor16F _ a b | .vcmpEq64U8 _ a b | .vcmp16F _ _ a b | .vbit _ _ a b | .branchICmp _ a b _
  | .branchTest a b _ _ | .branchFCmp _ _ a b _ | .munmap a b | .printHexBytes a b => f (f acc a) b
  | .selectICmp _ _ a b t e => f (f (f (f acc a) b) t) e
  | .vblendM16F _ a b m => f (f (f acc a) b) m
  | .vmask _ mg _ a b m => f (f (f (f acc mg) a) b) m
  | .selectICmpImm _ _ a t e _ => f (f (f acc a) t) e
  | .vfmadd231 acc' a b | .vfnmadd231 acc' a b | .vdpbusd acc' a b =>
    if rw then f (f (f acc acc') a) b else f (f acc a) b
  | .vmulK16F acc' s m | .vsubRK16F acc' s m => if rw then f (f (f acc acc') s) m else f (f acc s) m
  | .load _ _ addr | .lea _ addr | .prefetchT0 addr => addr.foldUses acc f
  | .store _ addr val => f (addr.foldUses acc f) val
  | .storeImm _ base index _ _ _ => optFold index (optFold base acc f) f
  | .vfmadd231Bcst acc' a base index _ _ =>
    optFold index (optFold base (if rw then f (f acc acc') a else f acc a) f) f
  | .sha256Blocks s d n => f (f (f acc s) d) n
  | .memsetU8 base start stop _ _ => optFold stop (f (f acc base) start) f
  | .call _ _ _ st len | .tailCall _ st len => foldArgs args st len acc f
  | .syscall _ num st len => foldArgs args st len (f acc num) f
  | .indirectCall _ _ func st len => foldArgs args st len (f acc func) f
  | _ => acc

def Inst.mapUses (rw : Bool) (f : VReg → VReg) (args : CallArgs) (i : Inst) : Inst × CallArgs :=
  match i with
  | .iaddInPlaceImm reg imm => (.iaddInPlaceImm (if rw then f reg else reg) imm, args)
  | .atomicAdd addr val => (.atomicAdd (addr.mapRegs f) (if rw then f val else val), args)
  | .atomicLoad d addr => (.atomicLoad d (addr.mapRegs f), args)
  | .atomicStore addr val => (.atomicStore (addr.mapRegs f) (f val), args)
  | .spawnThread d func arg st => (.spawnThread d (f func) (f arg) (f st), args)
  | .memOr8 addr val => (.memOr8 (addr.mapRegs f) (f val), args)
  | .memOr64 addr val => (.memOr64 (addr.mapRegs f) (f val), args)
  | .memOr8Imm addr imm => (.memOr8Imm (addr.mapRegs f) imm, args)
  | .mov d v isVec => (.mov d (f v) isVec, args)
  | .un d op v => (.un d op (f v), args)
  | .ibinImm d op v imm => (.ibinImm d op (f v) imm, args)
  | .icmpImm d op v imm => (.icmpImm d op (f v) imm, args)
  | .branchZ v t => (.branchZ (f v) t, args)
  | .branchICmpImm op v imm t => (.branchICmpImm op (f v) imm t, args)
  | .branchTestImm v imm z t => (.branchTestImm (f v) imm z t, args)
  | .mmapAnon d v => (.mmapAnon d (f v), args)
  | .idivModConst d op v k => (.idivModConst d op (f v) k, args)
  | .printI64 v => (.printI64 (f v), args)
  | .printF64 v => (.printF64 (f v), args)
  | .exit v => (.exit (f v), args)
  | .ret (some (v, c)) => (.ret (some (f v, c)), args)
  | .ibin d op a b => (.ibin d op (f a) (f b), args)
  | .fbin d w op a b => (.fbin d w op (f a) (f b), args)
  | .icmp d op a b => (.icmp d op (f a) (f b), args)
  | .fcmp d w op a b => (.fcmp d w op (f a) (f b), args)
  | .vbin16F d op a b => (.vbin16F d op (f a) (f b), args)
  | .vand16F d a b => (.vand16F d (f a) (f b), args)
  | .vxor16F d a b => (.vxor16F d (f a) (f b), args)
  | .vcmpEq64U8 d a b => (.vcmpEq64U8 d (f a) (f b), args)
  | .vcmp16F d op a b => (.vcmp16F d op (f a) (f b), args)
  | .vbit d op a b => (.vbit d op (f a) (f b), args)
  | .branchICmp op a b t => (.branchICmp op (f a) (f b) t, args)
  | .branchTest a b z t => (.branchTest (f a) (f b) z t, args)
  | .branchFCmp w op a b t => (.branchFCmp w op (f a) (f b) t, args)
  | .munmap a b => (.munmap (f a) (f b), args)
  | .printHexBytes a b => (.printHexBytes (f a) (f b), args)
  | .selectICmp d op a b t e => (.selectICmp d op (f a) (f b) (f t) (f e), args)
  | .vblendM16F d a b m => (.vblendM16F d (f a) (f b) (f m), args)
  | .vmask d mg op a b m => (.vmask d (f mg) op (f a) (f b) (f m), args)
  | .selectICmpImm d op a t e imm => (.selectICmpImm d op (f a) (f t) (f e) imm, args)
  | .vfmadd231 acc a b => (.vfmadd231 (if rw then f acc else acc) (f a) (f b), args)
  | .vfnmadd231 acc a b => (.vfnmadd231 (if rw then f acc else acc) (f a) (f b), args)
  | .vdpbusd acc a b => (.vdpbusd (if rw then f acc else acc) (f a) (f b), args)
  | .vmulK16F acc s m => (.vmulK16F (if rw then f acc else acc) (f s) (f m), args)
  | .vsubRK16F acc s m => (.vsubRK16F (if rw then f acc else acc) (f s) (f m), args)
  | .load d k addr => (.load d k (addr.mapRegs f), args)
  | .lea d addr => (.lea d (addr.mapRegs f), args)
  | .prefetchT0 addr => (.prefetchT0 (addr.mapRegs f), args)
  | .store k addr val => (.store k (addr.mapRegs f) (f val), args)
  | .storeImm k base index sc disp imm => (.storeImm k (optMap f base) (optMap f index) sc disp imm, args)
  | .vfmadd231Bcst acc a base index disp sc =>
    (.vfmadd231Bcst (if rw then f acc else acc) (f a) (optMap f base) (optMap f index) disp sc, args)
  | .sha256Blocks s d n => (.sha256Blocks (f s) (f d) (f n), args)
  | .memsetU8 base start stop imm v => (.memsetU8 (f base) (f start) (optMap f stop) imm v, args)
  | .call .. | .tailCall .. =>
    match i with
    | .call _ _ _ st len | .tailCall _ st len => (i, mapArgs f args st len)
    | _ => (i, args)
  | .syscall d num st len => (.syscall d (f num) st len, mapArgs f args st len)
  | .indirectCall d c func st len => (.indirectCall d c (f func) st len, mapArgs f args st len)
  | _ => (i, args)

def Inst.dstV : Inst → VReg
  | .mov d .. | .constI64 d _ | .constF32 d _ | .constF64 d _ | .ibin d .. | .ibinImm d .. | .idivModConst d ..
  | .vcmp16F d .. | .vconstBits d _ | .vand16F d .. | .vxor16F d .. | .vmask d .. | .vblendM16F d ..
  | .vbit d .. | .leaFunc d _ | .spawnThread d .. | .atomicLoad d _ | .un d .. | .fbin d .. | .icmp d ..
  | .icmpImm d .. | .fcmp d .. | .selectICmp d .. | .selectICmpImm d .. | .load d .. | .vzero d
  | .vbin16F d .. | .vcmpEq64U8 d .. | .clockNs d | .mmapAnon d _ | .leaRodata d _ | .leaBss d _
  | .stackAddr d _ | .lea d _ | .syscall d .. | .call d .. | .indirectCall d .. => d
  | _ => VReg.none

def Inst.defV : Inst → VReg
  | .iaddInPlaceImm reg _ => reg
  | .atomicAdd _ val => val
  | .vfmadd231 acc .. | .vfnmadd231 acc .. | .vfmadd231Bcst acc .. | .vdpbusd acc .. | .vmulK16F acc ..
  | .vsubRK16F acc .. => acc
  | i => i.dstV

@[inline] def Inst.dst? (i : Inst) : Option VReg :=
  let d := i.dstV
  if d.isSome then some d else none

@[inline] def Inst.def? (i : Inst) : Option VReg :=
  let d := i.defV
  if d.isSome then some d else none

def Inst.isBranch : Inst → Bool
  | .jmp _ | .branchZ _ _ | .branchICmp _ _ _ _ | .branchICmpImm _ _ _ _ | .branchTest _ _ _ _
  | .branchTestImm _ _ _ _ | .branchFCmp _ _ _ _ _ => true
  | _ => false

def Inst.branchTargetD : Inst → UInt32
  | .jmp t | .branchZ _ t | .branchICmp _ _ _ t | .branchICmpImm _ _ _ t | .branchTest _ _ _ t
  | .branchTestImm _ _ _ t | .branchFCmp _ _ _ _ t => t
  | _ => 0

@[inline] def Inst.branchTarget? (i : Inst) : Option UInt32 :=
  if i.isBranch then some i.branchTargetD else none

@[inline] def Inst.isLabel : Inst → Bool
  | .label _ => true
  | _ => false

@[inline] def Inst.isJmp : Inst → Bool
  | .jmp _ => true
  | _ => false

@[inline] def Inst.isExitLike : Inst → Bool
  | .ret _ | .tailCall .. | .exit _ => true
  | _ => false

@[inline] def Inst.isTerminator (i : Inst) : Bool := i.isBranch || i.isExitLike

structure RtStubs where
  inc : FnId
  dec : FnId
  allocCtor : FnId
  mtBss : UInt32
  deriving Inhabited, Repr

def rcThunkKind (rc : Option RtStubs) (i : Inst) : Option UInt8 :=
  match rc, i with
  | some t, .call dst _ target _ 1 =>
    if dst.isNone && (target == t.inc || target == t.dec) then some (if target == t.dec then 1 else 0) else none
  | _, _ => none

structure IrFunc where
  params : Array (VReg × Ty) := #[]
  retTy : Ty := .unit
  vregClasses : Array RegClass := #[]
  vregTys : Array Ty := #[]
  insts : Array Inst := #[]
  loopDepths : Array UInt8 := #[]
  callArgs : CallArgs := #[]
  stackBytes : UInt32 := 0
  deriving Inhabited

def IrFunc.nVRegs (f : IrFunc) : Nat := f.vregClasses.size

@[inline] def tyIsI64 (tys : Array Ty) (v : VReg) : Bool :=
  if h : v.idx < tys.size then
    match tys[v.idx] with
    | .i64 => true
    | _ => false
  else false

def IrFunc.isI64 (f : IrFunc) (v : VReg) : Bool := tyIsI64 f.vregTys v

structure IrModule where
  funcs : Array IrFunc := #[]
  names : Array String := #[]
  rodata : ByteArray := ByteArray.empty
  bssLen : UInt32 := 0
  entry : FnId := 0
  deriving Inhabited

structure Builder where
  func : IrFunc := {}
  nextLabel : UInt32 := 0
  depth : UInt8 := 0
  deriving Inhabited

namespace Builder

def alloc (b : Builder) (ty : Ty) : VReg × Builder :=
  let v : VReg := ⟨b.func.vregClasses.size.toUInt32⟩
  (v, { b with func := { b.func with vregClasses := b.func.vregClasses.push ty.regClass,
                                     vregTys := b.func.vregTys.push ty } })

def param (b : Builder) (ty : Ty) : VReg × Builder :=
  let (v, b) := b.alloc ty
  (v, { b with func := { b.func with params := b.func.params.push (v, ty) } })

def emit (b : Builder) (i : Inst) : Builder :=
  { b with func := { b.func with insts := b.func.insts.push i, loopDepths := b.func.loopDepths.push b.depth } }

def newLabel (b : Builder) : UInt32 × Builder := (b.nextLabel, { b with nextLabel := b.nextLabel + 1 })

def withDepth (b : Builder) (d : UInt8) : Builder := { b with depth := d }

def constI64 (b : Builder) (val : I64) : VReg × Builder :=
  let (v, b) := b.alloc .i64
  (v, b.emit (.constI64 v val))

def ibin (b : Builder) (op : IBinOp) (x y : VReg) : VReg × Builder :=
  let (v, b) := b.alloc .i64
  (v, b.emit (.ibin v op x y))

def ibinImm (b : Builder) (op : IBinOp) (x : VReg) (imm : I32) : VReg × Builder :=
  let (v, b) := b.alloc .i64
  (v, b.emit (.ibinImm v op x imm))

def mov (b : Builder) (x : VReg) : VReg × Builder :=
  let (v, b) := b.alloc .i64
  (v, b.emit (.mov v x false))

def load (b : Builder) (kind : LoadKind) (base : VReg) (disp : I32) : VReg × Builder :=
  let (v, b) := b.alloc .i64
  (v, b.emit (.load v kind { base, disp }))

def pushArgs (b : Builder) (args : Array VReg) : UInt32 × Builder :=
  let st := b.func.callArgs.size.toUInt32
  let ca := args.foldl (fun a v => a.push (v, b.func.vregClasses.getD v.idx .gpr)) b.func.callArgs
  (st, { b with func := { b.func with callArgs := ca } })

def call (b : Builder) (target : FnId) (args : Array VReg) : VReg × Builder :=
  let (st, b) := b.pushArgs args
  let (v, b) := b.alloc .i64
  (v, b.emit (.call v .gpr target st args.size.toUInt8))

def callVoid (b : Builder) (target : FnId) (args : Array VReg) : Builder :=
  let (st, b) := b.pushArgs args
  b.emit (.call VReg.none .gpr target st args.size.toUInt8)

def syscall (b : Builder) (num : I64) (args : Array VReg) : VReg × Builder :=
  let (n, b) := b.constI64 num
  let (st, b) := b.pushArgs args
  let (v, b) := b.alloc .i64
  (v, b.emit (.syscall v n st args.size.toUInt8))

def ret (b : Builder) (v : VReg) : Builder := b.emit (.ret (some (v, .gpr)))

def finish (b : Builder) (retTy : Ty) : IrFunc := { b.func with retTy }

end Builder

end Martel.Ir
