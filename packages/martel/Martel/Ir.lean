import Martel.Compat
import Martel.Bits

namespace Martel.Ir

inductive RegClass where
  | gpr
  | vec
  | mask
  deriving BEq, Inhabited, Repr

inductive Ty where
  | i64
  | unit
  | v64u8
  | k64
  deriving BEq, Inhabited, Repr

def Ty.regClass : Ty → RegClass
  | .v64u8 => .vec
  | .k64 => .mask
  | _ => .gpr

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
  | add | sub | mul | div | mod | udiv | umod | and | or | xor | shl | shr | ushr
  | fadd64 | fsub64 | fmul64 | fdiv64 | flt64
  deriving BEq, Inhabited, Repr

inductive UnOp where
  | zeroExt32
  | vsplat64U8 | kpopcnt | kToI64 | tzcnt
  | popcnt64 | cvtI64F64
  deriving BEq, Inhabited, Repr

inductive LoadKind where
  | i64 | u8 | u16 | u32 | v64U8
  deriving BEq, Inhabited, Repr

inductive StoreKind where
  | i64 | u8 | u16 | u32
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
  | ibin (dst : VReg) (op : IBinOp) (a b : VReg)
  | ibinImm (dst : VReg) (op : IBinOp) (a : VReg) (imm : I32)
  | un (dst : VReg) (op : UnOp) (src : VReg)
  | icmp (dst : VReg) (op : CmpOp) (a b : VReg)
  | icmpImm (dst : VReg) (op : CmpOp) (a : VReg) (imm : I32)
  | load (dst : VReg) (kind : LoadKind) (addr : MemAddr)
  | store (kind : StoreKind) (addr : MemAddr) (val : VReg)
  | storeImm (kind : StoreKind) (base index : VReg) (scale : UInt8) (disp imm : I32)
  | vcmpEq64U8 (dst a b : VReg)
  | prefetchT0 (addr : MemAddr)
  | jmp (target : UInt32)
  | branchICmp (op : CmpOp) (a b : VReg) (target : UInt32)
  | branchICmpImm (op : CmpOp) (a : VReg) (imm : I32) (target : UInt32)
  | branchTestImm (a : VReg) (imm : I32) (zero : Bool) (target : UInt32)
  | mmapAnon (dst bytes : VReg)
  | munmap (ptr bytes : VReg)
  | leaRodata (dst : VReg) (roOffset : UInt32)
  | leaBss (dst : VReg) (bssOffset : UInt32)
  | stackAddr (dst : VReg) (off : UInt32)
  | lea (dst : VReg) (addr : MemAddr)
  | fence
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

def MemAddr.mapRegs (f : VReg → VReg) (a : MemAddr) : MemAddr :=
  { a with base := if a.base.isSome then f a.base else a.base,
           index := if a.index.isSome then f a.index else a.index }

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

def optMap (f : VReg → VReg) (v : VReg) : VReg := if v.isSome then f v else v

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
  | .atomicAdd addr val => let u := addr.foldUses acc f; if rw then f u val else u
  | .atomicLoad _ addr => addr.foldUses acc f
  | .atomicStore addr val => f (addr.foldUses acc f) val
  | .spawnThread _ func arg st => f (f (f acc func) arg) st
  | .mov _ v _ | .un _ _ v | .ibinImm _ _ v _ | .icmpImm _ _ v _ | .branchICmpImm _ v _ _
  | .branchTestImm v _ _ _ | .mmapAnon _ v | .ret (some (v, _)) => f acc v
  | .ibin _ _ a b | .icmp _ _ a b | .vcmpEq64U8 _ a b | .branchICmp _ a b _ | .munmap a b => f (f acc a) b
  | .load _ _ addr | .lea _ addr | .prefetchT0 addr => addr.foldUses acc f
  | .store _ addr val => f (addr.foldUses acc f) val
  | .storeImm _ base index _ _ _ => optFold index (optFold base acc f) f
  | .call _ _ _ st len | .tailCall _ st len => foldArgs args st len acc f
  | .syscall _ num st len => foldArgs args st len (f acc num) f
  | .indirectCall _ _ func st len => foldArgs args st len (f acc func) f
  | _ => acc

def Inst.uses (args : CallArgs) (i : Inst) : Array VReg := i.foldUsesRw true args #[] Array.push

def Inst.mapUses (rw : Bool) (f : VReg → VReg) (args : CallArgs) (i : Inst) : Inst × CallArgs :=
  match i with
  | .atomicAdd addr val => (.atomicAdd (addr.mapRegs f) (if rw then f val else val), args)
  | .atomicLoad d addr => (.atomicLoad d (addr.mapRegs f), args)
  | .atomicStore addr val => (.atomicStore (addr.mapRegs f) (f val), args)
  | .spawnThread d func arg st => (.spawnThread d (f func) (f arg) (f st), args)
  | .mov d v isVec => (.mov d (f v) isVec, args)
  | .un d op v => (.un d op (f v), args)
  | .ibinImm d op v imm => (.ibinImm d op (f v) imm, args)
  | .icmpImm d op v imm => (.icmpImm d op (f v) imm, args)
  | .branchICmpImm op v imm t => (.branchICmpImm op (f v) imm t, args)
  | .branchTestImm v imm z t => (.branchTestImm (f v) imm z t, args)
  | .mmapAnon d v => (.mmapAnon d (f v), args)
  | .ret (some (v, c)) => (.ret (some (f v, c)), args)
  | .ibin d op a b => (.ibin d op (f a) (f b), args)
  | .icmp d op a b => (.icmp d op (f a) (f b), args)
  | .vcmpEq64U8 d a b => (.vcmpEq64U8 d (f a) (f b), args)
  | .branchICmp op a b t => (.branchICmp op (f a) (f b) t, args)
  | .munmap a b => (.munmap (f a) (f b), args)
  | .load d k addr => (.load d k (addr.mapRegs f), args)
  | .lea d addr => (.lea d (addr.mapRegs f), args)
  | .prefetchT0 addr => (.prefetchT0 (addr.mapRegs f), args)
  | .store k addr val => (.store k (addr.mapRegs f) (f val), args)
  | .storeImm k base index sc disp imm => (.storeImm k (optMap f base) (optMap f index) sc disp imm, args)
  | .call .. | .tailCall .. =>
    match i with
    | .call _ _ _ st len | .tailCall _ st len => (i, mapArgs f args st len)
    | _ => (i, args)
  | .syscall d num st len => (.syscall d (f num) st len, mapArgs f args st len)
  | .indirectCall d c func st len => (.indirectCall d c (f func) st len, mapArgs f args st len)
  | _ => (i, args)

def Inst.dstV : Inst → VReg
  | .mov d .. | .constI64 d _ | .ibin d .. | .ibinImm d .. | .leaFunc d _ | .spawnThread d .. | .atomicLoad d _
  | .un d .. | .icmp d .. | .icmpImm d .. | .load d .. | .vcmpEq64U8 d .. | .mmapAnon d _ | .leaRodata d _
  | .leaBss d _ | .stackAddr d _ | .lea d _ | .syscall d .. | .call d .. | .indirectCall d .. => d
  | _ => VReg.none

def Inst.defV : Inst → VReg
  | .atomicAdd _ val => val
  | i => i.dstV

@[inline] def Inst.dst? (i : Inst) : Option VReg :=
  let d := i.dstV
  if d.isSome then some d else none

@[inline] def Inst.def? (i : Inst) : Option VReg :=
  let d := i.defV
  if d.isSome then some d else none

def Inst.isBranch : Inst → Bool
  | .jmp _ | .branchICmp _ _ _ _ | .branchICmpImm _ _ _ _ | .branchTestImm _ _ _ _ => true
  | _ => false

def Inst.branchTargetD : Inst → UInt32
  | .jmp t | .branchICmp _ _ _ t | .branchICmpImm _ _ _ t | .branchTestImm _ _ _ t => t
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
  | .ret _ | .tailCall .. => true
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

@[inline] def isRcCall (rc : Option RtStubs) (i : Inst) : Bool :=
  match rc, i with
  | some t, .call dst _ target _ 1 => dst.isNone && (target == t.inc || target == t.dec)
  | _, _ => false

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
