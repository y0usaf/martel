namespace Martel.Lir

inductive IrType where
  | float
  | uint8
  | uint16
  | uint32
  | uint64
  | usize
  | erased
  | object
  | tobject
  | float32
  | tagged
  | void
  | struct (fields : Array IrType)
  | union (fields : Array IrType)
  deriving Inhabited

inductive Arg where
  | erased
  | var (v : UInt32)
  deriving Inhabited, BEq

structure Param where
  var : UInt32
  borrow : Bool
  ty : IrType
  deriving Inhabited

structure CtorInfo where
  name : String
  cidx : UInt32
  size : UInt16
  usizeCnt : UInt16
  ssize : UInt16
  deriving Inhabited

inductive Expr where
  | ctor (info : CtorInfo) (args : Array Arg)
  | reset (n : UInt16) (var : UInt32)
  | reuse (slot : UInt32) (info : CtorInfo) (updtHeader : Bool) (args : Array Arg)
  | proj (idx : UInt16) (var : UInt32)
  | uproj (idx : UInt16) (var : UInt32)
  | sproj (n : UInt16) (off : UInt16) (var : UInt32)
  | fap (fn : String) (args : Array Arg)
  | pap (fn : String) (args : Array Arg)
  | ap (fn : UInt32) (args : Array Arg)
  | box (ty : IrType) (var : UInt32)
  | unbox (var : UInt32)
  | litNum (lo : UInt64) (hi : UInt64)
  | litStr (s : String)
  | isShared (var : UInt32)
  deriving Inhabited

mutual
inductive Alt where
  | ctor (info : CtorInfo) (body : FnBody)
  | dflt (body : FnBody)

inductive FnBody where
  | vdecl (var : UInt32) (ty : IrType) (e : Expr) (rest : FnBody)
  | jdecl (jp : UInt32) (params : Array Param) (val : FnBody) (rest : FnBody)
  | set (var : UInt32) (idx : UInt16) (arg : Arg) (rest : FnBody)
  | setTag (var : UInt32) (cidx : UInt32) (rest : FnBody)
  | uset (var : UInt32) (idx : UInt16) (y : UInt32) (rest : FnBody)
  | sset (var : UInt32) (n : UInt16) (off : UInt16) (y : UInt32) (ty : IrType) (rest : FnBody)
  | inc (var : UInt32) (n : UInt32) (check : Bool) (persistent : Bool) (rest : FnBody)
  | dec (var : UInt32) (n : UInt32) (check : Bool) (persistent : Bool) (rest : FnBody)
  | del (var : UInt32) (rest : FnBody)
  | case (tid : String) (var : UInt32) (ty : IrType) (alts : Array Alt)
  | ret (arg : Arg)
  | jmp (jp : UInt32) (args : Array Arg)
  | unreachable
end

instance : Inhabited FnBody := ⟨.unreachable⟩

def Alt.body : Alt → FnBody
  | .ctor _ b => b
  | .dflt b => b

inductive Decl where
  | fdecl (name : String) (params : Array Param) (retTy : IrType) (body : FnBody)
  | extern (name : String) (params : Array Param) (retTy : IrType)
  deriving Inhabited

def Decl.name : Decl → String
  | .fdecl n _ _ _ => n
  | .extern n _ _ => n

def Decl.params : Decl → Array Param
  | .fdecl _ ps _ _ => ps
  | .extern _ ps _ => ps

def Decl.isFDecl : Decl → Bool
  | .fdecl .. => true
  | .extern .. => false

structure Module where
  entries : Array String
  decls : Array Decl
  inits : Array String
  deriving Inhabited

def Module.fdeclCount (m : Module) : Nat :=
  m.decls.foldl (fun n d => if d.isFDecl then n + 1 else n) 0

def Module.externCount (m : Module) : Nat :=
  m.decls.size - m.fdeclCount

end Martel.Lir
