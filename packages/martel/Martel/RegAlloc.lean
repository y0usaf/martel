import Martel.Ir

namespace Martel.Ir

def gprCallee6 : Array UInt8 := #[3, 5, 12, 13, 14, 15]

inductive Loc where
  | reg (r : UInt8)
  | spill (off : Nat)
  deriving BEq, Inhabited, Repr

structure Allocation where
  locs : Array Loc
  usedCalleeGprs : Array UInt8
  frameBytes : Nat
  hasVecSpill : Bool
  maxLbl : Nat
  gprSlots : Nat
  vecSpillBytes : Nat
  deriving Inhabited, Repr

def isCallClobber (rc : Option RtStubs) (i : Inst) : Bool :=
  if isRcCall rc i then false else
  match i with
  | .call .. | .indirectCall .. | .syscall .. | .spawnThread .. | .mmapAnon .. | .munmap .. => true
  | _ => false

def isScratchClob : Inst → Bool
  | .ibin _ op _ _ => match op with
    | .shl | .shr | .ushr => true
    | _ => false
  | _ => false

def isVecClobber : Inst → Bool
  | .call .. | .indirectCall .. | .spawnThread .. => true
  | _ => false

def alignUp (x a : Nat) : Nat := (x + a - 1) / a * a

end Martel.Ir
