import Martel.Semantics.Allocation

namespace Martel.Semantics

open Martel.Ir

def argReads (args : CallArgs) (i : Nat) : Nat → List VReg
  | 0 => []
  | n + 1 => if h : i < args.size then args[i].1 :: argReads args (i + 1) n else []

def addrReads (a : MemAddr) : List VReg := (if a.base.isSome then [a.base] else []) ++ (if a.index.isSome then [a.index] else [])

def instReads (args : CallArgs) : Inst → List VReg
  | .atomicAdd addr val | .atomicStore addr val | .store _ addr val => addrReads addr ++ [val]
  | .atomicLoad _ addr | .load _ _ addr | .lea _ addr | .prefetchT0 addr => addrReads addr
  | .spawnThread _ func arg st => [func, arg, st]
  | .mov _ v _ | .un _ _ v | .ibinImm _ _ v _ | .icmpImm _ _ v _ | .branchICmpImm _ v _ _
  | .branchTestImm v _ _ _ | .mmapAnon _ v | .ret (some (v, _)) => [v]
  | .ibin _ _ a b | .icmp _ _ a b | .vcmpEq64U8 _ a b | .branchICmp _ a b _ | .munmap a b => [a, b]
  | .storeImm _ base index scale disp _ => addrReads { base, index, scale, disp }
  | .call _ _ _ st len | .tailCall _ st len => argReads args st.toNat len.toNat
  | .syscall _ v st len | .indirectCall _ _ v st len => v :: argReads args st.toNat len.toNat
  | _ => []

theorem foldArgsGo_eq {β : Type} (args : CallArgs) (f : β → VReg → β) : ∀ (n i : Nat) (acc : β),
    foldArgsGo args f i (i + n) acc = (argReads args i n).foldl f acc
  | 0, i, acc => by rw [foldArgsGo, dite_eq_right (by omega)]; rfl
  | n + 1, i, acc => by
    rw [foldArgsGo, dite_eq_left (by omega), argReads]
    split
    · rw [show i + (n + 1) = i + 1 + n by omega, foldArgsGo_eq args f n]
      rfl
    · rfl

theorem foldUses_eq {β : Type} (a : MemAddr) (f : β → VReg → β) (acc : β) : a.foldUses acc f = (addrReads a).foldl f acc := by
  unfold MemAddr.foldUses addrReads
  cases a.base.isSome <;> cases a.index.isSome <;> rfl

theorem foldUsesRw_eq {β : Type} (args : CallArgs) (i : Inst) (f : β → VReg → β) (acc : β) :
    i.foldUsesRw true args acc f = (instReads args i).foldl f acc := by
  unfold Inst.foldUsesRw instReads
  split <;> simp only [foldUses_eq, foldArgs, foldArgsGo_eq, List.foldl_append, List.foldl_cons, List.foldl_nil, ite_true]
  · rename_i base index _ _ _
    unfold optFold addrReads
    cases base.isSome <;> cases index.isSome <;> rfl

def Refines {α : Type} (a b : Eval α) : Prop := ∀ x, a = .ok x → b = .ok x

theorem Refines.refl {α : Type} (a : Eval α) : Refines a a := fun _ h => h

theorem Refines.bind {α β : Type} {a b : Eval α} {f g : α → Eval β} (h : Refines a b) (k : ∀ x, Refines (f x) (g x)) :
    Refines (a >>= f) (b >>= g) := by
  intro y hy
  cases a with
  | error e => cases hy
  | ok x =>
    rw [h x rfl]
    exact k x y hy

variable {rv rl : ReadReg}

theorem readWord_refines {v : VReg} (h : Refines (rv v) (rl v)) : Refines (readWord rv v) (readWord rl v) :=
  h.bind fun _ => .refl _

theorem readVec_refines {v : VReg} (h : Refines (rv v) (rl v)) : Refines (readVec rv v) (readVec rl v) :=
  h.bind fun _ => .refl _

theorem readMask_refines {v : VReg} (h : Refines (rv v) (rl v)) : Refines (readMask rv v) (readMask rl v) :=
  h.bind fun _ => .refl _

theorem readArgs_refines (args : CallArgs) : ∀ (n i : Nat) (acc : Array Word),
    (∀ v ∈ argReads args i n, Refines (rv v) (rl v)) → Refines (readArgs rv args i n acc) (readArgs rl args i n acc)
  | 0, _, _, _ => .refl _
  | n + 1, i, acc, h => by
    unfold readArgs
    unfold argReads at h
    split
    · rename_i lt
      rw [dite_eq_left lt] at h
      exact (readWord_refines (h _ (List.mem_cons_self ..))).bind fun _ =>
        readArgs_refines args n (i + 1) _ fun v hv => h v (List.mem_cons_of_mem _ hv)
    · exact .refl _

theorem index_refines {addr : MemAddr} (h : ∀ v ∈ addrReads addr, Refines (rv v) (rl v)) :
    Refines (scaledIndex rv addr) (scaledIndex rl addr) := by
  unfold scaledIndex
  split
  · rename_i some
    exact (readWord_refines (h _ (by simp [addrReads, some]))).bind fun _ => .refl _
  · exact .refl _

theorem address_refines {addr : MemAddr} (h : ∀ v ∈ addrReads addr, Refines (rv v) (rl v)) :
    Refines (effectiveAddress rv addr) (effectiveAddress rl addr) := by
  unfold effectiveAddress
  split
  · exact .refl _
  · rename_i some
    have some : addr.base.isSome = true := by simpa [VReg.isNone, VReg.isSome] using some
    exact (readWord_refines (h _ (by simp [addrReads, some]))).bind fun _ => (index_refines h).bind fun _ => .refl _

theorem lea_refines {addr : MemAddr} (h : ∀ v ∈ addrReads addr, Refines (rv v) (rl v)) :
    Refines (leaAddress rv addr) (leaAddress rl addr) := by
  unfold leaAddress
  split
  · split
    · exact .refl _
    · exact (index_refines h).bind fun _ => .refl _
  · exact address_refines h

theorem unary_refines (fl : FloatOps) (op : UnOp) {v : VReg} (h : Refines (rv v) (rl v)) :
    Refines (evalUnary fl rv op v) (evalUnary fl rl op v) := by
  cases op <;> first
    | exact (readWord_refines h).bind fun _ => .refl _
    | exact (readMask_refines h).bind fun _ => .refl _

theorem eval_refines (p : Program) (m : Memory) (base : Nat) (args : CallArgs) (inst : Inst)
    (h : ∀ v ∈ instReads args inst, Refines (rv v) (rl v)) : Refines (eval p m base args rv inst) (eval p m base args rl inst) := by
  have one {v : VReg} (hv : v ∈ instReads args inst) := readWord_refines (h v hv)
  cases inst with
  | label | fence | cpuPause | constI64 | jmp | leaRodata | leaBss | stackAddr | leaFunc | spawnThread => exact .refl _
  | mov _ src vec =>
    cases vec
    · exact (one (by simp [instReads])).bind fun _ => .refl _
    · exact .refl _
  | ibin | icmp | branchICmp | munmap =>
    exact (one (by simp [instReads])).bind fun _ => (one (by simp [instReads])).bind fun _ => .refl _
  | vcmpEq64U8 =>
    exact (readVec_refines (h _ (by simp [instReads]))).bind fun _ => (readVec_refines (h _ (by simp [instReads]))).bind fun _ => .refl _
  | ibinImm _ op =>
    unfold eval
    dsimp only
    split
    · exact .refl _
    · exact (one (by simp [instReads])).bind fun _ => .refl _
  | icmpImm | branchICmpImm | branchTestImm | mmapAnon => exact (one (by simp [instReads])).bind fun _ => .refl _
  | un => exact (unary_refines _ _ (h _ (by simp [instReads]))).bind fun _ => .refl _
  | load | prefetchT0 | atomicLoad => exact (address_refines h).bind fun _ => .refl _
  | storeImm => exact (address_refines h).bind fun _ => .refl _
  | lea => exact (lea_refines h).bind fun _ => .refl _
  | store | atomicStore | atomicAdd =>
    exact (address_refines fun v hv => h v (by simp [instReads, hv])).bind fun _ => (one (by simp [instReads])).bind fun _ => .refl _
  | call => exact (readArgs_refines _ _ _ _ h).bind fun _ => .refl _
  | tailCall => exact (readArgs_refines _ _ _ _ h).bind fun _ => .refl _
  | syscall | indirectCall =>
    exact (one (by simp [instReads])).bind fun _ => (readArgs_refines _ _ _ _ fun v hv => h v (by simp [instReads, hv])).bind fun _ => .refl _
  | ret v =>
    cases v with
    | none => exact .refl _
    | some => exact (one (by simp [instReads])).bind fun _ => .refl _

end Martel.Semantics
