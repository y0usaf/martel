import Martel.Ir

namespace Martel.Ir

structure SizeLimits where
  functions : Nat := 0x200000
  instructions : Nat := 0x4000000

def small (limits : SizeLimits) (funcs : Array IrFunc) : Bool :=
  funcs.size ≤ limits.functions && funcs.all (·.insts.size ≤ limits.instructions)

def firstTooLong (limits : SizeLimits) (funcs : Array IrFunc) : Option Nat :=
  funcs.findIdx? fun f => !decide (f.insts.size ≤ limits.instructions)

theorem small_iff {limits : SizeLimits} {funcs : Array IrFunc} : small limits funcs = true ↔
    funcs.size ≤ limits.functions ∧ firstTooLong limits funcs = none := by
  simp [small, firstTooLong, Array.all_eq_true, Array.findIdx?_eq_none_iff, Array.forall_mem_iff_forall_getElem]

def packedArguments (rc : Option RtStubs) (target : FnId) (len : Nat) : Nat :=
  match rc with
  | some stubs => if len == 1 && target == stubs.allocCtor then 3 else len
  | none => len

def lastCount (func : IrFunc) (closure : VReg) : Nat → Option Nat
  | 0 => none
  | pc + 1 =>
    match arrGetD func.insts pc .fence with
    | .storeImm .u8 base index _ disp count =>
      if base == closure && index.isNone && disp == 6 then some (count.bits.toNat % 256) else lastCount func closure pc
    | inst => if inst.defV == closure then none else lastCount func closure pc

def setsSignalAction (func : IrFunc) (action : VReg) : Bool :=
  func.insts.any fun
    | .syscall _ num start len => len == 4 && (arrGetD func.callArgs (start.toNat + 1) (VReg.none, .gpr)).1 == action &&
        func.insts.any fun | .constI64 dst val => dst == num && val == 13 | _ => false
    | _ => false

def countAt (func : IrFunc) (address : VReg) (pc : Nat) : Option Nat :=
  match arrGetD func.insts pc .fence with
  | .store .i64 addr val =>
    if val == address && addr.index.isNone then
      if addr.disp == 8 then lastCount func addr.base pc
      else if addr.disp == 0 && setsSignalAction func addr.base then some 3
      else if addr.disp == 16 && setsSignalAction func addr.base then some 0
      else none
    else none
  | .spawnThread _ start _ _ => if start == address then some 1 else none
  | _ => none

def addressCounts (func : IrFunc) (address : VReg) (pc : Nat) : List Nat :=
  if h : pc < func.insts.size then
    let rest := if func.insts[pc].defV == address then [] else addressCounts func address (pc + 1)
    match countAt func address pc with
    | some count => count :: rest
    | none => rest
  else []
  termination_by func.insts.size - pc

def argumentCounts (rc : Option RtStubs) (func : IrFunc) (pc : Nat) : Option (FnId × List Nat) :=
  match arrGetD func.insts pc .fence with
  | .call dst cls target start len =>
    some (target, [if isRcCall rc (.call dst cls target start len) then 2 else packedArguments rc target len.toNat])
  | .tailCall target _ len => some (target, [len.toNat])
  | .leaFunc address target => some (target, addressCounts func address (pc + 1))
  | _ => none

def shortAt (funcs : Array IrFunc) (rc : Option RtStubs) (func : IrFunc) (pc : Nat) : Option (FnId × Nat) :=
  match argumentCounts rc func pc with
  | some (target, counts) => (counts.find? fun n => !decide ((arrGetD funcs target.toNat {}).params.size ≤ n)).map (target, ·)
  | none => none

structure ShortCall where
  caller : Nat
  callee : FnId
  pc : Nat
  given : Nat

def firstShortIn (funcs : Array IrFunc) (rc : Option RtStubs) (caller : Nat) (func : IrFunc) (pc : Nat) : Option ShortCall :=
  if pc < func.insts.size then
    match shortAt funcs rc func pc with
    | some (callee, given) => some { caller, callee, pc, given }
    | none => firstShortIn funcs rc caller func (pc + 1)
  else none
  termination_by func.insts.size - pc

def firstShort (funcs : Array IrFunc) (rc : Option RtStubs) (i : Nat) : Option ShortCall :=
  if h : i < funcs.size then
    match firstShortIn funcs rc i funcs[i] 0 with
    | some short => some short
    | none => firstShort funcs rc (i + 1)
  else none
  termination_by funcs.size - i

theorem firstShortIn_none {funcs : Array IrFunc} {rc : Option RtStubs} {caller : Nat} {func : IrFunc} {from_ : Nat}
    (h : firstShortIn funcs rc caller func from_ = none) :
    ∀ pc, from_ ≤ pc → pc < func.insts.size → shortAt funcs rc func pc = none := by
  fun_induction firstShortIn funcs rc caller func from_ with
  | case1 => cases h
  | case2 pc _ none_ ih =>
    intro at_ low high
    by_cases e : pc = at_
    · exact e ▸ none_
    · exact ih h at_ (by omega) high
  | case3 => intro _ _ _; omega

theorem firstShort_none {funcs : Array IrFunc} {rc : Option RtStubs} {start : Nat} (h : firstShort funcs rc start = none) :
    ∀ i (hi : i < funcs.size), start ≤ i → ∀ pc, pc < funcs[i].insts.size → shortAt funcs rc funcs[i] pc = none := by
  fun_induction firstShort funcs rc start with
  | case1 => cases h
  | case2 first _ none_ ih =>
    intro i hi low
    by_cases e : first = i
    · subst e; exact fun pc => firstShortIn_none none_ pc (Nat.zero_le pc)
    · exact ih h i hi (by omega)
  | case3 => intro _ _ _; omega

theorem accepted_counts {funcs : Array IrFunc} {rc : Option RtStubs} (h : firstShort funcs rc 0 = none)
    {i pc : Nat} (hi : i < funcs.size) (hpc : pc < funcs[i].insts.size) {target : FnId} {counts : List Nat}
    (e : argumentCounts rc funcs[i] pc = some (target, counts)) :
    ∀ n ∈ counts, (arrGetD funcs target.toNat {}).params.size ≤ n := by
  have none_ := firstShort_none h i hi (Nat.zero_le i) pc hpc
  simpa [shortAt, e] using none_

def incFunction (flag : UInt32) : Array Inst := #[
  .branchICmpImm .eq ⟨0⟩ 0 0, .branchTestImm ⟨0⟩ 1 false 0, .load ⟨2⟩ .u32 { base := ⟨0⟩ }, .branchICmpImm .eq ⟨2⟩ 0 0,
  .leaBss ⟨3⟩ flag, .load ⟨4⟩ .i64 { base := ⟨3⟩ }, .branchICmpImm .ne ⟨4⟩ 0 1,
  .ibin ⟨5⟩ .add ⟨2⟩ ⟨1⟩, .store .u32 { base := ⟨0⟩ } ⟨5⟩, .ret none,
  .label 1, .mov ⟨6⟩ ⟨1⟩ false, .atomicAdd { base := ⟨0⟩ } ⟨6⟩, .label 0, .ret none]

def decFunctionStart (flag : UInt32) : Array Inst := #[
  .label 0, .branchICmpImm .eq ⟨0⟩ 0 1, .branchTestImm ⟨0⟩ 1 false 1, .load ⟨2⟩ .u8 { base := ⟨0⟩, disp := 7 },
  .load ⟨3⟩ .u32 { base := ⟨0⟩ }, .branchICmpImm .eq ⟨3⟩ 0 1,
  .leaBss ⟨4⟩ flag, .load ⟨5⟩ .i64 { base := ⟨4⟩ }, .branchICmpImm .ne ⟨5⟩ 0 3, .branchICmp .ule ⟨3⟩ ⟨1⟩ 2,
  .ibin ⟨6⟩ .sub ⟨3⟩ ⟨1⟩, .store .u32 { base := ⟨0⟩ } ⟨6⟩, .ret none]

def lastLabel (func : IrFunc) (label : UInt32) : Nat :=
  (List.range func.insts.size).foldl (fun out pc => if func.insts[pc]? == some (.label label) then pc else out) func.insts.size

def opensWith (func : IrFunc) (start : Array Inst) (back : UInt32) : Bool :=
  let out := lastLabel func back
  func.params.toList.map (·.1) == [⟨0⟩, ⟨1⟩] && func.stackBytes == 0 && func.insts.toList.take start.size == start.toList &&
    func.insts[out]? == some (.label back) && func.insts[out + 1]? == some (.ret none)

def countCaller (funcs : Array IrFunc) (rc : Option RtStubs) (kind : UInt8) : Option Nat :=
  funcs.findIdx? (·.insts.any (rcThunkKind rc · == some kind))

def oddCounter (funcs : Array IrFunc) (rc : Option RtStubs) : Option (FnId × Nat) :=
  match rc with
  | none => none
  | some stubs =>
    let inc := arrGetD funcs stubs.inc.toNat {}
    let dec := arrGetD funcs stubs.dec.toNat {}
    let oddInc := if opensWith inc (incFunction stubs.mtBss) 0 && inc.insts.size == 15 then none else
      (countCaller funcs rc 0).map (stubs.inc, ·)
    let oddDec := if opensWith dec (decFunctionStart stubs.mtBss) 1 then none else (countCaller funcs rc 1).map (stubs.dec, ·)
    oddInc.or oddDec

def countsAsUsual (funcs : Array IrFunc) (rc : Option RtStubs) : Bool := (oddCounter funcs rc).isNone

def onlyEmitted (funcs : Array IrFunc) (order : Array Nat) : Array IrFunc :=
  order.foldl (fun out i => arrSet out i (arrGetD funcs i {})) (arrReplicate funcs.size {})

theorem onlyEmitted_keeps {funcs : Array IrFunc} {order : Array Nat} {i : Nat} (h : i ∈ order) :
    arrGetD (onlyEmitted funcs order) i {} = arrGetD funcs i {} := by
  have step : ∀ (l : List Nat) (out : Array IrFunc), out.size = funcs.size →
      (i ∈ l ∨ arrGetD out i {} = arrGetD funcs i {}) →
      arrGetD (l.foldl (fun out i => arrSet out i (arrGetD funcs i {})) out) i {} = arrGetD funcs i {} := by
    intro l
    induction l with
    | nil => intro out _ h; simpa using h
    | cons j l ih =>
      intro out size h
      refine ih _ (by dsimp only [arrSet]; split <;> simp [size]) ?_
      by_cases e : j = i
      · right; subst e; unfold arrSet arrGetD; grind
      · rcases h with h | h
        · left; simpa [Ne.symm e] using h
        · right; unfold arrSet arrGetD at *; grind
  unfold onlyEmitted
  rw [← Array.foldl_toList]
  exact step _ _ (by simp [arrReplicate]) (.inl (by simpa using h))

def nameOf (names : Array String) (i : Nat) : String :=
  let name := arrGetD names i ""
  s!"{if name.isEmpty then "unnamed function" else name} (fn #{i})"

def refusal (limits : SizeLimits) (funcs : Array IrFunc) (rc : Option RtStubs) (names : Array String) : Option String :=
  if limits.functions < funcs.size then
    some s!"program too large: {funcs.size} functions, the limit is {limits.functions}; the first one over it is {nameOf names limits.functions}"
  else match firstTooLong limits funcs with
  | some i => some s!"function too large: {nameOf names i} has {(arrGetD funcs i {}).insts.size} instructions, the limit is {limits.instructions}"
  | none =>
    match firstShort funcs rc 0 with
    | some short =>
      let callee := nameOf names short.callee.toNat
      let how := match arrGetD (arrGetD funcs short.caller {}).insts short.pc .fence with
        | .leaFunc .. => s!"has {callee} called later with"
        | _ => s!"calls {callee} with"
      some s!"too few arguments: {nameOf names short.caller} {how} {short.given}, but it takes {(arrGetD funcs short.callee.toNat {}).params.size} (instruction {short.pc})"
    | none => (oddCounter funcs rc).map fun (counter, caller) =>
        s!"reference counting changed: {nameOf names counter.toNat}, used by {nameOf names caller}, is not the function martel's lowering writes"

theorem refusal_none {limits : SizeLimits} {funcs : Array IrFunc} {rc : Option RtStubs} {names : Array String}
    (h : refusal limits funcs rc names = none) :
    small limits funcs = true ∧ countsAsUsual funcs rc = true ∧
    ∀ i (hi : i < funcs.size) pc, pc < funcs[i].insts.size → ∀ target counts,
      argumentCounts rc funcs[i] pc = some (target, counts) → ∀ n ∈ counts, (arrGetD funcs target.toNat {}).params.size ≤ n := by
  unfold refusal at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i few _ long _ short
        exact ⟨small_iff.mpr ⟨Nat.le_of_not_lt few, long⟩, by simpa [countsAsUsual] using h,
          fun _ hi _ hpc _ _ e => accepted_counts short hi hpc e⟩

end Martel.Ir
