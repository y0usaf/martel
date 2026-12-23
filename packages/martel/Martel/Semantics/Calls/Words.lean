import Martel.Semantics.Calls.Statement

namespace Martel.Semantics

open Martel.Ir

def placeWords : ReturnWords where
  word place :=
    let (tag, f, pc) : Nat × Nat × Nat := match place.block with
      | .start => (0, 0, 0)
      | .entry f => (1, f.toNat, 0)
      | .site f pc => (2, f.toNat, pc)
      | .rc dec r => (3, if dec then 1 else 0, r.toNat)
      | .ctor => (4, 0, 0)
      | .slow => (5, 0, 0)
    (tag <<< 61 ||| f <<< 40 ||| pc <<< 14 ||| place.at_).toUInt64
  place w :=
    let w := w.toNat
    let f := (w >>> 40) % 2097152
    let pc := (w >>> 14) % 67108864
    let block : Option Spot := match w >>> 61 with
      | 0 => some .start
      | 1 => some (.entry f.toUInt32)
      | 2 => some (.site f.toUInt32 pc)
      | 3 => some (.rc (f == 1) pc.toUInt8)
      | 4 => some .ctor
      | 5 => some .slow
      | _ => none
    block.map (⟨·, w % 16384⟩)

def Quiet (ops : List Op) : Prop := ∀ op ∈ ops, op.returns = false

def ReturnsBelow (n : Nat) (ops : List Op) : Prop := ∀ (i : Nat) (op : Op), ops[i]? = some op → op.returns = true → i < n

theorem Quiet.append {a b : List Op} (x : Quiet a) (y : Quiet b) : Quiet (a ++ b) := by
  intro op mem
  rcases List.mem_append.mp mem with mem | mem
  · exact x op mem
  · exact y op mem

theorem Quiet.cons {op : Op} {ops : List Op} (h : op.returns = false) (rest : Quiet ops) : Quiet (op :: ops) := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  · exact rest o mem

theorem Quiet.nil : Quiet [] := fun _ mem => nomatch mem

theorem Quiet.below {ops : List Op} (h : Quiet ops) (n : Nat) : ReturnsBelow n ops := by
  intro i op e returns
  rw [h op (List.mem_of_getElem? e)] at returns
  cases returns

theorem ReturnsBelow.at_ {before after : List Op} (op : Op) {n : Nat} (short : before.length < n) (quiet : Quiet after) :
    ReturnsBelow n (before ++ [op] ++ after) := by
  intro i o e returns
  rcases Nat.lt_or_ge i (before ++ [op]).length with lt | ge
  · rw [List.length_append] at lt
    simp only [List.length_cons, List.length_nil] at lt
    omega
  · rw [List.getElem?_append_right ge] at e
    exact absurd (quiet.below 0 _ o e returns) (Nat.not_lt_zero _)

theorem movesGo_quiet (scratch : UInt8) : ∀ fuel todo n, Quiet (movesGo scratch fuel todo n)
  | 0, _, _ => .nil
  | _ + 1, _, 0 => .nil
  | fuel + 1, todo, n + 1 => by
    rw [movesGo]
    split
    · exact .cons rfl (movesGo_quiet scratch fuel _ _)
    · exact .cons rfl (movesGo_quiet scratch fuel _ _)
    · exact nofun

theorem movesGo_length (scratch : UInt8) : ∀ fuel todo n, (movesGo scratch fuel todo n).length ≤ fuel
  | 0, _, _ => Nat.le_refl 0
  | _ + 1, _, 0 => Nat.zero_le _
  | fuel + 1, todo, n + 1 => by
    rw [movesGo]
    split
    · exact Nat.succ_le_succ (movesGo_length scratch fuel _ _)
    · exact Nat.succ_le_succ (movesGo_length scratch fuel _ _)
    · exact nofun

theorem moveOps_quiet (moves : List (UInt8 × UInt8)) : Quiet (moveOps moves) := movesGo_quiet _ _ _ _

theorem moveOps_length (moves : List (UInt8 × UInt8)) : (moveOps moves).length ≤ 2 * moves.length + 2 := by
  unfold moveOps
  dsimp only
  refine Nat.le_trans (movesGo_length _ _ _ _) ?_
  rw [List.size_toArray]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right 2 (List.length_filter_le _ moves)) 2) (by omega)

theorem stackArguments_length (a : Allocation) (pushed : Nat) : ∀ args k, (stackArguments a args pushed k).length ≤ 2 * args.length
  | [], _ => Nat.le_refl 0
  | v :: rest, k => by
    have := stackArguments_length a pushed rest (k + 1)
    unfold stackArguments
    rw [List.length_append]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem argumentLoads_length (a : Allocation) (args : List (UInt8 × VReg)) (pushed : Nat) :
    (argumentLoads a args pushed).length ≤ 3 * args.length + 2 := by
  unfold argumentLoads
  rw [List.length_append]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (moveOps_length _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (List.length_filterMap_le _ args)) 2)) (List.length_filterMap_le _ args)) (by omega)

theorem argumentOps_length (a : Allocation) (args : List VReg) : (argumentOps a args).length ≤ 2 * args.length + 30 := by
  have loads := argumentLoads_length a (argumentRegisters.zip args) (outgoingBytes args.length)
  have stack := stackArguments_length a (outgoingBytes args.length) (args.drop 6) 0
  have few : (argumentRegisters.zip args).length ≤ 6 := by
    rw [List.length_zip]; exact Nat.min_le_left _ _
  rw [List.length_drop] at stack
  unfold argumentOps
  simp only [List.length_append]
  split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem argumentsOf_length (func : IrFunc) (start : UInt32) (len : UInt8) : (argumentsOf func start len).length ≤ 255 := by
  unfold argumentsOf
  rw [List.length_map, List.length_range]
  have := len.toNat_lt
  omega

theorem dropArguments_quiet (count : Nat) : Quiet (dropArguments count) := by
  unfold dropArguments
  split
  · exact .nil
  · exact .cons rfl .nil

theorem map_quiet {α : Type} (f : α → Op) (h : ∀ x, (f x).returns = false) (xs : List α) : Quiet (xs.map f) := by
  intro op mem
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp mem
  exact h x

theorem growBy_quiet (n : Nat) : Quiet (growBy n) := by
  unfold growBy
  split
  · exact .nil
  · exact .cons rfl .nil

theorem epilogueOps_quiet (a : Allocation) (needsFp : Bool) : Quiet (epilogueOps a needsFp) := by
  have restores := map_quiet Op.pop (fun _ => rfl) a.usedCalleeGprs.toList.reverse
  unfold epilogueOps
  split
  · exact .append (.cons rfl restores) (.cons rfl .nil)
  · refine .append ?_ restores
    split
    · exact .nil
    · exact .cons rfl .nil

theorem returnOps_quiet (func : IrFunc) (a : Allocation) : Quiet (returnOps func a) :=
  .append (epilogueOps_quiet a _) (.cons rfl .nil)

theorem resultOps_quiet (func : IrFunc) (a : Allocation) (pc : Nat) (dst : VReg) : Quiet (resultOps func a pc dst).1 := by
  unfold resultOps
  split
  · exact .nil
  · split
    · exact returnOps_quiet func a
    · split <;> exact .cons rfl .nil

theorem prologueOps_quiet (a : Allocation) (needsFp : Bool) : Quiet (prologueOps a needsFp) := by
  have saves := map_quiet Op.push (fun _ => rfl) a.usedCalleeGprs.toList
  unfold prologueOps
  dsimp only
  split
  · refine .append (.append (.cons rfl (.cons rfl .nil)) saves) ?_
    split
    · exact .cons rfl (growBy_quiet _)
    · exact growBy_quiet _
  · exact .append saves (growBy_quiet _)

theorem paramOps_quiet (func : IrFunc) (a : Allocation) : Quiet (paramOps func a) := by
  unfold paramOps
  dsimp only
  refine .append (.append ?_ (moveOps_quiet _)) ?_
  · intro op mem
    obtain ⟨⟨d, r⟩, _, e⟩ := List.mem_filterMap.mp mem
    dsimp only at e
    split at e <;> cases e
    rfl
  · intro op mem
    obtain ⟨⟨d, off⟩, _, inside⟩ := List.mem_flatMap.mp mem
    dsimp only at inside
    split at inside
    · exact Quiet.cons rfl .nil op inside
    · exact Quiet.cons rfl (.cons rfl .nil) op inside

theorem entryOps_quiet (func : IrFunc) (a : Allocation) : Quiet (entryOps func a) :=
  .append (prologueOps_quiet a _) (paramOps_quiet func a)

theorem argumentLoads_quiet (a : Allocation) (args : List (UInt8 × VReg)) (pushed : Nat) : Quiet (argumentLoads a args pushed) := by
  refine .append (moveOps_quiet _) fun op mem => ?_
  obtain ⟨⟨d, v⟩, _, e⟩ := List.mem_filterMap.mp mem
  dsimp only at e
  split at e <;> cases e
  rfl

theorem stackArguments_quiet (a : Allocation) (pushed : Nat) : ∀ args k, Quiet (stackArguments a args pushed k)
  | [], _ => .nil
  | v :: rest, k => by
    unfold stackArguments
    refine .append ?_ (stackArguments_quiet a pushed rest (k + 1))
    split
    · exact .cons rfl .nil
    · exact .cons rfl (.cons rfl .nil)

theorem argumentOps_quiet (a : Allocation) (args : List VReg) : Quiet (argumentOps a args) := by
  unfold argumentOps
  dsimp only
  refine .append ?_ (argumentLoads_quiet _ _ _)
  split
  · exact .nil
  · exact .cons rfl (stackArguments_quiet _ _ _ _)

theorem siteOps_returns_early {rc : Option RtStubs} {func : IrFunc} {a : Allocation} {pc next : Nat} {ops : List Op}
    (e : siteOps rc func a pc = some (ops, next)) : ReturnsBelow 1000 ops := by
  have short (start : UInt32) (len : UInt8) : (argumentOps a (argumentsOf func start len)).length ≤ 540 := by
    have := argumentOps_length a (argumentsOf func start len)
    have := argumentsOf_length func start len
    omega
  unfold siteOps at e
  split at e
  · split at e
    · cases e; exact (Quiet.cons rfl (returnOps_quiet func a)).below _
    · split at e <;> cases e
      · exact (Quiet.cons rfl .nil).below _
      · exact (Quiet.cons rfl (.cons rfl .nil)).below _
  next dst cls target start len _ =>
    split at e
    · split at e <;> cases e
      · exact .at_ (before := []) (after := []) _ (by decide) .nil
      · exact .at_ (before := [_]) (after := []) _ (by simp) .nil
    · cases e
      rw [List.append_assoc _ (dropArguments _)]
      exact .at_ _ (Nat.lt_of_le_of_lt (short start len) (by decide)) (.append (dropArguments_quiet _) (resultOps_quiet _ _ _ _))
  next dst cls target start len _ =>
    cases e
    rw [List.append_assoc _ (dropArguments _)]
    refine .at_ _ (Nat.lt_of_le_of_lt (Nat.succ_le_succ (short start len)) (by decide)) (.append (dropArguments_quiet _) (resultOps_quiet _ _ _ _))
  · cases e
    exact (Quiet.append (.append (argumentOps_quiet _ _) (epilogueOps_quiet _ _)) (.cons rfl .nil)).below _
  · cases e; exact (returnOps_quiet func a).below _
  · cases e
    refine (Quiet.cons ?_ (returnOps_quiet func a)).below _
    split <;> rfl
  · cases e

theorem or_is_add {a b i : Nat} (small : b < 2 ^ i) (whole : 2 ^ i ∣ a) : a ||| b = a + b := by
  obtain ⟨k, rfl⟩ := whole
  exact (Nat.two_pow_add_eq_or_of_lt small k).symm

theorem packed {tag f pc at_ : Nat} (hf : f < 2097152) (hp : pc < 67108864) (ha : at_ < 16384) :
    tag <<< 61 ||| f <<< 40 ||| pc <<< 14 ||| at_ = tag * 2 ^ 61 + f * 2 ^ 40 + pc * 2 ^ 14 + at_ := by
  simp only [Nat.shiftLeft_eq]
  have first : tag * 2 ^ 61 ||| f * 2 ^ 40 = tag * 2 ^ 61 + f * 2 ^ 40 := or_is_add (i := 61) (by omega) (by omega)
  have second : tag * 2 ^ 61 + f * 2 ^ 40 ||| pc * 2 ^ 14 = tag * 2 ^ 61 + f * 2 ^ 40 + pc * 2 ^ 14 :=
    or_is_add (i := 40) (by omega) (by omega)
  rw [first, second, or_is_add (i := 14) (by omega) (by omega)]

theorem unpacked {tag f pc at_ : Nat} (ht : tag < 8) (hf : f < 2097152) (hp : pc < 67108864) (ha : at_ < 16384) :
    let w := (tag <<< 61 ||| f <<< 40 ||| pc <<< 14 ||| at_).toUInt64.toNat
    w >>> 61 = tag ∧ (w >>> 40) % 2097152 = f ∧ (w >>> 14) % 67108864 = pc ∧ w % 16384 = at_ := by
  rw [packed hf hp ha]
  have e : (tag * 2 ^ 61 + f * 2 ^ 40 + pc * 2 ^ 14 + at_).toUInt64.toNat = tag * 2 ^ 61 + f * 2 ^ 40 + pc * 2 ^ 14 + at_ := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [e]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem placeWords_start {at_ : Nat} (ha : at_ < 16384) : placeWords.place (placeWords.word ⟨.start, at_⟩) = some ⟨.start, at_⟩ := by
  obtain ⟨a, _, _, d⟩ := unpacked (tag := 0) (f := 0) (pc := 0) (by decide) (by decide) (by decide) ha
  simp only [placeWords, a, d, Option.map_some]

theorem placeWords_site {f : FnId} {pc at_ : Nat} (hf : f.toNat < 2097152) (hp : pc < 67108864) (ha : at_ < 16384) :
    placeWords.place (placeWords.word ⟨.site f pc, at_⟩) = some ⟨.site f pc, at_⟩ := by
  obtain ⟨a, b, c, d⟩ := unpacked (tag := 2) (by decide) hf hp ha
  simp only [placeWords, a, b, c, d, Option.map_some]
  rw [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat]

theorem placeWords_slow {at_ : Nat} (ha : at_ < 16384) : placeWords.place (placeWords.word ⟨.slow, at_⟩) = some ⟨.slow, at_⟩ := by
  obtain ⟨a, _, _, d⟩ := unpacked (tag := 5) (f := 0) (pc := 0) (by decide) (by decide) (by decide) ha
  simp only [placeWords, a, d, Option.map_some]

theorem rcOps_quiet (stubs : RtStubs) (dec : Bool) (r : UInt8) : Quiet (rcOps stubs dec r) := by
  intro op mem
  cases dec <;> simp [rcOps] at mem <;> rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ctorOps_quiet (stubs : RtStubs) : Quiet (ctorOps stubs) := by
  intro op mem
  simp [ctorOps] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

structure Helpers.OneCall (h : Helpers) : Prop where
  rc : ∀ dec r, Quiet (h.rc dec r)
  ctor : Quiet h.ctor
  slow : ∃ n, n < 100 ∧ ∀ i op, h.slow[i]? = some op → op.returns = true → i = n

theorem one_call_when {rc : Bool → UInt8 → List Op} {slow ctor : List Op} (n : Nat) (small : n < 100)
    (hr : ∀ dec r, Quiet (rc dec r)) (hc : Quiet ctor)
    (one : (List.range slow.length).all (fun i => !((slow[i]?.map Op.returns).getD false) || i == n) = true) :
    Helpers.OneCall ⟨rc, slow, ctor⟩ where
  rc := hr
  ctor := hc
  slow := ⟨n, small, fun i op at_ returns => by
    have here := List.all_eq_true.mp one i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1)
    simpa only [at_, Option.map_some, Option.getD_some, returns, Bool.not_true, Bool.false_or, beq_iff_eq] using here⟩

theorem martelHelpers_one_call (rc : Option RtStubs) : (martelHelpers rc).OneCall := by
  cases rc with
  | none => exact ⟨fun _ _ => .nil, .nil, 0, by decide, nofun⟩
  | some stubs => exact one_call_when 9 (by decide) (rcOps_quiet stubs) (ctorOps_quiet stubs) rfl

theorem helpers_share_one_return {code : Code} (one : code.helpers.OneCall) : ∃ n, n < 100 ∧
    ∀ {main : FnId} {block : Spot} {i : Nat} {op : Op}, (code.ops main block)[i]? = some op → op.returns = true →
    (block = .slow ∧ i = n) ∨ block = .start ∨ (∃ f, block = .entry f) ∨ ∃ f pc, block = .site f pc := by
  obtain ⟨n, small, only⟩ := one.slow
  refine ⟨n, small, fun {main block i op} at_ returns => ?_⟩
  cases block with
  | start => exact .inr (.inl rfl)
  | entry f => exact .inr (.inr (.inl ⟨f, rfl⟩))
  | site f pc => exact .inr (.inr (.inr ⟨f, pc, rfl⟩))
  | slow => exact .inl ⟨rfl, only i op at_ returns⟩
  | rc dec r => exact absurd ((one.rc dec r).below 0 i op at_ returns) (Nat.not_lt_zero _)
  | ctor => exact absurd (one.ctor.below 0 i op at_ returns) (Nat.not_lt_zero _)

def martelWith (helpers : Option RtStubs → Helpers) (p : Program) : Option Code :=
  some (assemble p (martelAllocations p) entryOps (siteOps p.rc) helpers)

theorem martelWith_words_distinct {helpers : Option RtStubs → Helpers} {p : Program} (small : p.small = true)
    (one : (helpers p.rc).OneCall) {code : Code} (e : martelWith helpers p = some code) (main : FnId) :
    placeWords.Distinct code main := by
  cases e
  simp only [Program.small, Bool.and_eq_true, decide_eq_true_eq] at small
  intro block i op at_ returns
  obtain ⟨n, few, only⟩ := helpers_share_one_return (code := assemble p (martelAllocations p) entryOps (siteOps p.rc) helpers) one
  rcases only at_ returns with ⟨rfl, rfl⟩ | rfl | ⟨f, rfl⟩ | ⟨f, pc, rfl⟩
  · exact placeWords_slow (by omega)
  · have : i < 1 := (List.getElem?_eq_some_iff.mp at_).1
    exact placeWords_start (by omega)
  · exact absurd ((entryOps_quiet _ _).below 0 i op at_ returns) (Nat.not_lt_zero _)
  · simp only [Code.ops, assemble] at at_
    cases site : siteOps p.rc (p.func f) (arrGetD (martelAllocations p) f.toNat default) pc with
    | none => simp [site] at at_
    | some found =>
      obtain ⟨ops, next⟩ := found
      simp only [site, Option.map_some, Option.getD_some] at at_
      have early := siteOps_returns_early site i op at_ returns
      have inside : pc < (p.func f).insts.size := Nat.lt_of_not_le fun past => by
        unfold siteOps arrGetD at site
        rw [dite_eq_right (Nat.not_lt.mpr past)] at site
        cases site
      have known : f.toNat < p.funcs.size := Nat.lt_of_not_le fun past => by
        unfold Program.func arrGetD at inside
        rw [dite_eq_right (Nat.not_lt.mpr past)] at inside
        exact Nat.not_lt_zero _ inside
      have few := of_decide_eq_true (Array.all_eq_true.mp small.2 f.toNat known)
      have same : p.func f = p.funcs[f.toNat] := dite_eq_left known
      rw [same] at inside
      exact placeWords_site (by omega) (by omega) (by omega)

theorem martelCalls_words_distinct {p : Program} (small : p.small = true) {code : Code} (e : martelCalls p = some code) (main : FnId) :
    placeWords.Distinct code main :=
  martelWith_words_distinct (helpers := martelHelpers) small (martelHelpers_one_call p.rc) e main

def heldAt (words : ReturnWords) (block : Spot) (ops : List Op) : Bool :=
  (List.range ops.length).all fun i =>
    !((ops[i]?.map Op.returns).getD false) || decide (words.place (words.word ⟨block, i + 1⟩) = some ⟨block, i + 1⟩)

theorem heldAt_get {words : ReturnWords} {block : Spot} {ops : List Op} (h : heldAt words block ops = true) {i : Nat} {op : Op} (e : ops[i]? = some op)
    (returns : op.returns = true) : words.place (words.word ⟨block, i + 1⟩) = some ⟨block, i + 1⟩ := by
  have lt : i < ops.length := (List.getElem?_eq_some_iff.mp e).1
  have one := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simp only [e, Option.map_some, Option.getD_some, returns, Bool.not_true, Bool.false_or, decide_eq_true_eq] at one
  exact one

def allHeld (words : ReturnWords) (p : Program) (code : Code) (main : FnId) : Bool :=
  heldAt words .start [.call main] && heldAt words .slow code.helpers.slow && (List.range p.funcs.size).all fun f =>
    heldAt words (.entry f.toUInt32) (code.entry f.toUInt32) && (List.range (p.func f.toUInt32).insts.size).all fun pc =>
      heldAt words (.site f.toUInt32 pc) (code.ops main (.site f.toUInt32 pc))

def bent (entry : IrFunc → Allocation → List Op) (site : List Op → List Op)
    (helpers : Option RtStubs → Helpers := martelHelpers) (p : Program) : Option Code :=
  some (assemble p (martelAllocations p) entry (fun func a pc => (siteOps p.rc func a pc).map fun (ops, next) => (site ops, next)) helpers)

theorem siteOps_past (rc : Option RtStubs) (func : IrFunc) (a : Allocation) {pc : Nat} (h : func.insts.size ≤ pc) :
    siteOps rc func a pc = none := by
  unfold siteOps arrGetD
  rw [dite_eq_right (Nat.not_lt.mpr h)]

theorem bent_distinct {words : ReturnWords} {p : Program} {main : FnId} {entry : IrFunc → Allocation → List Op}
    {site : List Op → List Op} {helpers : Option RtStubs → Helpers} {code : Code}
    (e : bent entry site helpers p = some code) (one : (helpers p.rc).OneCall) (outside : (entry {} default).all (!·.returns) = true)
    (held : allHeld words p code main = true) : words.Distinct code main := by
  cases e
  simp only [allHeld, Bool.and_eq_true] at held
  intro block i op at_ returns
  cases block with
  | start => exact heldAt_get held.1.1 at_ returns
  | slow => exact heldAt_get held.1.2 at_ returns
  | rc dec r => exact absurd ((one.rc dec r).below 0 i op at_ returns) (Nat.not_lt_zero _)
  | ctor => exact absurd (one.ctor.below 0 i op at_ returns) (Nat.not_lt_zero _)
  | entry f =>
    by_cases known : f.toNat < p.funcs.size
    · have one := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp held.2 f.toNat (List.mem_range.mpr known)).1
      rw [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one
      exact heldAt_get one at_ returns
    · have empty : p.func f = {} := by unfold Program.func arrGetD; rw [dite_eq_right known]
      have none' : arrGetD (martelAllocations p) f.toNat default = default := by
        unfold arrGetD martelAllocations; rw [dite_eq_right (by simpa using known)]
      have here : (entry {} default)[i]? = some op := by
        have at_ : (entry (p.func f) (arrGetD (martelAllocations p) f.toNat default))[i]? = some op := at_
        rwa [empty, none'] at at_
      have one := List.all_eq_true.mp outside op (List.mem_of_getElem? here)
      rw [returns] at one; cases one
  | site f pc =>
    by_cases inside : pc < (p.func f).insts.size
    · have known : f.toNat < p.funcs.size := by
        apply Classical.byContradiction; intro no
        unfold Program.func arrGetD at inside
        rw [dite_eq_right no] at inside
        exact Nat.not_lt_zero _ inside
      have one := (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp held.2 f.toNat (List.mem_range.mpr known)).2
      rw [show f.toNat.toUInt32 = f from UInt32.ofNat_toNat] at one
      exact heldAt_get (List.all_eq_true.mp one pc (List.mem_range.mpr inside)) at_ returns
    · have none' : siteOps p.rc (p.func f) (arrGetD (martelAllocations p) f.toNat default) pc = none :=
        siteOps_past _ _ _ (Nat.not_lt.mp inside)
      simp [Code.ops, assemble, none'] at at_

theorem martelCalls_bent : bent entryOps id = martelCalls := by
  funext p
  show some (assemble _ _ _ (fun func a pc => (siteOps p.rc func a pc).map fun (ops, next) => (id ops, next)) _) = _
  simp only [id_eq, Option.map_id']
  rfl

end Martel.Semantics
