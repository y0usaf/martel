import Martel.Semantics.Refused
import Martel.Semantics.Calls.Counts
import Martel.Semantics.Calls.Direct

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

theorem loop_keeps {α β : Type} {f : α → β → Id (ForInStep β)} {Holds : List α → β → Prop}
    (step : ∀ before a b, Holds before b → ∃ b', f a b = ForInStep.yield b' ∧ Holds (before ++ [a]) b') :
    ∀ (l before : List α) (b : β), Holds before b → Holds (before ++ l) (forIn (m := Id) l b f)
  | [], before, b, h => by rw [List.append_nil]; exact h
  | a :: l, before, b, h => by
    obtain ⟨b', e, h'⟩ := step before a b h
    have := loop_keeps step l _ b' h'
    rw [List.append_assoc] at this
    rw [List.forIn_cons, e]; exact this

theorem label_agrees (func : IrFunc) (label : UInt32) :
    arrGetD (labelTable func) label.toNat func.insts.size = lastLabel func label := by
  unfold labelTable lastLabel
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, bind_pure]
  refine (loop_keeps (Holds := fun pcs (out : Array Nat) => ∀ label : UInt32, arrGetD out label.toNat func.insts.size =
    pcs.foldl (fun out pc => if func.insts[pc]? == some (.label label) then pc else out) func.insts.size) ?_
    (List.range' 0 func.insts.size) [] #[] (fun _ => rfl) label :)
  intro before pc out h
  have at_ : arrGetD func.insts pc .fence = (func.insts[pc]?).getD .fence := by unfold arrGetD; split <;> simp [*]
  have miss : ∀ label, func.insts[pc]? ≠ some (.label label) →
      arrGetD out label.toNat func.insts.size = (before ++ [pc]).foldl
        (fun out pc => if func.insts[pc]? == some (.label label) then pc else out) func.insts.size := fun label ne => by
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, beq_eq_false_iff_ne.mpr ne]; exact h label
  rw [at_]
  cases e : func.insts[pc]? with
  | none => exact ⟨out, rfl, fun label => miss label (by rw [e]; nofun)⟩
  | some inst =>
    cases inst
    case label id =>
      refine ⟨aset (if out.size ≤ id.toNat then out ++ arrReplicate (id.toNat + 1 - out.size) func.insts.size else out) id.toNat pc,
        by dsimp only [Option.getD_some]; split <;> rfl, fun label => ?_⟩
      by_cases eq : id = label
      · subst eq
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, e, beq_self_eq_true, ite_eq_left rfl, arrGetD_aset_of, ite_eq_left]
        refine ⟨rfl, ?_⟩
        split
        · simp [arrReplicate]; omega
        · omega
      · rw [← miss label (by rw [e]; exact fun h => eq (by cases h; rfl)), arrGetD_aset_of,
          ite_eq_right fun h => eq (UInt32.toNat_inj.mp h.1)]
        unfold arrGetD arrReplicate
        grind
    all_goals exact ⟨out, rfl, fun label => miss label (by rw [e]; nofun)⟩

theorem opens_agree {p : Program} (labels : p.labels = p.funcs.map labelTable) (f : FnId) (start : Array Inst) (back : UInt32) :
    p.opensWith f start back = opensWith (p.func f) start back := by
  have table : arrGetD p.labels f.toNat #[] = labelTable (p.func f) := by
    rw [labels]; unfold Program.func arrGetD
    by_cases h : f.toNat < p.funcs.size
    · simp [h]
    · simp only [Array.size_map, h, dite_false]; simp [labelTable]
  unfold Program.opensWith opensWith
  dsimp only
  rw [table, label_agrees]

theorem counts_agree {p : Program} (labels : p.labels = p.funcs.map labelTable) :
    p.countsAsUsual = countsAsUsual p.funcs p.rc := by
  unfold Program.countsAsUsual countsAsUsual oddCounter
  cases p.rc with
  | none => rfl
  | some stubs =>
    have caller : ∀ kind : UInt8, p.funcs.any (·.insts.any (rcThunkKind (some stubs) · == some kind)) =
        (countCaller p.funcs (some stubs) kind).isSome := fun kind => by
      unfold countCaller; simp
    simp only [caller, opens_agree labels]
    change _ = (Option.or (if opensWith (p.func stubs.inc) (incFunction stubs.mtBss) 0 && _ then _ else _)
      (if opensWith (p.func stubs.dec) (decFunctionStart stubs.mtBss) 1 then _ else _)).isNone
    unfold Program.func
    cases countCaller p.funcs (some stubs) 0 <;> cases countCaller p.funcs (some stubs) 1 <;> split <;> split <;> simp_all

theorem small_agrees (p : Program) : p.small = small {} p.funcs := rfl

theorem accepted_supported {funcs : Array IrFunc} {order : Array Nat} {nRt : Nat} {mainId : UInt32} {mainPlen : UInt8}
    {rodata : ByteArray} {bssLen mainStack : Nat} {names : Array String} {out : ByteArray × Nat × Array FuncStat} {p : Program}
    (accepted : emitProgram funcs order nRt mainId mainPlen p.rc rodata bssLen mainStack names = .ok out)
    (same : p.funcs = onlyEmitted funcs order) (labels : p.labels = p.funcs.map labelTable) :
    p.small = true ∧ p.countsAsUsual = true ∧ EnoughArguments p.funcs p.rc := by
  obtain ⟨small, enough, counts⟩ := emitted_within_limits accepted
  rw [small_agrees, counts_agree labels, same]
  exact ⟨small, counts, enough⟩

theorem branch_stays {taken : Bool} {to : UInt32} {a : Action} (h : (pure (branch taken to) : Eval Action) = .ok a) :
    (∀ f xs, a ≠ .enter f xs) ∧ ∀ f xs, a ≠ .tail f xs := by
  cases h
  cases taken <;> exact ⟨nofun, nofun⟩

theorem accepted_calls_full {p : Program} (enough : EnoughArguments p.funcs p.rc) {f : FnId} {pc : Nat} {m : Memory} {base : Nat}
    {read : ReadReg} {callee : FnId} {args : Array Word} (hf : f.toNat < p.funcs.size) (hpc : pc < (p.func f).insts.size)
    (direct : ∀ dst cls func start len, (p.func f).insts[pc] ≠ .indirectCall dst cls func start len)
    (calls : eval p m base (p.func f).callArgs read (p.func f).insts[pc] = .ok (.enter callee args) ∨
      eval p m base (p.func f).callArgs read (p.func f).insts[pc] = .ok (.tail callee args)) :
    (p.func callee).params.size ≤ args.size := by
  have given := enough f.toNat hf pc (by simpa [Program.func, arrGetD, hf] using hpc)
  have here : arrGetD p.funcs[f.toNat].insts pc .fence = (p.func f).insts[pc] := by simp [Program.func, arrGetD, hf] at hpc ⊢; simp [hpc]
  unfold argumentCounts at given
  rw [here] at given
  generalize (p.func f).insts[pc] = inst at *
  cases inst
  case call dst cls target start len =>
    rcases calls with h | h <;> unfold eval at h <;> dsimp only at h <;> obtain ⟨xs, hx, h⟩ := bind_ok h <;>
      obtain ⟨ys, hy, h⟩ := bind_ok h <;> cases h
    have size := (readArgs_spec _ _ _ _ hx).1
    refine Nat.le_trans (given _ _ rfl _ (List.mem_singleton_self _)) ?_
    unfold rcCallArgs at hy
    split at hy
    · rename_i counting
      split at hy <;> cases hy
      rw [ite_eq_left counting, unpacked_size, Array.size_push, size]
      unfold isRcCall at counting
      split at counting
      · rename_i rc_ stubs dst_ cls_ target_ start_ some_ e; cases e; rw [some_]; simp [packedArguments]
      · cases counting
    · rename_i counting
      cases hy
      rw [ite_eq_right counting, unpacked_size, size]
      simp
  case tailCall target start len =>
    rcases calls with h | h <;> unfold eval at h <;> dsimp only at h <;> obtain ⟨xs, hx, h⟩ := bind_ok h <;> split at h <;> cases h
    have size := (readArgs_spec _ _ _ _ hx).1
    exact Nat.le_trans (given _ _ rfl _ (List.mem_singleton_self _)) (by simp [size])
  case ret v =>
    rcases v with _ | ⟨v, _⟩ <;> rcases calls with h | h <;> first | cases h | (obtain ⟨_, _, h⟩ := bind_ok h; cases h)
  case indirectCall dst cls func start len => exact absurd rfl (direct dst cls func start len)
  all_goals
    exfalso
    rcases calls with h | h <;> unfold eval at h <;> dsimp only at h <;>
    repeat (first | (obtain ⟨_, _, h⟩ := bind_ok h) | exact absurd rfl ((branch_stays h).1 _ _) |
      exact absurd rfl ((branch_stays h).2 _ _) | split at h | cases h)

end Martel.Semantics
