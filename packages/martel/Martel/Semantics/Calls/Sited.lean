import Martel.Semantics.Calls.Emitted

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

theorem fused_same (func : IrFunc) (pc : Nat) (dst : VReg) : (if pc + 1 < func.insts.size then
      match arrGetD func.insts (pc + 1) .fence with
      | .ret (some (rv, .gpr)) => rv == dst
      | _ => false
    else false) = returnsAtOnce func pc dst := by
  unfold returnsAtOnce arrGetD
  by_cases h : pc + 1 < func.insts.size
  · simp only [h, ite_true, dite_true, Array.getElem?_eq_getElem h]
    split <;> split <;> simp_all
  · simp [h]

theorem fused_and (func : IrFunc) (pc : Nat) (dst : VReg) : (decide (pc + 1 < func.insts.size) &&
      match arrGetD func.insts (pc + 1) .fence with
      | .ret (some (rv, .gpr)) => rv == dst
      | _ => false) = returnsAtOnce func pc dst := by
  rw [← fused_same]
  by_cases h : pc + 1 < func.insts.size
  · simp only [h, decide_true, Bool.true_and, ite_true]
  · simp only [h, decide_false, Bool.false_and, ite_false]

theorem writes_put (a : Allocation) (v : VReg) (r : UInt8) : Writes (storeGprC (arrGetD a.locs v.idx (.spill 0)) r noSpill)
    (match locOf a v with | .reg d => [.mov d r] | .spill off => [.store 4 off r]) fun _ => True := by
  unfold locOf storeGprC
  cases arrGetD a.locs v.idx (.spill 0) with
  | reg d => exact .cast (List.append_nil _) ((Writes.op (.mov d r) rfl).andThen fun _ _ => .pure trivial)
  | spill off => exact .cast (List.append_nil _) ((Writes.op (.store 4 off r) rfl).andThen fun _ _ => .pure trivial)

theorem writes_get (a : Allocation) (v : VReg) (r : UInt8) : Writes (loadGprC (arrGetD a.locs v.idx (.spill 0)) r noSpill)
    (match locOf a v with | .reg _ => [] | .spill off => [.load r 4 off]) fun s => s = match locOf a v with | .reg d => d | .spill _ => r := by
  unfold locOf loadGprC
  cases arrGetD a.locs v.idx (.spill 0) with
  | reg d => exact .pure rfl
  | spill off =>
    have : ((r == gprScratchA) && noSpill == (off : Int)) = false := by
      have : (noSpill == (off : Int)) = false := by unfold noSpill; simp
      rw [this, Bool.and_false]
    dsimp only
    rw [ite_eq_right (by rw [this]; simp)]
    exact .cast (List.append_nil _) ((Writes.op (.load r 4 off) rfl).andThen fun _ _ => .pure rfl)

theorem Writes.branch {c : Prop} [Decidable c] {α : Type} {x y : AsmM α} {ops : List Op} {Q : α → Prop} (yes : c → Writes x ops Q) (no : ¬c → Writes y ops Q) :
    Writes (if c then x else y) ops Q := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem writes_drop (n : Nat) {β : Type} {x : AsmM β} {ops : List Op} {Q : β → Prop} (h : Writes x ops Q) :
    Writes (if ((outgoingBytes n : Nat) : Int) > 0 then do addRI 4 (outgoingBytes n : Nat); x else x) (dropArguments n ++ ops) Q := by
  unfold dropArguments
  by_cases none' : outgoingBytes n = 0
  · rw [ite_eq_right (by omega), ite_eq_left (by simpa using none')]
    exact h
  · rw [ite_eq_left (by omega), ite_eq_right (by simpa using none')]
    exact (Writes.op (.shrink (outgoingBytes n)) rfl).andThen fun _ _ => h

theorem writes_result (func : IrFunc) (a : Allocation) (pc n : Nat) (dst : VReg) (fl : EmitFlags) : Writes (
    let after : AsmM (Nat × Int × Option (Nat × Nat) × EmitFlags) :=
      if dst.isSome = true then
        if (decide (pc + 1 < func.insts.size) && match arrGetD func.insts (pc + 1) .fence with | .ret (some (rv, .gpr)) => rv == dst | _ => false) = true then do
          let epi ← emitRet a (a.needsFp func) none
          pure (pc + 1 + 1, noSpill, epi, fl)
        else do
          let c ← storeGprC (arrGetD a.locs dst.idx (.spill 0)) 0 noSpill
          pure (pc + 1, c, none, fl)
      else pure (pc + 1, noSpill, none, fl)
    if ((outgoingBytes n : Nat) : Int) > 0 then do
      addRI 4 (outgoingBytes n : Nat)
      after
    else after) (dropArguments n ++ (resultOps func a pc dst).1) fun out => out.1 = (resultOps func a pc dst).2 := by
  dsimp only
  have after : Writes (if dst.isSome = true then
        if (decide (pc + 1 < func.insts.size) && match arrGetD func.insts (pc + 1) .fence with | .ret (some (rv, .gpr)) => rv == dst | _ => false) = true then do
          let epi ← emitRet a (a.needsFp func) none
          pure (pc + 1 + 1, noSpill, epi, fl)
        else do
          let c ← storeGprC (arrGetD a.locs dst.idx (.spill 0)) 0 noSpill
          pure (pc + 1, c, none, fl)
      else pure (pc + 1, noSpill, none, fl)) (resultOps func a pc dst).1 fun out => out.1 = (resultOps func a pc dst).2 := by
    rw [fused_and]
    have flip : dst.isNone = !dst.isSome := by simp [VReg.isNone, VReg.isSome, bne]
    unfold resultOps
    rw [flip]
    cases dst.isSome with
    | false => exact .pure rfl
    | true =>
      cases returnsAtOnce func pc dst with
      | true => exact .cast (List.append_nil _) ((writes_ret a _).andThen fun _ _ => .pure rfl)
      | false =>
        have put := writes_put a dst 0
        simp only [Bool.not_true, ite_true]
        rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
        cases loc : locOf a dst with
        | reg r => rw [loc] at put; exact .cast (List.append_nil _) (put.andThen fun _ _ => .pure rfl)
        | spill off => rw [loc] at put; exact .cast (List.append_nil _) (put.andThen fun _ _ => .pure rfl)
  exact writes_drop n after

theorem thunk_kind {rc : Option RtStubs} {inst : Inst} {k : UInt8} (h : rcThunkKind rc inst = some k) : k = 0 ∨ k = 1 := by
  unfold rcThunkKind at h
  split at h <;> simp_all
  split at h <;> simp_all

theorem callable_at {func : IrFunc} (_ok : callable func = true) {pc : Nat} {inst : Inst} (is : arrGetD func.insts pc .fence = inst) (no : inst ≠ .fence) :
    inst ∈ func.insts := by
  unfold arrGetD at is
  split at is
  · rw [← is]; exact Array.getElem_mem _
  · exact absurd is.symm no

theorem callable_classes {func : IrFunc} (ok : callable func = true) {inst : Inst} (mem : inst ∈ func.insts) :
    match inst with
    | .call _ _ _ start len | .indirectCall _ _ _ start len => ∀ k, k < len.toNat → (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).2 = .gpr
    | .tailCall _ start len => len.toNat ≤ 6 ∧ ∀ k, k < len.toNat → (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).2 = .gpr
    | _ => True := by
  unfold callable at ok
  rw [Bool.and_eq_true] at ok
  have := Array.all_eq_true_iff_forall_mem.mp ok.2 inst mem
  have cls : ∀ c : RegClass, (c == .gpr) = true → c = .gpr := by intro c; cases c <;> simp [BEq.beq] <;> decide
  cases inst <;> try trivial
  · exact fun k hk => cls _ (List.all_eq_true.mp this k (List.mem_range.mpr hk))
  · exact fun k hk => cls _ (List.all_eq_true.mp this k (List.mem_range.mpr hk))
  · dsimp only at this ⊢
    rw [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1, fun k hk => cls _ (List.all_eq_true.mp this.2 k (List.mem_range.mpr hk))⟩

theorem writes_count (tagged : Bool) (k r : UInt8) (hk : k = 0 ∨ k = 1) {β : Type} {f : Unit → AsmM β} {Q : β → Prop} (h : Writes (f ()) [] Q) :
    Writes (if tagged = true then do
        testRI r 1
        emitList [0x75, 5]
        callLabel (rtRc + k.toNat * 16 + r.toNat).toUInt32
        f ()
      else do
        callLabel (rtRc + k.toNat * 16 + r.toNat).toUInt32
        f ()) [.callRc tagged (k == 1) r] Q := by
  have num : rtRc + k.toNat * 16 + r.toNat = rtRc + (if (k == 1) = true then 16 else 0) + r.toNat := by rcases hk with rfl | rfl <;> rfl
  rw [num]
  have := (Writes.op (.callRc tagged (k == 1) r) rfl).andThen (f := f) fun _ _ => h
  cases tagged with
  | true =>
    have e : ((Op.callRc true (k == 1) r).emit fun _ => 0) >>= f = (testRI r 1 >>= fun _ => emitList [0x75, 5] >>= fun _ =>
        callLabel (rtRc + (if (k == 1) = true then 16 else 0) + r.toNat).toUInt32 >>= fun _ => f ()) := by
      show ((testRI r 1 >>= fun _ => emitList [0x75, 5] >>= fun _ => callLabel (rtRc + (if (k == 1) = true then 16 else 0) + r.toNat).toUInt32) >>= f) = _
      simp only [bind_assoc]
    rw [e] at this
    exact this
  | false => exact this

theorem writes_site (func : IrFunc) (rc : Option RtStubs) (a : Allocation) (ok : callable func = true) (pc : Nat) {ops : List Op} {next : Nat} (flags : EmitFlags)
    (e : siteOps rc func a pc = some (ops, next)) : Writes (emitOneInst func a rc (a.needsFp func) pc noSpill none flags) ops fun out => out.1 = next := by
  unfold siteOps at e
  unfold emitOneInst
  dsimp only at e ⊢
  cases is : arrGetD func.insts pc .fence with
  | constI64 dst val =>
    rw [is] at e
    dsimp only at e ⊢
    refine .branch (fun fused => ?_) fun fused => ?_
    · have fused : returnsAtOnce func pc dst = true := (fused_same func pc dst).symm.trans fused
      rw [fused] at e
      cases e
      exact (Writes.op (.const 0 val) rfl).andThen fun _ _ => .cast (List.append_nil _) ((writes_ret a _).andThen fun _ _ => .pure rfl)
    · have fused : returnsAtOnce func pc dst = false := Bool.not_eq_true _ ▸ fun h => fused ((fused_same func pc dst).trans h)
      rw [fused, ite_eq_right (by simp)] at e
      unfold locOf at e
      cases loc : arrGetD a.locs dst.idx (.spill 0) with
      | reg r => rw [loc] at e; cases e; exact .cast (List.append_nil _) ((Writes.op (.const r val) rfl).andThen fun _ _ => .pure rfl)
      | spill off =>
        rw [loc] at e
        cases e
        refine (Writes.op (.const gprScratchA val) rfl).andThen fun _ _ => .cast (List.append_nil _) (.andThen (P := fun _ => True) ?_ fun _ _ => .pure rfl)
        exact .cast (List.append_nil _) ((Writes.op (.store 4 off gprScratchA) rfl).andThen fun _ _ => .pure trivial)
  | call dst cls target start len =>
    rw [is] at e
    dsimp only at e ⊢
    cases kind : rcThunkKind rc (.call dst cls target start len) with
    | some k =>
      rw [kind] at e
      dsimp only at e ⊢
      have get := writes_get a (arrGetD func.callArgs start.toNat (VReg.none, .gpr)).1 gprScratchA
      cases loc : locOf a (arrGetD func.callArgs start.toNat (VReg.none, .gpr)).1 with
      | reg r =>
        rw [loc] at e get
        cases e
        refine .cast (List.nil_append _) (get.andThen fun s hs => ?_)
        cases hs
        dsimp only
        refine writes_count (cls == .vec) k r (thunk_kind kind) (f := fun _ => Pure.pure (pc + 1, _, none, _)) ?_
        exact .pure rfl
      | spill off =>
        rw [loc] at e get
        cases e
        refine .cast rfl (get.andThen (bs := [_]) fun s hs => ?_)
        cases hs
        dsimp only
        refine writes_count (cls == .vec) k gprScratchA (thunk_kind kind) (f := fun _ => Pure.pure (pc + 1, _, none, _)) ?_
        exact .pure rfl
    | none =>
      rw [kind] at e
      cases e
      rw [List.append_assoc, List.append_assoc]
      have classes := callable_classes ok (callable_at ok is (by simp))
      refine (writes_arguments func a start len true (fun h => by cases h) classes).andThen fun sa hsa => ?_
      cases hsa
      refine .branch (fun h => ?_) fun h => ?_
      · refine .cast (congrArg (fun o => [o] ++ _) (ite_eq_left h).symm) ((Writes.op .callCtor rfl).andThen fun _ _ => ?_)
        exact writes_result func a pc len.toNat dst _
      · refine .cast (congrArg (fun o => [o] ++ _) (ite_eq_right h).symm) ((Writes.op (.call target) rfl).andThen fun _ _ => ?_)
        exact writes_result func a pc len.toNat dst _
  | indirectCall dst cls target start len =>
    rw [is] at e
    cases e
    dsimp only
    have classes := callable_classes ok (callable_at ok is (by simp))
    unfold locOf
    have flat (o : Op) (as bs cs : List Op) : [o] ++ (as ++ ([.callAt gprScratchC] ++ (bs ++ cs))) = o :: as ++ [.callAt gprScratchC] ++ bs ++ cs := by simp
    cases arrGetD a.locs target.idx (.spill 0) with
    | reg r =>
      refine .cast (flat _ _ _ _) ((Writes.op (.mov gprScratchC r) rfl).andThen fun _ _ => (writes_arguments func a start len true (fun h => by cases h) classes).andThen fun sa hsa => ?_)
      cases hsa
      refine (Writes.op (.callAt gprScratchC) rfl).andThen fun _ _ => ?_
      exact writes_result func a pc len.toNat dst flags
    | spill off =>
      refine .cast (flat _ _ _ _) ((Writes.op (.load gprScratchC 4 off) rfl).andThen fun _ _ => (writes_arguments func a start len true (fun h => by cases h) classes).andThen fun sa hsa => ?_)
      cases hsa
      refine (Writes.op (.callAt gprScratchC) rfl).andThen fun _ _ => ?_
      exact writes_result func a pc len.toNat dst flags
  | tailCall target start len =>
    rw [is] at e
    cases e
    dsimp only
    have classes := callable_classes ok (callable_at ok is (by simp))
    rw [List.append_assoc]
    refine (writes_arguments func a start len false (fun _ => classes.1) classes.2).andThen fun sa _ => (writes_epilogue a _).andThen fun _ _ => ?_
    exact .cast (List.append_nil _) ((Writes.op (.jump target) rfl).andThen fun _ _ => .pure rfl)
  | ret value =>
    rw [is] at e
    dsimp only at e ⊢
    have finish : Writes (do let epi ← emitRet a (a.needsFp func) none; pure (pc + 1, noSpill, epi, flags)) (returnOps func a) fun out => out.1 = pc + 1 :=
      .cast (List.append_nil _) ((writes_ret a _).andThen fun _ _ => .pure rfl)
    cases value with
    | none => cases e; exact finish
    | some v =>
      obtain ⟨v, ty⟩ := v
      cases e
      dsimp only
      have get := writes_get a v 0
      cases loc : locOf a v with
      | reg r =>
        rw [loc] at get
        refine .cast (List.nil_append _) (get.andThen fun s hs => ?_)
        cases hs
        exact (Writes.op (.mov 0 r) rfl).andThen fun _ _ => finish
      | spill off =>
        rw [loc] at get
        refine .cast rfl (get.andThen fun s hs => ?_)
        cases hs
        exact finish
  | _ => rw [is] at e; cases e

end Martel.Semantics
