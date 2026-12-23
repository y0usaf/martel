import Martel.Semantics.Calls.Frames
import Martel.Allocate

namespace Martel.Semantics

open Martel.Ir

theorem bind_holds {α β : Type} {P : β → Prop} (Q : α → Prop) {x : Id α} {f : α → Id β} (h : Q x) (k : ∀ a, Q a → P (f a)) : P (x >>= f : Id β) := k x h

def Yields {σ : Type} (P : σ → Prop) (x : Id (ForInStep σ)) : Prop := ∃ t, x = ForInStep.yield t ∧ P t

theorem Yields.of {σ : Type} {P : σ → Prop} {t : σ} (h : P t) : Yields P (pure (ForInStep.yield t)) := ⟨t, rfl, h⟩

theorem list_loop {α σ : Type} (Q : Nat → σ → Prop) {f : α → σ → Id (ForInStep σ)} : ∀ {xs : List α} {n : Nat} {s : σ}, Q n s →
    (∀ n a s, Q n s → Yields (Q (n + 1)) (f a s)) → Q (n + xs.length) (forIn (m := Id) xs s f)
  | [], _, _, h, _ => h
  | a :: xs, n, s, h, k => by
    obtain ⟨t, e, q⟩ := k n a s h
    have := list_loop Q (xs := xs) q k
    rw [List.forIn_cons, show f a s = pure (ForInStep.yield t) from e, List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]
    exact this

theorem array_loop {α σ : Type} (Q : Nat → σ → Prop) {f : α → σ → Id (ForInStep σ)} {xs : Array α} {s : σ} (h : Q 0 s)
    (k : ∀ n a s, Q n s → Yields (Q (n + 1)) (f a s)) : Q xs.size (forIn (m := Id) xs s f) := by
  have := list_loop Q (xs := xs.toList) h k
  rw [Nat.zero_add, Array.length_toList, Array.forIn_toList] at this
  exact this

theorem range_loop {σ : Type} (Q : Nat → σ → Prop) {n : Nat} {f : Nat → σ → Id (ForInStep σ)} {s : σ} (h : Q 0 s)
    (k : ∀ i s, Q i s → Yields (Q (i + 1)) (f i s)) : Q n (forIn (m := Id) [:n] s f) := by
  have go : ∀ (n i : Nat) (s : σ), Q i s → Q (i + n) (forIn (m := Id) (List.range' i n 1) s f) := by
    intro n
    induction n with
    | zero => exact fun _ _ h => h
    | succ n ih =>
      intro i s h
      obtain ⟨t, e, q⟩ := k i s h
      rw [List.range'_succ, List.forIn_cons, show f i s = pure (ForInStep.yield t) from e, show i + (n + 1) = i + 1 + n by omega]
      exact ih _ _ q
  have := go n 0 s h
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simpa [Std.Legacy.Range.size] using this

theorem alignUp_mod (x : Nat) {a : Nat} : alignUp x a % a = 0 := by unfold alignUp; exact Nat.mul_mod_left _ _

theorem alignUp_64 (x : Nat) : x ≤ alignUp x 64 ∧ alignUp x 64 ≤ x + 63 ∧ alignUp x 64 % 64 = 0 := by unfold alignUp; omega
theorem alignUp_16 (x : Nat) : x ≤ alignUp x 16 ∧ alignUp x 16 ≤ x + 15 ∧ alignUp x 16 % 16 = 0 := by unfold alignUp; omega
theorem alignUp_8 (x : Nat) : x ≤ alignUp x 8 ∧ alignUp x 8 ≤ x + 7 ∧ alignUp x 8 % 8 = 0 := by unfold alignUp; omega

def Takes (cls : RegClass) (n : Nat) (a b : SpillState) : Prop :=
  match cls with
  | .vec => b.gslots = a.gslots ∧ b.cursor ≤ alignUp a.cursor 64 + 64 * n
  | .mask => b.gslots = a.gslots ∧ b.cursor ≤ alignUp a.cursor 8 + 8 * n
  | .gpr => b.cursor = a.cursor ∧ b.gslots ≤ a.gslots + n

theorem Takes.same (cls : RegClass) (n : Nat) {a b : SpillState} (c : b.cursor = a.cursor) (g : b.gslots = a.gslots) : Takes cls n a b := by
  have := alignUp_64 a.cursor
  have := alignUp_8 a.cursor
  cases cls <;> unfold Takes <;> dsimp only <;> omega

theorem Takes.trans {cls : RegClass} {n k : Nat} {a b c : SpillState} (h : Takes cls n a b) (h' : Takes cls k b c) : Takes cls (n + k) a c := by
  cases cls with
  | gpr => unfold Takes at *; dsimp only at *; omega
  | vec | mask => unfold Takes at *; dsimp only at *; unfold alignUp at *; omega

theorem Takes.more {cls : RegClass} {n k : Nat} {a b : SpillState} (h : Takes cls n a b) (le : n ≤ k) : Takes cls k a b := by
  cases cls <;> unfold Takes at * <;> dsimp only at * <;> omega

theorem alloc_grows (st : SpillState) (cls : RegClass) (s e : Nat) (pref : Loc) : Takes cls 1 st (st.alloc cls s e pref).2 := by
  cases cls with
  | vec => exact ⟨rfl, Nat.le_refl _⟩
  | mask => exact ⟨rfl, Nat.le_refl _⟩
  | gpr =>
    unfold SpillState.alloc
    dsimp only
    generalize (if s == 0 then none else _ : Option Nat) = p
    cases p with
    | none => exact ⟨rfl, Nat.le_refl _⟩
    | some p => exact ⟨rfl, Nat.le_succ _⟩

theorem release_same (s : Nat) : ∀ (n : Nat) (st : SpillState) (i : Nat), (releaseSpills s n st i).cursor = st.cursor ∧ (releaseSpills s n st i).gslots = st.gslots
  | 0, _, _ => ⟨rfl, rfl⟩
  | n + 1, st, i => by
    unfold releaseSpills
    split
    · exact ⟨rfl, rfl⟩
    · split
      · exact release_same s n _ _
      · exact release_same s n _ _

theorem lsGo_grows (info : Array VInfo) (intervals : Array Nat) (cls : RegClass) (anyClob hasShift : Bool) (clobG clobS : Array Bool) (calleeMask allGpr : UInt64) (i : Nat) (active : Array Act)
    (usedMask : UInt64) (minEnd : Nat) (sp : SpillState) (locs : Array Loc) (usedCallee : UInt32) :
    Takes cls (intervals.size - i) sp (lsGo info intervals cls anyClob hasShift clobG clobS calleeMask allGpr i active usedMask minEnd sp locs usedCallee).1 := by
  generalize left : intervals.size - i = n
  induction n generalizing i active usedMask minEnd sp locs usedCallee with
  | zero =>
    unfold lsGo
    rw [dite_eq_right (by omega)]
    exact .same _ _ rfl rfl
  | succ n ih =>
    unfold lsGo
    rw [dite_eq_left (by omega)]
    dsimp only
    generalize hq : (if (cls == .gpr && !sp.active.isEmpty && _) = true then _ else sp : SpillState) = q
    have first : Takes cls 0 sp q := by
      rw [← hq]
      split
      · exact .same _ _ (release_same _ _ _ _).1 (release_same _ _ _ _).2
      · exact .same _ _ rfl rfl
    have next (n' : i + 1 ≤ intervals.size) : intervals.size - (i + 1) = n := by omega
    have lt : i + 1 ≤ intervals.size := by omega
    generalize chooseReg _ _ _ _ = chosen
    split
    · exact (first.trans (ih _ _ _ _ _ _ _ (next lt))).more (by rw [Nat.zero_add]; exact Nat.le_succ n)
    · split
      · exact (first.trans ((alloc_grows ..).trans (ih _ _ _ _ _ _ _ (next lt)))).more (Nat.le_of_eq (by rw [Nat.zero_add, Nat.add_comm]))
      · exact (first.trans ((alloc_grows ..).trans (ih _ _ _ _ _ _ _ (next lt)))).more (Nat.le_of_eq (by rw [Nat.zero_add, Nat.add_comm]))

theorem size_aset' {α : Type} (a : Array α) (i : Nat) (v : α) : (aset a i v).size = a.size := by unfold aset; split <;> simp

theorem tieSift_size (info : Array VInfo) (v : Nat) : ∀ (j : Nat) (a : Array Nat), (tieSift info v a j).size = a.size
  | 0, a => size_aset' _ _ _
  | j + 1, a => by
    unfold tieSift
    dsimp only
    split
    · exact (tieSift_size info v j _).trans (size_aset' _ _ _)
    · exact size_aset' _ _ _

theorem tieSort_size (info : Array VInfo) (rs : Array Nat) : (tieSort info rs).size = rs.size := by
  unfold tieSort
  have : ∀ (n : Nat) (f : (i : Nat) → i < n → Array Nat → Array Nat), (∀ i h a, (f i h a).size = a.size) → ∀ a, (n.fold f a).size = a.size := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro f h a
      rw [Nat.fold_succ, h]
      exact ih _ (fun i lt a => h _ _ a) a
  refine this _ _ (fun i h a => ?_) rs
  split
  · exact tieSift_size _ _ _ _
  · rfl

theorem sum_aset {a : Array Nat} {i x : Nat} : (aset a i x).toList.sum ≤ a.toList.sum + x - arrGetD a i 0 ∧ arrGetD a i 0 ≤ a.toList.sum := by
  unfold aset arrGetD
  split
  · rename_i h
    obtain ⟨xs⟩ := a
    have h : i < xs.length := h
    show (xs.set i x).sum ≤ xs.sum + x - xs[i] ∧ xs[i] ≤ xs.sum
    have : ∀ (xs : List Nat) (i : Nat) (h : i < xs.length), (xs.set i x).sum + xs[i] = xs.sum + x := by
      intro xs
      induction xs with
      | nil => exact fun i h => absurd h (Nat.not_lt_zero _)
      | cons y ys ih =>
        intro i h
        cases i with
        | zero => simp; omega
        | succ i => have := ih i (by simpa using h); simp; omega
    have got := this xs i h
    have small : ∀ (xs : List Nat) (i : Nat) (h : i < xs.length), xs[i] ≤ xs.sum := by
      intro xs
      induction xs with
      | nil => exact fun i h => absurd h (Nat.not_lt_zero _)
      | cons y ys ih =>
        intro i h
        cases i with
        | zero => simp
        | succ i => have := ih i (by simpa using h); simp; omega
    have := small xs i h
    omega
  · omega

def Slim (n : Nat) (r : Id (Array Nat × Array Nat)) : Prop := Array.size (Prod.snd r) ≤ n

theorem csr_size (n : Nat) (pairs : Array Nat) : (csrGroup n pairs).2.size ≤ pairs.size := by
  unfold csrGroup
  show Slim pairs.size _
  unfold Id.run
  extract_lets zero
  refine bind_holds (fun c : Array Nat => c.toList.sum ≤ pairs.size) ?_ fun c hc => ?_
  · refine array_loop (fun k (c : Array Nat) => c.toList.sum ≤ k) ?_ fun k p c hc => ?_
    · show (Array.replicate (n + 1) 0).toList.sum ≤ 0
      simp
    · dsimp only
      split
      · refine .of ?_
        have := @sum_aset c (pairK p + 1) (arrGetD c (pairK p + 1) 0 + 1)
        omega
      · exact .of (Nat.le_succ_of_le hc)
  refine bind_holds (fun d : Array Nat => (d.toList.drop n).sum ≤ pairs.size) ?_ fun d hd => ?_
  · refine range_loop (fun i (d : Array Nat) => (d.toList.drop i).sum ≤ pairs.size) hc fun i d hd => .of ?_
    obtain ⟨xs⟩ := d
    have hd : (xs.drop i).sum ≤ pairs.size := hd
    unfold aset
    split
    · rename_i h
      have h : i + 1 < xs.length := h
      show ((xs.set (i + 1) _).drop (i + 1)).sum ≤ _
      rw [List.drop_set, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self]
      rw [List.drop_eq_getElem_cons (show i < xs.length by omega), List.drop_eq_getElem_cons h] at hd
      rw [List.drop_eq_getElem_cons h, List.set_cons_zero]
      have e1 : arrGetD ⟨xs⟩ (i + 1) 0 = xs[i + 1] := by unfold arrGetD; exact dite_eq_left h
      have e2 : arrGetD ⟨xs⟩ i 0 = xs[i] := by unfold arrGetD; exact dite_eq_left (show i < xs.length by omega)
      rw [e1, e2]
      simp only [List.sum_cons] at hd ⊢
      omega
    · rw [← List.drop_drop] 
      show ((xs.drop i).drop 1).sum ≤ _
      cases h : xs.drop i with
      | nil => simp
      | cons x ys => rw [h] at hd; simp at hd ⊢; omega
  have small : arrGetD d n 0 ≤ pairs.size := by
    unfold arrGetD
    split
    · rename_i h
      rw [List.drop_eq_getElem_cons (show n < d.toList.length from h), List.sum_cons] at hd
      rw [← Array.getElem_toList h]
      omega
    · omega
  extract_lets vals
  refine bind_holds (fun s : Array Nat × Array Nat => s.2.size ≤ pairs.size) ?_ fun s hs => hs
  refine array_loop (fun _ (s : Array Nat × Array Nat) => s.2.size ≤ pairs.size) ?_ fun _k p s hs => ?_
  · show (Array.replicate (arrGetD d n 0) 0).size ≤ _
    rw [Array.size_replicate]
    exact small
  · dsimp only
    split
    · exact .of (by rw [size_aset']; exact hs)
    · exact .of hs

structure Fit (stack regs : Nat) (a : Id Allocation) : Prop where
  round : Allocation.frameBytes a % 8 = 0
  data : alignUp stack 8 ≤ Allocation.frameBytes a
  small : Allocation.frameBytes a ≤ stack + 128 * regs + 133
  few : (Allocation.usedCalleeGprs a).size ≤ 6

theorem class_loop {α β : Type} {n : Nat} {f : RegClass → α × β × SpillState → Id (ForInStep (α × β × SpillState))} {some' : Bool} {a : α} {b : β}
    (k : ∀ cls s, Yields (fun t => Takes cls n s.2.2 t.2.2) (f cls s)) :
    (fun s : α × β × SpillState => s.2.2.cursor ≤ 72 * n ∧ s.2.2.gslots ≤ n)
      (forIn (m := Id) (if some' = true then #[RegClass.vec, .mask, .gpr] else #[.gpr]) (a, b, ({} : SpillState)) f) := by
  cases some' with
  | false =>
    obtain ⟨t, e, h⟩ := k .gpr (a, b, {})
    rw [ite_eq_right (by decide), ← Array.forIn_toList]
    show (fun s : α × β × SpillState => s.2.2.cursor ≤ 72 * n ∧ s.2.2.gslots ≤ n) (forIn (m := Id) [RegClass.gpr] _ f)
    rw [List.forIn_cons, show f .gpr (a, b, {}) = pure (ForInStep.yield t) from e]
    show t.2.2.cursor ≤ 72 * n ∧ t.2.2.gslots ≤ n
    have h1 : t.2.2.cursor = 0 := h.1
    have h2 : t.2.2.gslots ≤ 0 + n := h.2
    omega
  | true =>
    obtain ⟨t, e, h⟩ := k .vec (a, b, {})
    obtain ⟨u, e', h'⟩ := k .mask t
    obtain ⟨v, e'', h''⟩ := k .gpr u
    rw [ite_eq_left rfl, ← Array.forIn_toList]
    show (fun s : α × β × SpillState => s.2.2.cursor ≤ 72 * n ∧ s.2.2.gslots ≤ n) (forIn (m := Id) [RegClass.vec, .mask, .gpr] _ f)
    rw [List.forIn_cons, show f .vec (a, b, {}) = pure (ForInStep.yield t) from e]
    show (fun s : α × β × SpillState => s.2.2.cursor ≤ 72 * n ∧ s.2.2.gslots ≤ n) (forIn (m := Id) [RegClass.mask, .gpr] _ f)
    rw [List.forIn_cons, show f .mask t = pure (ForInStep.yield u) from e']
    show (fun s : α × β × SpillState => s.2.2.cursor ≤ 72 * n ∧ s.2.2.gslots ≤ n) (forIn (m := Id) [RegClass.gpr] _ f)
    rw [List.forIn_cons, show f .gpr u = pure (ForInStep.yield v) from e'']
    show v.2.2.cursor ≤ 72 * n ∧ v.2.2.gslots ≤ n
    have a1 : t.2.2.gslots = 0 := h.1
    have a2 : t.2.2.cursor ≤ alignUp 0 64 + 64 * n := h.2
    have b1 : u.2.2.gslots = t.2.2.gslots := h'.1
    have b2 : u.2.2.cursor ≤ alignUp t.2.2.cursor 8 + 8 * n := h'.2
    have c1 : v.2.2.cursor = u.2.2.cursor := h''.1
    have c2 : v.2.2.gslots ≤ u.2.2.gslots + n := h''.2
    unfold alignUp at a2 b2
    omega

theorem allocate_fits (rc : Option RtStubs) (func : IrFunc) : Fit func.stackBytes.toNat func.nVRegs (allocate rc func) := by
  unfold allocate
  unfold Id.run
  extract_lets nV nI hasVec hasMask needVec info gi vi
  refine bind_holds (fun _ => True) trivial fun s0 _ => ?_
  extract_lets s1 _info1 _s2 _gi1 vi1 main sc info2 lbl any shift nb live mid
  have ends : ∀ a b c d e f g h, Fit func.stackBytes.toNat func.nVRegs (main a b c d e f g h) := by
    intro a info b c d e f g
    unfold main
    refine bind_holds (fun s : Array Loc × UInt32 × SpillState => s.2.2.cursor ≤ 72 * nV ∧ s.2.2.gslots ≤ nV) (class_loop fun cls s => ?_) fun s ⟨hc, hg⟩ => ?_
    · split
      · exact .of (.same _ _ rfl rfl)
      refine bind_holds (fun t : Array Loc × SpillState × Array Nat => ∃ k, Takes cls k s.2.2 t.2.1 ∧ k + t.2.2.size ≤ nV) ?_ fun t ⟨k, took, few⟩ => ?_
      · refine range_loop (fun i (t : Array Loc × SpillState × Array Nat) => ∃ k, Takes cls k s.2.2 t.2.1 ∧ k + t.2.2.size ≤ i) ⟨0, .same _ _ rfl rfl, Nat.le_refl _⟩ fun i t ⟨k, took, few⟩ => ?_
        dsimp only
        split
        · split
          · exact .of ⟨k + 1, took.trans (alloc_grows ..), by show k + 1 + t.2.2.size ≤ _; omega⟩
          · exact .of ⟨k, took, by rw [Array.size_push]; omega⟩
        · exact .of ⟨k, took, by show k + t.2.2.size ≤ _; omega⟩
      · refine .of ?_
        refine (took.trans (lsGo_grows ..)).more ?_
        have := csr_size (nI + 1) t.2.2
        rw [tieSort_size]
        omega
    · extract_lets locs _p used sp callee align vbase out
      have done : ∀ a b, Fit func.stackBytes.toNat func.nVRegs (out a b) := by
        intro a b
        have b1 := alignUp_8 func.stackBytes.toNat
        have hc : sp.cursor ≤ 72 * nV := hc
        have hg : sp.gslots ≤ nV := hg
        have v1 : alignUp func.stackBytes.toNat 8 ≤ vbase ∧ vbase ≤ alignUp func.stackBytes.toNat 8 + sp.gslots * 8 + 63 := by
          have h64 := alignUp_64 (alignUp func.stackBytes.toNat 8 + sp.gslots * 8)
          have h8 := alignUp_8 (alignUp func.stackBytes.toNat 8 + sp.gslots * 8)
          show _ ≤ (if sp.cursor > 0 then alignUp (alignUp func.stackBytes.toNat 8 + sp.gslots * 8) (if sp.hasVecSpill = true then 64 else 8) else alignUp func.stackBytes.toNat 8 + sp.gslots * 8) ∧ (if sp.cursor > 0 then alignUp (alignUp func.stackBytes.toNat 8 + sp.gslots * 8) (if sp.hasVecSpill = true then 64 else 8) else alignUp func.stackBytes.toNat 8 + sp.gslots * 8) ≤ _
          split
          · split <;> omega
          · omega
        have v2 : vbase + sp.cursor ≤ alignUp (vbase + sp.cursor) align ∧ alignUp (vbase + sp.cursor) align ≤ vbase + sp.cursor + 63 ∧ alignUp (vbase + sp.cursor) align % 8 = 0 := by
          have h64 := alignUp_64 (vbase + sp.cursor)
          have h16 := alignUp_16 (vbase + sp.cursor)
          show _ ≤ alignUp _ (if sp.hasVecSpill = true then 64 else 16) ∧ alignUp _ (if sp.hasVecSpill = true then 64 else 16) ≤ _ ∧ alignUp _ (if sp.hasVecSpill = true then 64 else 16) % 8 = 0
          split <;> omega
        have : nV = func.nVRegs := rfl
        exact ⟨v2.2.2, by show _ ≤ alignUp (vbase + sp.cursor) align; omega, by show alignUp (vbase + sp.cursor) align ≤ _; omega, by show callee.size ≤ 6; exact Nat.le_trans (Array.size_filter_le ..) (by decide)⟩
      split
      · refine bind_holds (fun _ => True) trivial fun _ _ => ?_
        exact bind_holds (fun _ => True) trivial fun locs _ => done () locs
      · exact done () _
  have middle : ∀ a b c d, Fit func.stackBytes.toNat func.nVRegs (mid a b c d) := by
    intro a b c d
    unfold mid
    split <;> exact ends () _ _ _ _ _ _ _
  split
  · split
    · exact bind_holds (fun _ => True) trivial fun edges _ => middle () _ _ _
    · exact middle () _ _ _
  · split <;> exact ends () _ _ _ _ _ _ _

end Martel.Semantics
