import Martel.Semantics.Preserve.Relation

namespace Martel.Semantics

open Martel.Ir

theorem arrGetD_aset_of {α : Type} (xs : Array α) (i j : Nat) (x d : α) :
    arrGetD (aset xs i x) j d = if i = j ∧ i < xs.size then x else arrGetD xs j d := by
  unfold arrGetD aset
  grind

theorem size_aset {α : Type} (xs : Array α) (i : Nat) (x : α) : (aset xs i x).size = xs.size := by
  unfold aset
  split <;> simp

theorem clean_iff {o : Owners} : Clean o ↔ 0 < o.size ∧ held o 0 = 0 := by
  unfold Clean rejected held arrGetD
  by_cases h : 0 < o.size <;> simp [h]

theorem not_clean_reject (o : Owners) : ¬Clean (rejectOwners o) := by
  rw [clean_iff]
  rintro ⟨size, zero⟩
  rw [rejectOwners, size_aset] at size
  rw [rejectOwners, held, arrGetD_aset_of, ite_eq_left ⟨rfl, size⟩] at zero
  exact absurd zero (by decide)

theorem held_of_arrGetD {o : Owners} {c x d : Nat} (h : arrGetD o c d = x) (ne : x ≠ d) : c < o.size ∧ held o c = x := by
  unfold held arrGetD at *
  grind

def Grows (o o' : Owners) : Prop := ∀ c, held o c ≠ 0 → held o' c = held o c

theorem Grows.refl (o : Owners) : Grows o o := fun _ _ => rfl

theorem Grows.trans {a b c : Owners} (h : Grows a b) (k : Grows b c) : Grows a c :=
  fun i ne => (k i (by rw [h i ne]; exact ne)).trans (h i ne)

theorem Owns.grow {cells : Array Nat} {o o' : Owners} {v : VReg} (h : Owns cells o v) (g : Grows o o') : Owns cells o' v :=
  ⟨h.usable, fun c hc => by rw [g c (by rw [h.held c hc]; omega), h.held c hc]⟩

theorem claimCell_clean {v c : Nat} {o : Owners} (pos : c ≠ 0) (h : Clean (claimCell v c o)) :
    Clean o ∧ Grows o (claimCell v c o) ∧ held (claimCell v c o) c = v + 1 := by
  unfold claimCell at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i e
    have := held_of_arrGetD (by simpa using e) (by omega)
    simp only [e, ite_true]
    exact ⟨h, Grows.refl _, this.2⟩
  · rename_i no
    split at h
    · rename_i e
      have := held_of_arrGetD (by simpa using e) (by omega)
      simp only [no, e, ite_true, Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · rw [clean_iff, size_aset, held, arrGetD_aset_of, ite_eq_right (by omega)] at h
        exact clean_iff.mpr h
      · intro i ne
        rw [held, arrGetD_aset_of, ite_eq_right (fun ⟨e, _⟩ => ne (e ▸ this.2))]
        rfl
      · rw [held, arrGetD_aset_of, ite_eq_left ⟨rfl, this.1⟩]
    · exact absurd h (not_clean_reject _)

theorem releaseCell_clean {v c : Nat} {o : Owners} (pos : c ≠ 0) (h : Clean (releaseCell v c o)) :
    Clean o ∧ (held o c = 0 ∨ held o c = v + 1) ∧ held (releaseCell v c o) c = 0 ∧
      ∀ i, i ≠ c → held (releaseCell v c o) i = held o i := by
  unfold releaseCell at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i e
    have := held_of_arrGetD (by simpa using e) (by omega)
    simp only [e, ite_true]
    exact ⟨h, .inl this.2, this.2, fun _ _ => trivial⟩
  · rename_i no
    split at h
    · rename_i e
      have := held_of_arrGetD (by simpa using e) (by omega)
      simp only [no, e, ite_true, Bool.false_eq_true, ite_false]
      refine ⟨?_, .inr this.2, ?_, ?_⟩
      · rw [clean_iff, size_aset, held, arrGetD_aset_of, ite_eq_right (by omega)] at h
        exact clean_iff.mpr h
      · rw [held, arrGetD_aset_of, ite_eq_left ⟨rfl, this.1⟩]
      · intro i ne
        rw [held, arrGetD_aset_of, ite_eq_right (fun ⟨e, _⟩ => ne e.symm)]
        rfl
    · exact absurd h (not_clean_reject _)

theorem overClaim_clean {v : Nat} : ∀ (n c : Nat) {o : Owners}, c ≠ 0 → Clean (overCells (claimCell v) c n o) →
    Clean o ∧ Grows o (overCells (claimCell v) c n o) ∧ ∀ i ∈ List.range' c n, held (overCells (claimCell v) c n o) i = v + 1
  | 0, _, o, _, h => ⟨h, Grows.refl _, by simp⟩
  | n + 1, c, o, pos, h => by
    obtain ⟨h1, g1, all⟩ := overClaim_clean n (c + 1) (by omega) h
    obtain ⟨h2, g2, one⟩ := claimCell_clean pos h1
    refine ⟨h2, g2.trans g1, ?_⟩
    intro i hi
    rw [List.range'_succ, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact (g1 i (by rw [one]; omega)).trans one
    · exact all i hi

theorem overRelease_clean {v : Nat} : ∀ (n c : Nat) {o : Owners}, c ≠ 0 → Clean (overCells (releaseCell v) c n o) →
    Clean o ∧ (∀ i ∈ List.range' c n, (held o i = 0 ∨ held o i = v + 1) ∧ held (overCells (releaseCell v) c n o) i = 0) ∧
      ∀ i, i ∉ List.range' c n → held (overCells (releaseCell v) c n o) i = held o i
  | 0, _, o, _, h => ⟨h, by simp, fun _ _ => rfl⟩
  | n + 1, c, o, pos, h => by
    obtain ⟨h1, all, rest⟩ := overRelease_clean n (c + 1) (by omega) h
    obtain ⟨h2, was, now, other⟩ := releaseCell_clean pos h1
    refine ⟨h2, ?_, ?_⟩
    · intro i hi
      rw [List.range'_succ, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨was, (rest i (by simp [List.mem_range']; omega)).trans now⟩
      · have ne : i ≠ c := by simp [List.mem_range'] at hi; omega
        rw [← other i ne]
        exact all i hi
    · intro i hi
      rw [List.range'_succ, List.mem_cons, not_or] at hi
      exact (rest i hi.2).trans (other i hi.1)

def Positive (cells : Array Nat) : Prop := ∀ v, codeOf cells v ≠ badCell → 2 ≤ codeOf cells v

theorem overVReg_eq (cells : Array Nat) (f : Nat → Nat → Owners → Owners) (v : VReg) (o : Owners) :
    overVReg cells f v o = if codeOf cells v = badCell then rejectOwners o
      else if codeOf cells v % 2 = 0 then f v.idx (codeOf cells v / 2) o else overCells (f v.idx) (codeOf cells v / 2) 8 o := by
  unfold overVReg codeOf
  dsimp only
  by_cases bad : arrGetD cells v.idx badCell = badCell
  · simp only [bad, beq_self_eq_true, ite_true]
  · by_cases even : arrGetD cells v.idx badCell % 2 = 0 <;> simp only [beq_iff_eq, bad, even, ite_true, ite_false]

theorem claim_clean {cells : Array Nat} {v : VReg} {o : Owners} (pos : Positive cells) (h : Clean (overVReg cells claimCell v o)) :
    Clean o ∧ Grows o (overVReg cells claimCell v o) ∧ Owns cells (overVReg cells claimCell v o) v := by
  have p := pos v
  rw [overVReg_eq] at h ⊢
  by_cases bad : codeOf cells v = badCell
  · simp only [bad, ite_true] at h
    exact absurd h (not_clean_reject _)
  · have p := p bad
    simp only [bad, ite_false] at h ⊢
    by_cases even : codeOf cells v % 2 = 0
    · simp only [even, ite_true] at h ⊢
      obtain ⟨a, b, c⟩ := claimCell_clean (by omega) h
      exact ⟨a, b, bad, by simpa [codeCells, even] using c⟩
    · simp only [even, ite_false] at h ⊢
      obtain ⟨a, b, c⟩ := overClaim_clean 8 _ (by omega) h
      exact ⟨a, b, bad, by simpa only [codeCells, even, ite_false] using c⟩

theorem release_clean {cells : Array Nat} {v : VReg} {o : Owners} (pos : Positive cells) (h : Clean (overVReg cells releaseCell v o)) :
    Clean o ∧ codeOf cells v ≠ badCell ∧
      (∀ c ∈ codeCells (codeOf cells v), held o c = 0 ∨ held o c = v.idx + 1) ∧
      ∀ c, c ∉ codeCells (codeOf cells v) → held (overVReg cells releaseCell v o) c = held o c := by
  have p := pos v
  rw [overVReg_eq] at h ⊢
  by_cases bad : codeOf cells v = badCell
  · simp only [bad, ite_true] at h
    exact absurd h (not_clean_reject _)
  · have p := p bad
    simp only [bad, ite_false] at h ⊢
    by_cases even : codeOf cells v % 2 = 0
    · simp only [even, ite_true] at h ⊢
      obtain ⟨a, b, _, d⟩ := releaseCell_clean (by omega) h
      exact ⟨a, bad, by simpa [codeCells, even] using b, by simpa [codeCells, even] using d⟩
    · simp only [even, ite_false] at h ⊢
      obtain ⟨a, b, d⟩ := overRelease_clean 8 _ (by omega) h
      simp only [codeCells, even, ite_false]
      exact ⟨a, bad, fun c hc => (b c hc).1, d⟩

theorem requireFree_clean {c : Nat} {o : Owners} (h : Clean (requireFree c o)) : requireFree c o = o ∧ held o c = 0 := by
  unfold requireFree at h ⊢
  split at h
  · rename_i e
    exact ⟨by simp only [e, ite_true], (held_of_arrGetD (by simpa using e) (by decide)).2⟩
  · exact absurd h (not_clean_reject _)

theorem requireFreeList_clean : ∀ (cs : List Nat) {o : Owners}, Clean (requireFreeList cs o) →
    requireFreeList cs o = o ∧ ∀ c ∈ cs, held o c = 0
  | [], _, _ => ⟨rfl, by simp⟩
  | c :: cs, o, h => by
    obtain ⟨e, all⟩ := requireFreeList_clean cs h
    rw [requireFreeList, e] at h
    obtain ⟨e1, one⟩ := requireFree_clean h
    rw [e1] at e all
    exact ⟨by rw [requireFreeList, e1, e], by simpa using ⟨one, all⟩⟩

theorem mergeGo_clean (a : Owners) (i : Nat) (o : Owners) (size : a.size = o.size) (h : Clean (mergeGo a i o)) :
    Grows o (mergeGo a i o) ∧ ∀ j, i ≤ j → held a j ≠ 0 → held (mergeGo a i o) j = held a j := by
  fun_induction mergeGo a i o with
  | case1 i o lt x zero ih =>
    obtain ⟨g, all⟩ := ih size h
    refine ⟨g, fun j hj ne => all j ?_ ne⟩
    rcases Nat.lt_or_eq_of_le hj with l | rfl
    · exact l
    · exact absurd (by simpa [held, arrGetD, lt] using zero) ne
  | case2 i o lt x _ y same ih =>
    obtain ⟨g, all⟩ := ih size h
    have at_i : held o i = held a i := by simpa [held, arrGetD, lt, x, y] using same
    refine ⟨g, fun j hj ne => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with l | rfl
    · exact all j l ne
    · rw [g i (by rw [at_i]; exact ne), at_i]
  | case3 i o lt x zero y _ free ih =>
    obtain ⟨g, all⟩ := ih (by rw [size_aset, size]) h
    have at_i : held a i = x := by simp [held, arrGetD, lt, x]
    have set_i : held (aset o i x) i = x := by rw [held, arrGetD_aset_of, ite_eq_left ⟨rfl, size ▸ lt⟩]
    have ne0 : x ≠ 0 := by simpa using zero
    refine ⟨fun c ne => ?_, fun j hj ne => ?_⟩
    · have : i ≠ c := by rintro rfl; exact ne (by simpa [y, held] using free)
      have e : held (aset o i x) c = held o c := by rw [held, arrGetD_aset_of, ite_eq_right (fun e => this e.1)]; rfl
      rw [g c (by rw [e]; exact ne), e]
    · rcases Nat.lt_or_eq_of_le hj with l | rfl
      · exact all j l ne
      · rw [g i (by rw [set_i]; exact ne0), set_i, at_i]
  | case4 => exact absurd h (not_clean_reject _)
  | case5 i o ge =>
    refine ⟨Grows.refl _, fun j hj ne => absurd ?_ ne⟩
    simp only [held, arrGetD]
    rw [dite_eq_right_iff]
    omega

theorem size_mergeGo (a : Owners) (i : Nat) (o : Owners) : (mergeGo a i o).size = o.size := by
  fun_induction mergeGo a i o with
  | case1 _ _ _ _ _ ih | case2 _ _ _ _ _ _ _ ih => exact ih
  | case3 _ _ _ _ _ _ _ _ ih => rw [ih, size_aset]
  | case4 => exact size_aset _ _ _
  | case5 => rfl

theorem Grows.clean {a o : Owners} (g : Grows a o) (h : Clean o) (size : 0 < a.size) : Clean a := by
  rw [clean_iff] at h ⊢
  refine ⟨size, Classical.byContradiction fun ne => ?_⟩
  exact ne ((g 0 ne).symm.trans h.2)

theorem ownersEqGo_held {a b : Owners} : ∀ (n i : Nat), ownersEqGo a b i n = true → ∀ j, i ≤ j → j < i + n → held a j = held b j
  | 0, _, _, _, _, _ => by omega
  | n + 1, i, h, j, lo, hi => by
    rw [ownersEqGo, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_or_eq_of_le lo with l | rfl
    · exact ownersEqGo_held n (i + 1) h.2 j l (by omega)
    · exact h.1

theorem ownersEq_eq {a b : Owners} (h : ownersEq a b = true) : a = b := by
  rw [ownersEq, Bool.and_eq_true, beq_iff_eq] at h
  apply Array.ext h.1
  intro i ha hb
  have := ownersEqGo_held a.size 0 h.2 i (by omega) (by omega)
  simpa [held, arrGetD, ha, hb] using this

theorem foldClaim_clean {cells : Array Nat} (pos : Positive cells) : ∀ (vs : List VReg) {o : Owners},
    Clean (vs.foldl (fun o v => overVReg cells claimCell v o) o) →
    Clean o ∧ Grows o (vs.foldl (fun o v => overVReg cells claimCell v o) o) ∧
      ∀ v ∈ vs, Owns cells (vs.foldl (fun o v => overVReg cells claimCell v o) o) v
  | [], _, h => ⟨h, Grows.refl _, by simp⟩
  | v :: vs, o, h => by
    obtain ⟨h1, g1, all⟩ := foldClaim_clean pos vs h
    obtain ⟨h2, g2, one⟩ := claim_clean pos h1
    refine ⟨h2, g2.trans g1, ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact one.grow g1
    · exact all w hw

theorem paramsDisjoint_fold (cells : Array Nat) : ∀ (ps : List (VReg × Ty)) (o : Owners),
    paramsDisjoint cells ps o = (ps.map (·.1)).foldl (fun o v => overVReg cells claimCell v o) o
  | [], _ => rfl
  | (_, _) :: rest, _ => paramsDisjoint_fold cells rest _

theorem ownersBefore_label (cx : CheckCtx) (cert : Array Owners) (id : UInt32) (o : Owners) : ownersBefore cx cert (.label id) o = o := by
  simp [ownersBefore, ownersBeforeWrite, ownersBeforeControl, Inst.foldUsesRw, Inst.defV, Inst.dstV, VReg.none, VReg.isSome, isCallClobber, isRcCall, isScratchClob]

theorem ownersAtEntry_chain (cx : CheckCtx) (cert : Array Owners) (insts : Array Inst) : ∀ (n : Nat) (o : Owners),
    ownersAtEntry cx cert insts n o = #[] ∨ ∃ own : Nat → Owners, own n = o ∧ own 0 = ownersAtEntry cx cert insts n o ∧
      ∀ i, i < n → own i = ownersBefore cx cert (arrGetD insts i .fence) (own (i + 1)) ∧
        ∀ id, arrGetD insts i .fence = .label id → certOwners cert id = own i
  | 0, o => .inr ⟨fun _ => o, rfl, rfl, by omega⟩
  | n + 1, o => by
    have extend (o' : Owners) (e : ownersAtEntry cx cert insts (n + 1) o = ownersAtEntry cx cert insts n o')
        (st : o' = ownersBefore cx cert (arrGetD insts n .fence) o)
        (lab : ∀ id, arrGetD insts n .fence = .label id → certOwners cert id = o') :
        ownersAtEntry cx cert insts (n + 1) o = #[] ∨ ∃ own : Nat → Owners, own (n + 1) = o ∧
          own 0 = ownersAtEntry cx cert insts (n + 1) o ∧
          ∀ i, i < n + 1 → own i = ownersBefore cx cert (arrGetD insts i .fence) (own (i + 1)) ∧
            ∀ id, arrGetD insts i .fence = .label id → certOwners cert id = own i := by
      rw [e]
      rcases ownersAtEntry_chain cx cert insts n o' with none | ⟨own, last, first, all⟩
      · exact .inl none
      · refine .inr ⟨fun i => if i = n + 1 then o else own i, by simp, by simpa using first, ?_⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
        · simpa [show i ≠ n + 1 by omega, show i ≠ n by omega] using all i l
        · simpa [last] using ⟨st, lab⟩
    rw [ownersAtEntry] at extend ⊢
    split
    · rename_i id e
      rw [e] at extend
      dsimp only at extend
      split
      · rename_i eq
        rw [ite_eq_left eq] at extend
        refine extend o rfl (ownersBefore_label cx cert id o).symm ?_
        intro id' h
        cases h
        exact (ownersEq_eq eq).symm
      · exact .inl rfl
    · rename_i no
      split at extend
      · rename_i id e
        exact absurd e (no id)
      · exact extend _ rfl rfl fun id h => absurd h (no id)

end Martel.Semantics
