import Martel.Semantics.Calls.Frames

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch}

theorem range_used (todo : Array (UInt8 × UInt8)) (d : UInt8) (n : Nat) : (Id.run do
      let mut u := false
      for j in [0:n] do
        if (arrGetD todo j (0, 0)).2 == d then u := true
      return u) = true ↔ ∃ j, j < n ∧ (arrGetD todo j (0, 0)).2 = d := by
  have fold (js : List Nat) : ∀ b : Bool, (js.foldl (fun u j => if (arrGetD todo j (0, 0)).2 == d then true else u) b) = true ↔
      b = true ∨ ∃ j ∈ js, (arrGetD todo j (0, 0)).2 = d := by
    induction js with
    | nil => intro b; simp
    | cons j js ih =>
      intro b
      rw [List.foldl_cons, ih]
      by_cases h : (arrGetD todo j (0, 0)).2 = d <;> simp [h]
  have e : (Id.run do
      let mut u := false
      for j in [0:n] do
        if (arrGetD todo j (0, 0)).2 == d then u := true
      return u) = (List.range n).foldl (fun u j => if (arrGetD todo j (0, 0)).2 == d then true else u) false := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range_eq_range']
    simp [← apply_ite, List.forIn_pure_yield_eq_foldl]
  rw [e, fold]
  simp

theorem findFree_some {todo : Array (UInt8 × UInt8)} {n : Nat} : ∀ {fuel i k : Nat}, i + fuel ≤ n → findFreeMove todo n i fuel = some k →
    k < n ∧ ∀ j, j < n → (arrGetD todo j (0, 0)).2 ≠ (arrGetD todo k (0, 0)).1
  | 0, _, _, _, h => by cases h
  | fuel + 1, i, k, le, h => by
    unfold findFreeMove at h
    dsimp only at h
    split at h
    · rename_i free
      cases h
      refine ⟨by omega, fun j lt same => ?_⟩
      rw [(range_used todo _ n).mpr ⟨j, lt, same⟩] at free
      cases free
    · exact findFree_some (by omega) h

theorem findFree_none {todo : Array (UInt8 × UInt8)} {n : Nat} : ∀ {fuel i : Nat}, findFreeMove todo n i fuel = none →
    ∀ k, i ≤ k → k < i + fuel → ∃ j, j < n ∧ (arrGetD todo j (0, 0)).2 = (arrGetD todo k (0, 0)).1
  | 0, _, _, k, lo, hi => by omega
  | fuel + 1, i, h, k, lo, hi => by
    unfold findFreeMove at h
    dsimp only at h
    split at h
    · cases h
    · rename_i used
      by_cases e : k = i
      · subst e
        exact (range_used todo _ n).mp (by simpa using used)
      · exact findFree_none h k (by omega) (by omega)

structure Pending (scratch : UInt8) (todo : Array (UInt8 × UInt8)) (n : Nat) : Prop where
  fits : n ≤ todo.size
  distinct : ∀ i j, i < n → j < n → (arrGetD todo i (0, 0)).1 = (arrGetD todo j (0, 0)).1 → i = j
  small : ∀ i, i < n → (arrGetD todo i (0, 0)).1.toNat < 16 ∧ (arrGetD todo i (0, 0)).1 ≠ scratch

theorem pigeon {α : Type} [BEq α] [LawfulBEq α] : ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length ∧
    (xs.length = ys.length → ys.Nodup ∧ ∀ y ∈ ys, y ∈ xs)
  | [], ys, _, _ => ⟨Nat.zero_le _, fun e => by
      cases ys with
      | nil => exact ⟨.nil, fun _ h => h⟩
      | cons => cases e⟩
  | x :: xs, ys, nodup, sub => by
    have ⟨out, nodup⟩ := List.nodup_cons.mp nodup
    have mem := sub x (List.mem_cons_self ..)
    have perm := List.perm_cons_erase mem
    have ⟨le, eq⟩ := pigeon xs (ys.erase x) nodup fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact out hy)).mpr (sub y (List.mem_cons_of_mem _ hy))
    have len := perm.length_eq
    rw [List.length_cons] at len ⊢
    refine ⟨by omega, fun same => ?_⟩
    have ⟨nd, all⟩ := eq (by omega)
    refine ⟨perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => out (all x h), nd⟩), fun y hy => ?_⟩
    rcases List.mem_cons.mp (perm.mem_iff.mp hy) with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (all y h)

theorem cycle_only {scratch : UInt8} {todo : Array (UInt8 × UInt8)} {n : Nat} (pend : Pending scratch todo n) (none' : findFreeMove todo n 0 n = none) :
    (∀ i, i < n → (arrGetD todo i (0, 0)).2 ≠ scratch) ∧ (∀ i, i < n → ∃ j, j < n ∧ (arrGetD todo j (0, 0)).1 = (arrGetD todo i (0, 0)).2) := by
  have used := findFree_none none'
  let ds := (List.range n).map fun i => (arrGetD todo i (0, 0)).1
  let ss := (List.range n).map fun i => (arrGetD todo i (0, 0)).2
  have nodup : ds.Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [ds, List.length_map, List.length_range] at hi hj
    simp only [ds, List.getElem_map, List.getElem_range]
    exact fun e => absurd (pend.distinct i j (by omega) hj e) (by omega)
  have sub : ∀ d ∈ ds, d ∈ ss := by
    intro d h
    simp only [ds, ss, List.mem_map, List.mem_range] at h ⊢
    obtain ⟨i, lt, rfl⟩ := h
    exact used i (Nat.zero_le _) (by omega)
  have ⟨_, all⟩ := (pigeon ds ss nodup sub).2 (by simp [ds, ss])
  have back (i : Nat) (lt : i < n) : ∃ j, j < n ∧ (arrGetD todo j (0, 0)).1 = (arrGetD todo i (0, 0)).2 := by
    have := all (arrGetD todo i (0, 0)).2 (by simp only [ss, List.mem_map, List.mem_range]; exact ⟨i, lt, rfl⟩)
    simpa only [ds, List.mem_map, List.mem_range] using this
  refine ⟨fun i lt e => ?_, back⟩
  obtain ⟨j, hj, same⟩ := back i lt
  exact (pend.small j hj).2 (same.trans e)

structure After (scratch : UInt8) (todo : Array (UInt8 × UInt8)) (n : Nat) (before after : UInt8 → Word) : Prop where
  done : ∀ i, i < n → after (arrGetD todo i (0, 0)).1 = before (arrGetD todo i (0, 0)).2
  other : ∀ r, r ≠ scratch → (∀ i, i < n → (arrGetD todo i (0, 0)).1 ≠ r) → after r = before r

theorem get_drop {todo : Array (UInt8 × UInt8)} {n k : Nat} (_ : k < n + 1) (fits : n + 1 ≤ todo.size) (j : Nat) (lt : j < n) :
    arrGetD (aset todo k (arrGetD todo n (0, 0))) j (0, 0) = arrGetD todo (if j = k then n else j) (0, 0) := by
  rw [arrGetD_aset_of]
  by_cases e : k = j
  · rw [ite_eq_left ⟨e, by omega⟩, ite_eq_left e.symm]
  · rw [ite_eq_right (fun h => e h.1), ite_eq_right (Ne.symm e)]

theorem movesGo_succ (scratch : UInt8) (fuel : Nat) (todo : Array (UInt8 × UInt8)) (n : Nat) : movesGo scratch (fuel + 1) todo (n + 1) =
    match findFreeMove todo (n + 1) 0 (n + 1) with
    | some i => .mov (arrGetD todo i (0, 0)).1 (arrGetD todo i (0, 0)).2 :: movesGo scratch fuel (aset todo i (arrGetD todo n (0, 0))) n
    | none => .mov scratch (arrGetD todo 0 (0, 0)).2 ::
      movesGo scratch fuel (todo.map fun (d, s) => (d, if s == (arrGetD todo 0 (0, 0)).2 then scratch else s)) (n + 1) := rfl

theorem moves_run (scratch : UInt8) (hs : scratch.toNat < 16) : ∀ (fuel : Nat) {todo : Array (UInt8 × UInt8)} {n : Nat} {s : Mach} {rest : List Op} {full : Prop},
    Pending scratch todo n → (2 * n + 1 ≤ fuel ∨ 2 * n ≤ fuel ∧ findFreeMove todo n 0 n ≠ none) → Upcoming code l s (movesGo scratch fuel todo n ++ rest) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ After scratch todo n s.reg t.reg := by
  intro fuel
  induction fuel with
  | zero =>
    intro todo n s rest full _ enough up
    have : n = 0 := by omega
    subst this
    exact .pure ⟨up, .refl s, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ fuel ih =>
    intro todo n s rest full pend enough up
    cases n with
    | zero => exact .pure ⟨up, .refl s, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    | succ n =>
      rw [movesGo_succ] at up
      cases free : findFreeMove todo (n + 1) 0 (n + 1) with
      | some k =>
        rw [free] at up
        obtain ⟨hk, unused⟩ := findFree_some (by omega) free
        have get := get_drop hk pend.fits
        have pend' : Pending scratch (aset todo k (arrGetD todo n (0, 0))) n := by
          refine ⟨by rw [size_aset]; exact Nat.le_of_succ_le pend.fits, fun i j hi hj e => ?_, fun i hi => ?_⟩
          · rw [get i hi, get j hj] at e
            have := pend.distinct _ _ (by split <;> omega) (by split <;> omega) e
            split at this <;> split at this <;> omega
          · rw [get i hi]
            exact pend.small _ (by split <;> omega)
        refine (do_mov (pend.small k hk).1 up).bind fun t ⟨up1, moved1, regs1⟩ => ?_
        refine (ih pend' (.inl (by omega)) up1).mono fun u ⟨up2, moved2, after⟩ => ⟨up2, moved1.trans moved2, fun i hi => ?_, fun r hr no => ?_⟩
        · have value (j : Nat) (hj : j < n) : u.reg (arrGetD todo (if j = k then n else j) (0, 0)).1 = s.reg (arrGetD todo (if j = k then n else j) (0, 0)).2 := by
            have := after.done j hj
            rw [get j hj] at this
            rw [this, regs1, ite_eq_right (Ne.symm (unused _ (by split <;> omega)))]
          by_cases ik : i = k
          · subst ik
            rw [after.other _ (pend.small i hi).2 fun j hj => ?_, regs1, ite_eq_left rfl]
            rw [get j hj]
            exact fun e => by
              have := pend.distinct _ _ (by split <;> omega) hi e
              split at this <;> omega
          · by_cases last : i = n
            · subst last
              have := value k (by omega)
              rwa [ite_eq_left rfl] at this
            · have := value i (by omega)
              rwa [ite_eq_right ik] at this
        · rw [after.other r hr fun j hj => by rw [get j hj]; exact no _ (by split <;> omega), regs1, ite_eq_right (no k hk)]
      | none =>
        rw [free] at up
        have ⟨clear, back⟩ := cycle_only pend free
        have get (j : Nat) (hj : j < n + 1) : arrGetD (todo.map fun (d, s) => (d, if s == (arrGetD todo 0 (0, 0)).2 then scratch else s)) j (0, 0) =
            ((arrGetD todo j (0, 0)).1, if (arrGetD todo j (0, 0)).2 = (arrGetD todo 0 (0, 0)).2 then scratch else (arrGetD todo j (0, 0)).2) := by
          have := pend.fits
          generalize (arrGetD todo 0 (0, 0)).2 = s0
          simp only [arrGetD, Array.size_map, show j < todo.size by omega, dite_true, Array.getElem_map, beq_iff_eq]
        have pend' : Pending scratch (todo.map fun (d, s) => (d, if s == (arrGetD todo 0 (0, 0)).2 then scratch else s)) (n + 1) := by
          refine ⟨by rw [Array.size_map]; exact pend.fits, fun i j hi hj e => ?_, fun i hi => ?_⟩
          · rw [get i hi, get j hj] at e
            exact pend.distinct i j hi hj e
          · rw [get i hi]
            exact pend.small i hi
        have freed : findFreeMove (todo.map fun (d, s) => (d, if s == (arrGetD todo 0 (0, 0)).2 then scratch else s)) (n + 1) 0 (n + 1) ≠ none := by
          intro h
          obtain ⟨j, hj, e⟩ := back 0 (by omega)
          obtain ⟨i, hi, e'⟩ := findFree_none h j (Nat.zero_le _) (by omega)
          rw [get i hi, get j hj] at e'
          dsimp only at e'
          split at e'
          · exact (pend.small j hj).2 e'.symm
          · rename_i no
            exact no (e'.trans e)
        refine (do_mov hs up).bind fun t ⟨up1, moved1, regs1⟩ => ?_
        refine (ih pend' (.inr ⟨by rcases enough with h | h; omega; exact absurd free h.2, freed⟩) up1).mono fun u ⟨up2, moved2, after⟩ => ⟨up2, moved1.trans moved2, fun i hi => ?_, fun r hr no => ?_⟩
        · have := after.done i hi
          rw [get i hi] at this
          rw [this]
          dsimp only
          split
          · rename_i same
            rw [regs1, ite_eq_left rfl, same]
          · rw [regs1, ite_eq_right (Ne.symm (clear i hi))]
        · rw [after.other r hr fun j hj => by rw [get j hj]; exact no j hj, regs1, ite_eq_right (Ne.symm hr)]

theorem parallel_moves {moves : List (UInt8 × UInt8)} {s : Mach} {rest : List Op} {full : Prop} (nodup : (moves.map (·.1)).Nodup)
    (small : ∀ m ∈ moves, m.1.toNat < 16 ∧ m.1 ≠ 0) (up : Upcoming code l s (moveOps moves ++ rest)) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ (∀ m ∈ moves, t.reg m.1 = s.reg m.2) ∧
      ∀ r, r ≠ 0 → (∀ m ∈ moves, m.1 ≠ r) → t.reg r = s.reg r := by
  unfold moveOps at up
  generalize hk : (moves.filter fun (d, s) => d != s) = kept at up
  have sub : kept.Sublist moves := hk ▸ List.filter_sublist
  have nd := (sub.map (·.1)).nodup nodup
  have at_ (i : Nat) (h : i < kept.length) : arrGetD kept.toArray i (0, 0) = kept[i] := by simp [arrGetD, h]
  have pend : Pending gprScratchA kept.toArray kept.toArray.size := by
    refine ⟨Nat.le_refl _, fun i j hi hj e => ?_, fun i hi => ?_⟩
    · have hi : i < kept.length := by simpa using hi
      have hj : j < kept.length := by simpa using hj
      rw [at_ i hi, at_ j hj] at e
      exact (nd.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using e)
    · have hi : i < kept.length := by simpa using hi
      rw [at_ i hi]
      exact small _ (sub.subset (List.getElem_mem hi))
  refine (moves_run gprScratchA (by decide) _ pend (.inl (by omega)) up).mono fun t ⟨up', moved, after⟩ => ⟨up', moved, fun m mem => ?_, fun r hr no => ?_⟩
  · by_cases same : m.1 = m.2
    · rw [← same]
      refine after.other _ (small m mem).2 fun i hi e => ?_
      have hi : i < kept.length := by simpa using hi
      rw [at_ i hi] at e
      have there : kept[i] ∈ moves.filter fun (d, s) => d != s := hk ▸ List.getElem_mem hi
      have ⟨there, differ⟩ := List.mem_filter.mp there
      obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.mp there
      obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.mp mem
      have : a = b := (nodup.getElem_inj (hi := by simpa using ha) (hj := by simpa using hb)).mp (by simp [ea, eb, e])
      subst this
      rw [← ea, eb] at differ
      simp [same] at differ
    · have there : m ∈ kept := hk ▸ List.mem_filter.mpr ⟨mem, by simpa using same⟩
      obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp there
      have := after.done i (by simpa using hi)
      rwa [at_ i hi, e] at this
  · refine after.other r hr fun i hi => ?_
    have hi : i < kept.length := by simpa using hi
    rw [at_ i hi]
    exact no _ (sub.subset (List.getElem_mem hi))

end Martel.Semantics
