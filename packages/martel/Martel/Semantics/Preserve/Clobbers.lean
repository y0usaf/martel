import Martel.Semantics.Preserve.Places
import Martel.Semantics.Preserve.Reads

namespace Martel.Semantics

open Martel.Ir

variable {pl : Placement} {f : FnId}

theorem Agrees.grow {o o' : Owners} {vr : Virtual} {lr : Located} (h : Agrees pl f o' vr lr) (g : Grows o o') : Agrees pl f o vr lr :=
  fun v x own => h v x (own.grow g)

theorem class_eq : ∀ {a b : RegClass}, (a == b) = true → a = b
  | .gpr, .gpr, _ | .vec, .vec, _ | .mask, .mask, _ => rfl

theorem write_agrees {o o' : Owners} {vr vr' : Virtual} {lr : Located} {d : VReg} {value : Option Val} (junk : Junk)
    (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs) (usable : codeOf (pl.cells f) d ≠ badCell)
    (hw : Virtual.write (pl.program.func f) vr d value = .ok vr') (agrees : Agrees pl f o' vr lr) (kept : Kept pl f vr lr)
    (apart : ∀ w : VReg, w.idx ≠ d.idx → Owns (pl.cells f) o w →
      Owns (pl.cells f) o' w ∧ ∀ c ∈ codeCells (codeOf (pl.cells f) w), c ∉ codeCells (codeOf (pl.cells f) d)) :
    ∃ lr', pl.write junk f lr d value = .ok lr' ∧ Agrees pl f o vr' lr' ∧ Kept pl f vr' lr' ∧ lr'.entry = lr.entry := by
  have place := place_of located usable
  have finish (x : Val) (new : Option Val) (cls : x.regClass = vregClass (pl.program.func f) d) (e : vr' = aset vr d.idx new)
      (fits : ∀ y, new = some y → y = x) :
      ∃ lr', pl.put f lr d x = .ok lr' ∧ Agrees pl f o vr' lr' ∧ Kept pl f vr' lr' ∧ lr'.entry = lr.entry := by
    obtain ⟨lr', put, back, stored⟩ := put_ok place kept.slots cls
    refine ⟨lr', put, ?_, stored.kept place (e ▸ size_aset _ _ _) kept, stored.entry⟩
    intro w y own hy
    rw [e, arrGetD_aset_of] at hy
    by_cases same : w.idx = d.idx
    · have : w = d := by
        cases w; cases d
        exact congrArg VReg.mk (UInt32.toNat_inj.mp same)
      subst this
      rw [ite_eq_left ⟨rfl, by rw [kept.width]; exact code_lt usable⟩] at hy
      rw [back, fits y hy]
    · rw [ite_eq_right (fun h => same h.1.symm)] at hy
      obtain ⟨own', cells⟩ := apart w same own
      rw [stored.read (place_of located own.usable) cells]
      exact agrees w y own' hy
  unfold Virtual.write at hw
  unfold Placement.write
  split at hw
  · cases value with
    | some x =>
      dsimp only at hw ⊢
      split at hw
      · rename_i cls
        rw [ite_eq_left cls]
        exact finish x _ (class_eq cls) (Except.ok.inj hw).symm fun _ h => (Option.some.inj h).symm
      · cases hw
    | none =>
      dsimp only at hw ⊢
      split at hw
      · rename_i cls
        rw [ite_eq_left cls]
        exact finish (.word _) none (class_eq cls).symm (Except.ok.inj hw).symm fun _ h => nomatch h
      · cases hw
  · cases hw

theorem released_free {cx : CheckCtx} {inst : Inst} {o : Owners} (h : Clean (ownersBeforeWrite cx inst o)) :
    ownersBeforeWrite cx inst o = (if inst.defV.isSome then overVReg cx.cells releaseCell inst.defV o else o) ∧
      (isCallClobber cx.rc inst = true → (∀ c ∈ callFreeCells, held (ownersBeforeWrite cx inst o) c = 0) ∧
        (isVecClobber inst = true → ∀ c ∈ cx.vecCells, held (ownersBeforeWrite cx inst o) c = 0)) ∧
      (isScratchClob inst = true → held (ownersBeforeWrite cx inst o) 1 = 0) := by
  unfold ownersBeforeWrite at h ⊢
  dsimp only at h ⊢
  generalize (if inst.defV.isSome then overVReg cx.cells releaseCell inst.defV o else o) = r at h ⊢
  have other : isCallClobber cx.rc inst = true → isScratchClob inst = false := by
    unfold isCallClobber
    split
    · simp
    · split <;> simp [isScratchClob]
  split at h
  · rename_i call
    simp only [call, ite_true] at h ⊢
    split at h
    · rename_i vecs
      simp only [vecs, ite_true]
      obtain ⟨e, free⟩ := requireFreeList_clean _ h
      rw [e] at h ⊢
      obtain ⟨e', free'⟩ := requireFreeList_clean _ h
      rw [e'] at free ⊢
      exact ⟨rfl, fun _ => ⟨free', fun _ => free⟩, fun s => absurd s (by simp [other call])⟩
    · rename_i vecs
      simp only [vecs]
      obtain ⟨e, free⟩ := requireFreeList_clean _ h
      simp only [Bool.false_eq_true, ite_false]
      rw [e]
      refine ⟨rfl, fun _ => ⟨free, fun v c hc => ?_⟩, fun s => absurd s (by simp [other call])⟩
      rw [v, Bool.and_true, Bool.not_eq_true, Bool.not_eq_false', List.isEmpty_iff] at vecs
      rw [vecs] at hc
      exact absurd hc List.not_mem_nil
  · rename_i call
    simp only [call, Bool.false_eq_true, ite_false, false_implies, true_and] at h ⊢
    split at h
    · rename_i s
      simp only [s, ite_true]
      obtain ⟨e, free⟩ := requireFree_clean h
      rw [e]
      exact ⟨rfl, fun _ => free⟩
    · rename_i s
      simp only [s, Bool.false_eq_true, ite_false, false_implies, and_self]

theorem home_safe {r : UInt8} (h : (pl.alloc f).gprHome (pl.program.func f) r = true) :
    r.toNat ∉ scratchGprs ∧ ((pl.alloc f).needsFp (pl.program.func f) = true → r.toNat ≠ 5) := by
  simp only [Allocation.gprHome, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · simp [gprCallerHomes] at h
    simp [scratchGprs]
    omega
  · have mem := h.1.1
    have fp := h.2
    simp [gprCallee6] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [scratchGprs]

theorem uses_of_class {v : VReg} (h : vregClass (pl.program.func f) v ≠ .gpr) : (pl.program.func f).usesVectors = true := by
  unfold vregClass arrGetD at h
  split at h
  · rename_i lt
    rw [IrFunc.usesVectors, Array.any_eq_true]
    refine ⟨v.idx, lt, ?_⟩
    revert h
    cases (pl.program.func f).vregClasses[v.idx] <;> simp <;> decide
  · exact absurd rfl h

theorem clobber_read {inst : Inst} {o : Owners} {lr : Located} {w : VReg} (junk : Junk) (keeps : rcKeepsVectors pl.program.funcs pl.program.rc = true)
    (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs)
    (calls : isCallClobber pl.program.rc inst = true → (∀ c ∈ callFreeCells, held o c = 0) ∧
      (isVecClobber inst = true → ∀ c ∈ (pl.ctx f).vecCells, held o c = 0))
    (shifts : isScratchClob inst = true → held o 1 = 0) (own : Owns (pl.cells f) o w) :
    pl.read f (pl.clobber junk f inst lr) w = pl.read f lr w := by
  have place := place_of located own.usable
  have live := own.held
  generalize codeCells (codeOf (pl.cells f) w) = cs at place live
  have live : ∀ c ∈ cs, held o c ≠ 0 := fun c hc => by rw [live c hc]; omega
  have wide (r : Nat) (lt : r < 40) (mem : 16 + pl.slotCount f + r ∈ cs) :
      (isVecClobber inst && !(isRcCall pl.program.rc inst && rcKeepsVectors pl.program.funcs pl.program.rc)) = false := by
    rw [keeps, Bool.and_true, Bool.eq_false_iff]
    intro bad
    rw [Bool.and_eq_true, Bool.not_eq_true'] at bad
    have call : isCallClobber pl.program.rc inst = true := by
      have v := bad.1
      unfold isCallClobber
      rw [bad.2]
      revert v
      cases inst <;> simp [isVecClobber]
    have uses : (pl.program.func f).usesVectors = true := by
      cases place with
      | gpr r _ _ home => have := home_lt home; simp only [List.mem_singleton] at mem; omega
      | vec _ hc | mask _ hc => exact uses_of_class (v := w) (by rw [hc]; exact nofun)
      | word => simp only [List.mem_singleton] at mem; omega
      | wide => simp only [List.mem_range'_1] at mem; omega
    refine live _ mem ((calls call).2 bad.1 _ ?_)
    have e : (pl.ctx f).vecCells = (List.range 40).map (· + (16 + pl.slotCount f)) := by
      show (if _ then _ else _) = _
      rw [ite_eq_left uses]
      rfl
    rw [e, List.mem_map]
    exact ⟨r, List.mem_range.mpr lt, by omega⟩
  refine read_congr place ?_ ?_ ?_ ?_
  · intro r lt mem
    rw [clobber_gpr _ _ _ _ lt, ite_eq_right]
    cases place with
    | gpr q hc hl home =>
      simp only [List.mem_singleton] at mem
      subst mem
      obtain ⟨safe, fp⟩ := home_safe home
      have nonzero := live _ (List.mem_singleton.mpr rfl)
      rintro (⟨call, mem⟩ | ⟨shift, one⟩ | ⟨need, five⟩ | mem)
      · refine nonzero ((calls call).1 _ ?_)
        simp only [callerSavedGprs, scratchGprs, callFreeCells, List.mem_cons, List.not_mem_nil, or_false] at mem safe ⊢
        omega
      · exact nonzero (one ▸ shifts shift)
      · exact fp need five
      · exact safe mem
    | vec | mask | word => simp only [List.mem_singleton] at mem; omega
    | wide => simp only [List.mem_range'_1] at mem; omega
  · intro r lt mem
    unfold Placement.clobber
    dsimp only
    rw [wide r (by omega) mem]
    simp only [Bool.false_eq_true, ite_false, scratchVecs, List.foldl_cons, List.foldl_nil]
    rw [vget_vset_ne _ _ (by omega), vget_vset_ne _ _ (by omega), vget_vset_ne _ _ (by omega), vget_vset_ne _ _ (by omega)]
  · intro r _ lt mem
    unfold Placement.clobber
    dsimp only
    rw [wide (32 + r) (by omega) (by rw [← Nat.add_assoc]; exact mem)]
    simp only [Bool.false_eq_true, ite_false, scratchMask]
    rw [vget_vset_ne _ _ (by omega)]
  · intro i _ _
    unfold Placement.clobber
    dsimp only
    split <;> rfl

theorem clobber_kept {inst : Inst} {vr : Virtual} {lr : Located} (junk : Junk) (kept : Kept pl f vr lr) :
    Kept pl f vr (pl.clobber junk f inst lr) := by
  refine ⟨kept.width, ?_, fun r hr no => ?_⟩
  · rw [← kept.slots]
    unfold Placement.clobber
    dsimp only
    split <;> rfl
  · rw [clobber_entry, clobber_gpr _ _ _ _ (calleeSaved_lt hr), ite_eq_right, kept.saved r hr no]
    rintro (⟨_, mem⟩ | ⟨_, one⟩ | ⟨need, five⟩ | mem)
    · simp only [calleeSavedGprs, callerSavedGprs, List.mem_cons, List.not_mem_nil, or_false] at hr mem; omega
    · subst one; revert hr; decide
    · subst five; simp [Allocation.savesGpr, need] at no
    · simp only [calleeSavedGprs, scratchGprs, List.mem_cons, List.not_mem_nil, or_false] at hr mem; omega

theorem control_falls {cx : CheckCtx} {cert : Array Owners} {inst : Inst} {o : Owners} (h : falls inst = true)
    (clean : Clean (ownersBeforeControl cx cert inst o)) : Clean o ∧ Grows o (ownersBeforeControl cx cert inst o) := by
  unfold ownersBeforeControl at clean ⊢
  cases inst <;> try cases h
  case branchICmp | branchICmpImm | branchTestImm =>
    dsimp only at clean ⊢
    split at clean
    · rename_i size
      rw [ite_eq_left size]
      have grows := (mergeGo_clean _ 0 o (by simpa using size) clean).1
      refine ⟨grows.clean clean ?_, grows⟩
      have := (clean_iff.mp clean).1
      rw [size_mergeGo] at this
      exact this
    · exact absurd clean (not_clean_reject _)
  all_goals exact ⟨clean, Grows.refl _⟩

theorem control_jumps {cx : CheckCtx} {cert : Array Owners} {inst : Inst} {o : Owners} (h : inst.isBranch = true)
    (clean : Clean (ownersBeforeControl cx cert inst o)) :
    Clean (certOwners cert inst.branchTargetD) ∧ Grows (certOwners cert inst.branchTargetD) (ownersBeforeControl cx cert inst o) := by
  unfold ownersBeforeControl certOwners at *
  cases inst <;> try cases h
  · exact ⟨clean, Grows.refl _⟩
  all_goals
    dsimp only [Inst.branchTargetD] at clean ⊢
    split at clean
    · rename_i size
      rw [ite_eq_left size]
      have all := (mergeGo_clean _ 0 o (by simpa using size) clean).2
      have grows : Grows (arrGetD cert _ #[]) (mergeGo (arrGetD cert _ #[]) 0 o) := fun c => all c (by omega)
      refine ⟨grows.clean clean ?_, grows⟩
      have := (clean_iff.mp clean).1
      rw [size_mergeGo] at this
      simp only [beq_iff_eq] at size
      omega
    · exact absurd clean (not_clean_reject _)

end Martel.Semantics
