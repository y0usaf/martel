import Martel.Semantics.Preserve.Relation

namespace Martel.Semantics

open Martel.Ir

theorem vget_vset_eq {α : Type} [Inhabited α] {n : Nat} (xs : Vector α n) (i : Nat) (x : α) (h : i < n) : vget (vset xs i x) i = x := by
  simp [vget, vset, h]

theorem vget_vset_ne {α : Type} [Inhabited α] {n : Nat} (xs : Vector α n) {i j : Nat} (x : α) (h : i ≠ j) :
    vget (vset xs i x) j = vget xs j := by
  unfold vget vset
  split
  · split
    · exact Vector.getElem_set_ne _ _ h
    · rfl
  · rfl

theorem vget_copyRegs (src : Vector Word 16) {r : Nat} (hr : r < 16) :
    ∀ (l : List Nat) (dst : Vector Word 16), vget (copyRegs src l dst) r = if r ∈ l then vget src r else vget dst r
  | [], dst => by simp [copyRegs]
  | a :: l, dst => by
    rw [copyRegs, vget_copyRegs src hr l]
    by_cases e : a = r
    · subst e; simp [vget_vset_eq _ _ _ hr]
    · simp [vget_vset_ne _ _ e, Ne.symm e]

theorem vget_restoreRegs (alloc : Allocation) (func : IrFunc) (regs : Located) {r : Nat} (hr : r < 16) :
    ∀ (l : List Nat) (out : Vector Word 16), vget (restoreRegs alloc func regs l out) r =
      if r ∈ l then (if alloc.savesGpr func r.toUInt8 then vget regs.entry r else vget regs.gpr r) else vget out r
  | [], out => by simp [restoreRegs]
  | a :: l, out => by
    rw [restoreRegs, vget_restoreRegs alloc func regs hr l]
    by_cases e : a = r
    · subst e; simp [vget_vset_eq _ _ _ hr]
    · simp [vget_vset_ne _ _ e, Ne.symm e]

theorem calleeSaved_lt {r : Nat} (h : r ∈ calleeSavedGprs) : r < 16 := by
  simp [calleeSavedGprs] at h; omega

theorem vector_ext {n : Nat} {a b : Vector Word n} (h : ∀ r, r < n → vget a r = vget b r) : a = b := by
  apply Vector.ext
  intro i hi
  have := h i hi
  simpa [vget, hi] using this

variable {pl : Placement}

theorem clobber_entry (junk : Junk) (f : FnId) (inst : Inst) (lr : Located) : (pl.clobber junk f inst lr).entry = lr.entry := by
  unfold Placement.clobber
  dsimp only
  split <;> rfl

theorem clobber_gpr (junk : Junk) (f : FnId) (inst : Inst) (lr : Located) {r : Nat} (hr : r < 16) :
    vget (pl.clobber junk f inst lr).gpr r =
      if (isCallClobber pl.program.rc inst = true ∧ r ∈ callerSavedGprs) ∨ (isScratchClob inst = true ∧ r = 1) ∨
        ((pl.alloc f).needsFp (pl.program.func f) = true ∧ r = 5) ∨ r ∈ scratchGprs then vget junk.gpr r else vget lr.gpr r := by
  have e : (pl.clobber junk f inst lr).gpr =
      (let gpr := copyRegs junk.gpr scratchGprs lr.gpr
       let gpr := if (pl.alloc f).needsFp (pl.program.func f) then vset gpr 5 (vget junk.gpr 5) else gpr
       let gpr := if isScratchClob inst then vset gpr 1 (vget junk.gpr 1) else gpr
       if isCallClobber pl.program.rc inst then copyRegs junk.gpr callerSavedGprs gpr else gpr) := by
    unfold Placement.clobber
    dsimp only
    split <;> rfl
  have s : ∀ (b : Bool) (xs : Vector Word 16) (i : Nat), i < 16 →
      vget (if b then vset xs i (vget junk.gpr i) else xs) r = if b = true ∧ r = i then vget junk.gpr r else vget xs r := by
    intro b xs i hi
    by_cases h : r = i
    · subst h; cases b <;> simp [vget_vset_eq _ _ _ hi]
    · cases b <;> simp [h, vget_vset_ne _ _ (Ne.symm h)]
  have t : ∀ (b : Bool) (xs : Vector Word 16),
      vget (if b then copyRegs junk.gpr callerSavedGprs xs else xs) r = if b = true ∧ r ∈ callerSavedGprs then vget junk.gpr r else vget xs r := by
    intro b xs
    cases b <;> simp [vget_copyRegs _ hr]
  rw [e]
  dsimp only
  rw [t, s _ _ 1 (by decide), s _ _ 5 (by decide), vget_copyRegs _ hr]
  grind

theorem leaveRegs_gpr {f : FnId} {lr : Located} (out : Vector Word 16) {r : Nat} (hr : r < 16) :
    vget (pl.leaveRegs f lr out) r = if r ∈ calleeSavedGprs then
      (if (pl.alloc f).savesGpr (pl.program.func f) r.toUInt8 then vget lr.entry r else vget lr.gpr r) else vget out r :=
  vget_restoreRegs _ _ _ hr _ _

theorem leaveRegs_callee {f : FnId} {vr : Virtual} {lr : Located} (kept : Kept pl f vr lr) (out : Vector Word 16) :
    ∀ r ∈ calleeSavedGprs, vget (pl.leaveRegs f lr out) r = vget lr.entry r := by
  intro r h
  rw [leaveRegs_gpr _ (calleeSaved_lt h), ite_eq_left h]
  split
  · rfl
  · rename_i no
    exact kept.saved r h (by simpa using no)

theorem back_eq (junk : Junk) {f g : FnId} {inst : Inst} {vr : Virtual} {lr saved : Located} (kept : Kept pl f vr lr)
    (link : ∀ r ∈ calleeSavedGprs, vget lr.entry r = vget saved.gpr r) :
    (locatedFiles pl).back junk f lr g inst saved =
      pl.clobber { junk with gpr := vset junk.gpr 5 (vget saved.gpr 5) } g inst saved := by
  have gprs : pl.leaveRegs f lr (pl.clobber junk g inst saved).gpr =
      (pl.clobber { junk with gpr := vset junk.gpr 5 (vget saved.gpr 5) } g inst saved).gpr := by
    apply vector_ext
    intro r hr
    rw [clobber_gpr _ _ _ _ hr]
    by_cases h : r ∈ calleeSavedGprs
    · rw [leaveRegs_callee kept _ r h, link r h]
      by_cases five : r = 5
      · subst five
        simp [vget_vset_eq]
      · rw [ite_eq_right]
        simp only [calleeSavedGprs, callerSavedGprs, scratchGprs, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        omega
    · rw [leaveRegs_gpr _ hr, ite_eq_right h, clobber_gpr _ _ _ _ hr]
      dsimp only
      rw [vget_vset_ne _ _ (fun e : 5 = r => h (e ▸ by decide))]
  show { pl.clobber junk g inst saved with gpr := pl.leaveRegs f lr (pl.clobber junk g inst saved).gpr } = _
  rw [gprs]
  unfold Placement.clobber
  dsimp only
  split <;> rfl

end Martel.Semantics
