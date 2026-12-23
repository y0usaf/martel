import Martel.Semantics.Calls.Moves

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch} {pl : Placement} {f : FnId}

structure Opened (pl : Placement) (f : FnId) (w : Memory) (e sp : Nat) (entry : UInt8 → Word) : Prop where
  low : w.stackLow ≤ sp
  high : e + 8 ≤ w.stackHigh
  align : sp % 8 = 0 ∧ e % 8 = 0
  room : sp + pl.bytes f + 8 * (pl.saved f).size + pl.link f ≤ e
  exact : pl.fp f = false → sp + pl.bytes f + 8 * (pl.saved f).size = e
  tight : e ≤ sp + pl.bytes f + 8 * (pl.saved f).size + 71 + pl.link f
  saves : ∀ i, ∀ h : i < (pl.saved f).size, Holds w (e - pl.link f - 8 * (i + 1)) (entry (pl.saved f)[i])
  base : pl.fp f = true → Holds w (e - 8) (entry 5)

theorem do_growBy {s : Mach} {n : Nat} {rest : List Op} {full : Prop} (up : Upcoming code l s (growBy n ++ rest)) (lo : s.memory.stackLow ≤ s.sp.toNat)
    (f : s.sp.toNat < s.memory.stackLow + n → full) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = s.sp.toNat - n ∧ s.memory.stackLow + n ≤ s.sp.toNat ∧
      ∀ y, y ≠ 4 → t.reg y = s.reg y := by
  unfold growBy at up
  by_cases z : n = 0
  · subst z
    exact .pure ⟨up, .refl s, rfl, lo, fun _ _ => rfl⟩
  · rw [ite_eq_right (by simpa using z)] at up
    exact do_lower up rfl f

theorem prologue_runs {m : Memory} (sized : Sized pl f) {s : Mach} {rest : List Op} {full : Prop} {e : Nat}
    (up : Upcoming code l s (prologueOps (pl.alloc f) (pl.fp f) ++ rest)) (matched : Matches m s.memory) (sp : s.sp.toNat = e)
    (lo : s.memory.stackLow ≤ e) (hi : e + 8 ≤ s.memory.stackHigh) (align : e % 8 = 0) (dead : ∀ y, y < e → ¬InFrames s.memory.frames y)
    (short : e < s.memory.stackLow + pl.bytes f + 8 * (pl.saved f).size + 79 → full) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Opened pl f t.memory e t.sp.toNat s.reg ∧ Matches m t.memory ∧
      Same s.memory t.memory t.sp.toNat e ∧ t.vec = s.vec ∧ t.mask = s.mask ∧ t.place.block = s.place.block ∧
      (pl.fp f = true → (t.reg 5).toNat = e - 8) ∧ ∀ y, y ≠ 4 → (pl.fp f = true → y ≠ 5) → t.reg y = s.reg y := by
  have callee := (distinct_spec sized.distinct).2
  have round := sized.round
  have not4 : ∀ r ∈ (pl.saved f).toList, r ≠ 4 := fun r h => (callee_ne (callee r h)).1
  have len : (pl.saved f).toList.length = (pl.saved f).size := by simp
  unfold prologueOps at up
  dsimp only at up
  by_cases fp : pl.fp f = true
  · have link : pl.link f = 8 := ite_eq_left fp
    rw [ite_eq_left fp, List.append_assoc, List.append_assoc] at up
    refine (do_push up matched (by omega) (by rw [sp]; exact dead) (fun no => short (by omega))).bind fun t1 ⟨up1, _room1, sp1, regs1, vec1, mask1, block1, st1⟩ => ?_
    obtain ⟨low1, high1, frames1⟩ := same_stack matched st1.matched
    refine (do_mov (by decide) up1).bind fun t2 ⟨up2, moved2, regs2⟩ => ?_
    have sp2 : t2.sp.toNat = e - 8 := by rw [sp_reg, regs2, ite_eq_right (by decide), ← sp_reg, sp1, sp]
    have five : (t2.reg 5).toNat = e - 8 := by rw [regs2, ite_eq_left rfl, ← sp_reg, sp1, sp]
    have other2 (y : UInt8) (h4 : y ≠ 4) (h5 : y ≠ 5) : t2.reg y = s.reg y := by rw [regs2, ite_eq_right (Ne.symm h5), regs1 y h4]
    refine (pushes_run _ not4 up2 (moved2.memory ▸ st1.matched) (by rw [moved2.memory]; omega) (by rw [moved2.memory]; omega)
      (by rw [moved2.memory, frames1, sp2]; exact fun y lt => dead y (by omega)) (fun no => short (by rw [moved2.memory] at no; omega))).bind
      fun t3 ⟨up3, sp3, room3, regs3, vec3, mask3, block3, e3, keep3, holds3⟩ => ?_
    rw [len] at sp3 room3 keep3
    rw [moved2.memory, low1] at room3
    rw [moved2.memory] at keep3
    obtain ⟨low3, high3, frames3⟩ := same_stack st1.matched e3
    have keep1 : Same s.memory t1.memory (e - 8) e := ⟨fun y iny out => st1.beyond y iny (by omega)⟩
    have finish (t4 : Mach) (sp4 : ∃ k, t4.sp.toNat = t3.sp.toNat - (k + pl.bytes f) ∧ s.memory.stackLow + (k + pl.bytes f) ≤ t3.sp.toNat ∧ k % 8 = 0 ∧ k ≤ 71)
        (up4 : Upcoming code l t4 rest) (moved4 : Moved t3 t4) (regs4 : ∀ y, y ≠ 4 → t4.reg y = t3.reg y) :
        Upcoming code l t4 rest ∧ Opened pl f t4.memory e t4.sp.toNat s.reg ∧ Matches m t4.memory ∧
        Same s.memory t4.memory t4.sp.toNat e ∧ t4.vec = s.vec ∧ t4.mask = s.mask ∧ t4.place.block = s.place.block ∧
        (pl.fp f = true → (t4.reg 5).toNat = e - 8) ∧ ∀ y, y ≠ 4 → (pl.fp f = true → y ≠ 5) → t4.reg y = s.reg y := by
      obtain ⟨k, sp4, room4, ka, kb⟩ := sp4
      refine ⟨up4, ⟨by rw [moved4.memory]; omega, by rw [moved4.memory]; omega, by omega, by omega, fun h => absurd fp (by simp [h]), by omega, fun i h => ?_, fun _ => ?_⟩,
        moved4.memory ▸ e3, ?_, by rw [moved4.vec, vec3, moved2.vec, vec1], by rw [moved4.mask, mask3, moved2.mask, mask1],
        by rw [moved4.block, block3, moved2.block, block1], fun _ => by rw [regs4 _ (by decide), regs3 _ (by decide)]; exact five,
        fun y h4 h5 => by rw [regs4 _ h4, regs3 _ h4, other2 y h4 (h5 fp)]⟩
      · have := holds3 i (by rw [len]; exact h)
        rw [moved4.memory, link, ← sp2]
        rw [Array.getElem_toList, other2 _ (not4 _ (by simp)) (fun e5 => sized.free fp (by rw [← e5]; simp))] at this
        exact this
      · rw [moved4.memory]
        have := st1.holds
        rw [sp] at this
        exact this.same keep3 (by omega) (by omega) (.inr (by omega))
      · rw [moved4.memory]
        exact (keep1.wider (by omega) (Nat.le_refl _)).trans (keep3.wider (by omega) (by omega)) low1 high1
    have few := sized.few
    by_cases vs : (pl.alloc f).hasVecSpill = true
    · rw [ite_eq_left vs] at up3
      refine (do_lower (n := t3.sp.toNat % 64) up3 rfl (fun no => short (by omega))).bind fun t4 ⟨up4, moved4, _sp4, _room4, regs4⟩ => ?_
      refine (do_growBy up4 (by rw [moved4.memory]; omega) (fun no => short (by
        rw [moved4.memory] at no
        have : pl.bytes f = (pl.alloc f).frameBytes := rfl
        omega))).mono fun t5 ⟨up5, moved5, _sp5, room5, regs5⟩ => ?_
      rw [moved4.memory] at room5
      have bytes : pl.bytes f = (pl.alloc f).frameBytes := rfl
      exact finish t5 ⟨t3.sp.toNat % 64, by omega, by omega, by omega, by omega⟩ up5 (moved4.trans moved5) fun y h => (regs5 y h).trans (regs4 y h)
    · rw [ite_eq_right vs] at up3
      have bytes : pl.bytes f = (pl.alloc f).frameBytes := rfl
      refine (do_growBy up3 (by omega) (fun no => short (by split at no <;> omega))).mono fun t4 ⟨up4, moved4, _sp4, _room4, regs4⟩ => ?_
      exact finish t4 ⟨if ((pl.alloc f).usedCalleeGprs.size % 2 == 1) = true then 8 else 0, by omega, by omega, by split <;> rfl, by split <;> omega⟩ up4 moved4 regs4
  · rw [ite_eq_right fp, List.append_assoc] at up
    have link : pl.link f = 0 := ite_eq_right fp
    have bytes : pl.bytes f = (pl.alloc f).frameBytes := rfl
    refine (pushes_run _ not4 up matched (by omega) (by omega) (by rw [sp]; exact dead) (fun no => short (by rw [len] at no; omega))).bind
      fun t1 ⟨up1, sp1, room1, regs1, vec1, mask1, block1, e1, keep1, holds1⟩ => ?_
    rw [len] at sp1 room1 keep1
    obtain ⟨low1, high1, _⟩ := same_stack matched e1
    refine (do_growBy up1 (by omega) (fun no => short (by omega))).mono fun t2 ⟨up2, moved2, sp2, room2, regs2⟩ => ?_
    rw [sp] at keep1
    refine ⟨up2, ⟨by rw [moved2.memory]; omega, by rw [moved2.memory]; omega, by omega, by omega, fun _ => by omega, by omega, fun i h => ?_, fun h => absurd h fp⟩,
      moved2.memory ▸ e1, by rw [moved2.memory]; exact keep1.wider (by omega) (Nat.le_refl _), moved2.vec.trans vec1, moved2.mask.trans mask1,
      moved2.block.trans block1, fun h => absurd h fp, fun y h4 _ => (regs2 y h4).trans (regs1 y h4)⟩
    have := holds1 i (by rw [len]; exact h)
    rw [sp, Array.getElem_toList] at this
    rw [moved2.memory, link]
    exact this

end Martel.Semantics
