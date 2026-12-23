import Martel.Semantics.Calls.Straight

namespace Martel.Semantics

open Martel.Ir

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch}

structure Same (w w' : Memory) (lo hi : Nat) : Prop where
  bytes : ∀ y, w.InStack y → (y < lo ∨ hi ≤ y) → w'.byte y = w.byte y

theorem Same.refl (w : Memory) (lo hi : Nat) : Same w w lo hi := ⟨fun _ _ _ => rfl⟩

theorem Same.wider {w w' : Memory} {lo hi lo' hi' : Nat} (h : Same w w' lo hi) (l : lo' ≤ lo) (u : hi ≤ hi') : Same w w' lo' hi' :=
  ⟨fun y iny out => h.bytes y iny (by omega)⟩

theorem Same.trans {a b c : Memory} {lo hi : Nat} (h : Same a b lo hi) (k : Same b c lo hi) (low : b.stackLow = a.stackLow) (high : b.stackHigh = a.stackHigh) :
    Same a c lo hi := ⟨fun y iny out => (k.bytes y (by unfold Memory.InStack at *; rwa [low, high]) out).trans (h.bytes y iny out)⟩

theorem Holds.same {w w' : Memory} {a lo hi : Nat} {x : Word} (h : Holds w a x) (keep : Same w w' lo hi) (l : w.stackLow ≤ a) (u : a + 8 ≤ w.stackHigh)
    (apart : a + 8 ≤ lo ∨ hi ≤ a) : Holds w' a x := fun k lt => by
  rw [keep.bytes (a + k) ⟨by omega, by omega⟩ (by omega)]
  exact h k lt

theorem holds_word {w : Memory} (s : Sound w) {a : Nat} (lo : w.stackLow ≤ a) (hi : a + 8 ≤ w.stackHigh) : ∃ x, Holds w a x := by
  obtain ⟨i, h, _, cover, _⟩ := s.stackAt
  refine ⟨w.regions[i].loadWord a 8, fun k lt => ?_⟩
  rw [byte_of_loadWord _ 8 a k (by omega) lt, s.tidy.byte h (cover (a + k) 1 (by omega) (by omega))]

theorem pushes_run {m : Memory} : ∀ (rs : List UInt8) {s : Mach} {rest : List Op} {full : Prop}, (∀ r ∈ rs, r ≠ 4) →
    Upcoming code l s (rs.map .push ++ rest) → Matches m s.memory → s.memory.stackLow ≤ s.sp.toNat → s.sp.toNat ≤ s.memory.stackHigh →
    (∀ y, y < s.sp.toNat → ¬InFrames s.memory.frames y) → (s.sp.toNat < s.memory.stackLow + 8 * rs.length → full) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ t.sp.toNat = s.sp.toNat - 8 * rs.length ∧ s.memory.stackLow + 8 * rs.length ≤ s.sp.toNat ∧
      (∀ y, y ≠ 4 → t.reg y = s.reg y) ∧ t.vec = s.vec ∧ t.mask = s.mask ∧ t.place.block = s.place.block ∧ Matches m t.memory ∧
      Same s.memory t.memory (s.sp.toNat - 8 * rs.length) s.sp.toNat ∧ ∀ i, ∀ h : i < rs.length, Holds t.memory (s.sp.toNat - 8 * (i + 1)) (s.reg rs[i])
  | [], s, rest, full, _, up, e, lo, _, _, _ => .pure ⟨up, rfl, lo, fun _ _ => rfl, rfl, rfl, rfl, e, .refl _ _ _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | r :: rs, s, rest, full, ne, up, e, lo, hi, dead, f => by
    simp only [List.length_cons] at f ⊢
    refine (do_push up e hi dead (fun no => f (by omega))).bind fun t ⟨up', _room, sp, regs, vec, mask, block, stored⟩ => ?_
    obtain ⟨low, high, frames⟩ := same_stack e stored.matched
    have keep : Same s.memory t.memory (s.sp.toNat - 8) s.sp.toNat := ⟨fun y iny out => stored.beyond y iny (by omega)⟩
    refine (pushes_run rs (fun q mem => ne q (List.mem_cons_of_mem _ mem)) up' stored.matched (by rw [sp, low]; omega) (by rw [sp, high]; omega)
      (fun y lt => frames ▸ dead y (by omega)) (fun no => f (by rw [sp, low] at no; omega))).mono
      fun u ⟨up'', sp', room', regs', vec', mask', block', e', keep', holds⟩ => ?_
    rw [sp, low] at room'
    rw [sp] at sp' keep' holds
    refine ⟨up'', by omega, by omega, fun y hy => (regs' y hy).trans (regs y hy), vec'.trans vec, mask'.trans mask, block'.trans block, e',
      (keep.wider (by omega) (Nat.le_refl _)).trans (keep'.wider (by omega) (by omega)) low high, fun i h => ?_⟩
    cases i with
    | zero => exact stored.holds.same keep' (by omega) (by omega) (.inr (by omega))
    | succ i =>
      have := holds i (by simpa using h)
      rw [regs _ (ne _ (List.mem_cons_of_mem _ (List.getElem_mem _)))] at this
      rwa [show s.sp.toNat - 8 * (i + 1 + 1) = s.sp.toNat - 8 - 8 * (i + 1) by omega]

theorem pops_run {w : Memory} (sound : Sound w) (val : UInt8 → Word) : ∀ (rs : List UInt8) {s : Mach} {rest : List Op} {full : Prop},
    (∀ r ∈ rs, r ≠ 4 ∧ r.toNat < 16) → Upcoming code l s (rs.map .pop ++ rest) → s.memory = w → w.stackLow ≤ s.sp.toNat →
    s.sp.toNat + 8 * rs.length ≤ w.stackHigh → (∀ i, ∀ h : i < rs.length, Holds w (s.sp.toNat + 8 * i) (val rs[i])) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = s.sp.toNat + 8 * rs.length ∧
      ∀ y, y ≠ 4 → t.reg y = if y ∈ rs then val y else s.reg y
  | [], s, _, _, _, up, _, _, _, _ => .pure ⟨up, .refl s, rfl, fun _ _ => by simp⟩
  | r :: rs, s, rest, full, ok, up, mem, lo, hi, holds => by
    rw [List.length_cons] at hi ⊢
    have := sound.high
    have first := holds 0 (by simp)
    refine (do_pop (ok r (List.mem_cons_self ..)).2 up (x := val r) (by rw [mem]; exact first.load sound lo (by omega)) (ok r (List.mem_cons_self ..)).1).bind
      fun t ⟨up', moved, sp, regs⟩ => ?_
    have sp : t.sp.toNat = s.sp.toNat + 8 := by rw [sp]; exact add_nat (n := 8) (by omega)
    refine (pops_run sound val rs (fun q h => ok q (List.mem_cons_of_mem _ h)) up' (moved.memory.trans mem) (by omega) (by omega) (fun i h => ?_)).mono
      fun u ⟨up'', moved', spu, regs'⟩ => ⟨up'', moved.trans moved', by rw [spu]; omega, fun y hy => ?_⟩
    · have := holds (i + 1) (by simpa using h)
      rwa [show t.sp.toNat + 8 * i = s.sp.toNat + 8 * (i + 1) by omega]
    · rw [regs' y hy]
      by_cases there : y ∈ rs
      · rw [ite_eq_left there, ite_eq_left (List.mem_cons_of_mem _ there)]
      · rw [ite_eq_right there, regs y hy]
        by_cases same : r = y
        · rw [ite_eq_left same, ite_eq_left (same ▸ List.mem_cons_self ..), same]
        · rw [ite_eq_right same, ite_eq_right (by simp [there, Ne.symm same])]

section
variable (pl : Placement) (f : FnId)

def Placement.fp : Bool := (pl.alloc f).needsFp (pl.program.func f)
def Placement.saved : Array UInt8 := (pl.alloc f).usedCalleeGprs
def Placement.bytes : Nat := (pl.alloc f).frameBytes
def Placement.link : Nat := if pl.fp f then 8 else 0
def Placement.base : Nat := (pl.program.func f).slotBase

structure Sized : Prop where
  distinct : distinctGprs (pl.saved f).toList = true
  free : pl.fp f = true → 5 ∉ (pl.saved f).toList
  few : (pl.saved f).size ≤ 6
  round : pl.bytes f % 8 = 0
  data : pl.base f ≤ pl.bytes f
  small : pl.bytes f ≤ (pl.program.func f).stackBytes.toNat + 128 * (pl.program.func f).nVRegs + 133

structure Framed (w : Memory) (e sp : Nat) (lr : Located) : Prop where
  low : w.stackLow ≤ sp
  high : e + 8 ≤ w.stackHigh
  align : sp % 8 = 0 ∧ e % 8 = 0
  room : sp + pl.bytes f + 8 * (pl.saved f).size + pl.link f ≤ e
  exact : pl.fp f = false → sp + pl.bytes f + 8 * (pl.saved f).size = e
  tight : e ≤ sp + pl.bytes f + 8 * (pl.saved f).size + 71 + pl.link f
  count : lr.slots.size = pl.slotCount f
  slots : ∀ i, i < pl.slotCount f → Holds w (sp + pl.base f + 8 * i) (slotWord lr i)
  saves : ∀ i, ∀ h : i < (pl.saved f).size, Holds w (e - pl.link f - 8 * (i + 1)) (vget lr.entry (pl.saved f)[i].toNat)
  base : pl.fp f = true → Holds w (e - 8) (vget lr.entry 5) ∧ (vget lr.gpr 5).toNat = e - 8
  spReg : (vget lr.gpr 4).toNat = sp

end

variable {pl : Placement} {f : FnId}

theorem distinct_spec : ∀ {rs : List UInt8}, distinctGprs rs = true → rs.Nodup ∧ ∀ r ∈ rs, r.toNat ∈ calleeSavedGprs
  | [], _ => ⟨.nil, fun _ h => absurd h List.not_mem_nil⟩
  | r :: rs, h => by
    simp only [distinctGprs, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨nodup, all⟩ := distinct_spec h.2
    refine ⟨List.nodup_cons.mpr ⟨by simpa using h.1.2, nodup⟩, fun q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · have := h.1.1
      simp [gprCallee6] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · exact all q mem

theorem callee_ne {r : UInt8} (h : r.toNat ∈ calleeSavedGprs) : r ≠ 4 ∧ r.toNat < 16 := by
  refine ⟨fun e => ?_, calleeSaved_lt h⟩
  subst e
  exact absurd h (by decide)

theorem Placement.slot_end : pl.base f + 8 * pl.slotCount f ≤ max (pl.base f) (pl.bytes f) := by
  unfold Placement.slotCount Placement.base Placement.bytes
  omega

theorem epilogue_runs {w : Memory} {e sp : Nat} {lr : Located} (sized : Sized pl f) (fr : Framed pl f w e sp lr) (sound : Sound w) {s : Mach}
    (kept : ∀ r ∈ calleeSavedGprs, (pl.alloc f).savesGpr (pl.program.func f) r.toUInt8 = false → vget lr.gpr r = vget lr.entry r)
    (mem : s.memory = w) (spe : s.sp.toNat = sp) (regs : ∀ r : UInt8, r.toNat ∈ calleeSavedGprs → s.reg r = vget lr.gpr r.toNat) {rest : List Op} {full : Prop}
    (up : Upcoming code l s (epilogueOps (pl.alloc f) (pl.fp f) ++ rest)) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = e ∧
      ∀ y : UInt8, y ≠ 4 → t.reg y = if y.toNat ∈ calleeSavedGprs then vget lr.entry y.toNat else s.reg y := by
  obtain ⟨nodup, callee⟩ := distinct_spec sized.distinct
  have high := sound.high
  have hh := fr.high
  have room := fr.room
  have low := fr.low
  have five : (5 : UInt8).toNat ∈ calleeSavedGprs := by decide
  have unsaved (y : UInt8) (hc : y.toNat ∈ calleeSavedGprs) (no : y ∉ (pl.saved f).toList) (nofp : pl.fp f = true → y ≠ 5) :
      vget lr.gpr y.toNat = vget lr.entry y.toNat := by
    refine kept _ hc ?_
    have e : y.toNat.toUInt8 = y := by simp
    rw [e]
    simp only [Allocation.savesGpr, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨by simpa [Placement.saved] using no, ?_⟩
    show pl.fp f = false ∨ y ≠ 5
    by_cases h : pl.fp f = true
    · exact .inr (nofp h)
    · exact .inl (by simpa using h)
  have pops {s : Mach} {rest : List Op} (up : Upcoming code l s ((pl.saved f).toList.reverse.map .pop ++ rest)) (mem : s.memory = w)
      (at_ : s.sp.toNat = e - pl.link f - 8 * (pl.saved f).size) :
      Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = e - pl.link f ∧
        ∀ y, y ≠ 4 → t.reg y = if y ∈ (pl.saved f).toList then vget lr.entry y.toNat else s.reg y := by
    have len : (pl.saved f).toList.reverse.length = (pl.saved f).size := by simp
    refine (pops_run sound (fun r => vget lr.entry r.toNat) _ (fun r h => callee_ne (callee r (List.mem_reverse.mp h))) up mem (by omega)
      (by rw [len]; omega) (fun i h => ?_)).mono fun t ⟨up', moved, sp', regs'⟩ => ⟨up', moved, by rw [len] at sp'; omega, fun y hy => by
        rw [regs' y hy]; simp only [List.mem_reverse]⟩
    rw [len] at h
    have := fr.saves ((pl.saved f).size - 1 - i) (by omega)
    rw [List.getElem_reverse]
    simp only [Array.length_toList, Array.getElem_toList]
    rwa [show s.sp.toNat + 8 * i = e - pl.link f - 8 * ((pl.saved f).size - 1 - i + 1) by omega]
  have final (y : UInt8) (hy : y.toNat ∈ calleeSavedGprs) (no : y ∉ (pl.saved f).toList) (nofp : pl.fp f = true → y ≠ 5) : s.reg y = vget lr.entry y.toNat :=
    (regs y hy).trans (unsaved y hy no nofp)
  unfold epilogueOps at up
  by_cases h : pl.fp f = true
  · rw [ite_eq_left h] at up
    have link : pl.link f = 8 := ite_eq_left h
    have base := fr.base h
    rw [List.append_assoc, List.cons_append] at up
    refine (do_lea (by decide) up).bind fun t ⟨up1, moved1, regs1⟩ => ?_
    have sp1 : t.sp.toNat = e - pl.link f - 8 * (pl.saved f).size := by
      rw [sp_reg, regs1, ite_eq_left rfl, regs 5 five]
      show (vget lr.gpr 5 + X86.toU64 (-(((pl.saved f).size * 8 : Nat) : Int))).toNat = _
      have six := sized.few
      generalize (pl.saved f).size = k at *
      cases k with
      | zero => show (vget lr.gpr 5 + 0).toNat = _; rw [UInt64.add_zero, base.2]; omega
      | succ k =>
        rw [show (-(((k + 1) * 8 : Nat) : Int)) = Int.negSucc (k * 8 + 7) by omega]
        show (vget lr.gpr 5 + (0 - (k * 8 + 7 + 1).toUInt64)).toNat = _
        rw [show vget lr.gpr 5 + (0 - (k * 8 + 7 + 1).toUInt64) = vget lr.gpr 5 - (k * 8 + 7 + 1).toUInt64 by
          rw [UInt64.zero_sub, ← UInt64.sub_eq_add_neg], sub_nat (by rw [base.2]; omega), base.2]
        omega
    refine (pops up1 (moved1.memory.trans mem) sp1).bind fun t2 ⟨up2, moved2, sp2, regs2⟩ => ?_
    refine (do_pop (by decide) up2 (x := vget lr.entry 5) ?_ (by decide)).mono fun t3 ⟨up3, moved3, sp3, regs3⟩ => ⟨up3, moved1.trans (moved2.trans moved3), ?_, fun y hy => ?_⟩
    · rw [moved2.memory, moved1.memory, mem]
      refine Holds.load sound ?_ (by omega) (by omega)
      rw [sp2, link]
      exact base.1
    · rw [sp3]
      exact (add_nat (n := 8) (by omega)).trans (by omega)
    · rw [regs3 y hy, regs2 y hy, regs1, ite_eq_right (Ne.symm hy)]
      by_cases y5 : (5 : UInt8) = y
      · subst y5; rw [ite_eq_left rfl, ite_eq_left five]; rfl
      · rw [ite_eq_right y5]
        by_cases there : y ∈ (pl.saved f).toList
        · rw [ite_eq_left there, ite_eq_left (callee y there)]
        · rw [ite_eq_right there]
          by_cases hc : y.toNat ∈ calleeSavedGprs
          · rw [ite_eq_left hc]; exact final y hc there fun _ => Ne.symm y5
          · rw [ite_eq_right hc]
  · rw [ite_eq_right h] at up
    have h' : pl.fp f = false := by simpa using h
    have link : pl.link f = 0 := ite_eq_right h
    have exact_ := fr.exact h'
    rw [List.append_assoc] at up
    have first : Does p code words l s full fun t => Upcoming code l t ((pl.saved f).toList.reverse.map .pop ++ rest) ∧ Moved s t ∧
        t.sp.toNat = e - pl.link f - 8 * (pl.saved f).size ∧ ∀ y, y ≠ 4 → t.reg y = s.reg y := by
      by_cases z : (pl.alloc f).frameBytes = 0
      · rw [ite_eq_left (by simpa using z)] at up
        exact .pure ⟨up, .refl s, by unfold Placement.bytes at exact_; omega, fun _ _ => rfl⟩
      · rw [ite_eq_right (by simpa using z)] at up
        refine (do_shrink up).mono fun t ⟨up1, moved, sp1, regs1⟩ => ⟨up1, moved, ?_, regs1⟩
        unfold Placement.bytes at exact_
        rw [sp1, add_nat (by omega)]
        omega
    refine first.bind fun t ⟨up1, moved1, sp1, regs1⟩ => (pops up1 (moved1.memory.trans mem) sp1).mono
      fun t2 ⟨up2, moved2, _sp2, regs2⟩ => ⟨up2, moved1.trans moved2, by omega, fun y hy => ?_⟩
    rw [regs2 y hy, regs1 y hy]
    by_cases there : y ∈ (pl.saved f).toList
    · rw [ite_eq_left there, ite_eq_left (callee y there)]
    · rw [ite_eq_right there]
      by_cases hc : y.toNat ∈ calleeSavedGprs
      · rw [ite_eq_left hc]; exact final y hc there fun t => absurd t h
      · rw [ite_eq_right hc]

end Martel.Semantics
