import Martel.Semantics.Calls.Enter

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

structure Mirror (pl : Placement) (f : FnId) (m : Memory) (e base : Nat) (s : Mach) (lr : Located) : Prop where
  gpr : s.gpr = lr.gpr
  vec : s.vec = lr.vec
  mask : s.mask = lr.mask
  framed : Framed pl f s.memory e base lr
  matched : Matches m s.memory

def Clobbered (pl : Placement) (f : FnId) (inst : Inst) (r : Nat) : Prop :=
  (isCallClobber pl.program.rc inst = true ∧ r ∈ callerSavedGprs) ∨ (isScratchClob inst = true ∧ r = 1) ∨
    ((pl.alloc f).needsFp (pl.program.func f) = true ∧ r = 5) ∨ r ∈ scratchGprs

theorem clobber_exact {inst : Inst} {lr : Located} (g : Vector Word 16) (v : Vector Vec512 32) (mk : Vector Word 8) (slot : Nat → Word)
    (gprs : ∀ r, r < 16 → ¬Clobbered pl f inst r → vget g r = vget lr.gpr r)
    (vecs : (isVecClobber inst && !(isRcCall pl.program.rc inst && rcKeepsVectors pl.program.funcs pl.program.rc)) = false → SameVecs lr.vec lr.mask v mk) :
    pl.clobber ⟨g, v, mk, slot⟩ f inst lr = { lr with gpr := g, vec := v, mask := mk } := by
  have eg : (pl.clobber ⟨g, v, mk, slot⟩ f inst lr).gpr = g := by
    refine vector_ext fun r lt => ?_
    rw [clobber_gpr _ _ _ _ lt]
    split
    · rfl
    · rename_i no
      exact (gprs r lt no).symm
  have ev : (pl.clobber ⟨g, v, mk, slot⟩ f inst lr).vec = v ∧ (pl.clobber ⟨g, v, mk, slot⟩ f inst lr).mask = mk := by
    unfold Placement.clobber
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · rename_i no
      obtain ⟨sv, sm⟩ := vecs (by simpa using no)
      constructor
      · apply Vector.ext
        intro i hi
        have := sv i hi
        by_cases h : i ∈ scratchVecs
        · simp only [scratchVecs, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> simp [scratchVecs, vset, vget]
        · have := this h
          simp only [scratchVecs, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
          simp only [vget, hi, dite_true] at this
          rw [this]
          simp [scratchVecs, vset, vget]
          grind
      · apply Vector.ext
        intro i hi
        have := sm i hi
        by_cases h : i = scratchMask
        · subst h
          simp [scratchMask, vset, vget]
        · have := this h
          simp only [vget, hi, dite_true] at this
          rw [this]
          simp only [scratchMask] at h ⊢
          simp [vset, vget]
          grind
  have rest : (pl.clobber ⟨g, v, mk, slot⟩ f inst lr).slots = lr.slots ∧ (pl.clobber ⟨g, v, mk, slot⟩ f inst lr).entry = lr.entry := by
    unfold Placement.clobber
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  generalize pl.clobber ⟨g, v, mk, slot⟩ f inst lr = out at *
  obtain ⟨_, _, _, _, _⟩ := out
  obtain ⟨h1, h2⟩ := ev
  obtain ⟨h3, h4⟩ := rest
  dsimp only at eg h1 h2 h3 h4
  subst eg h1 h2 h3 h4
  rfl

theorem def_place {pc : Nat} {vr : Virtual} {lr : Located} (h : pc < (pl.program.func f).insts.size) (now : Regs pl ct f pc vr lr)
    (some' : (pl.program.func f).insts[pc].defV.isSome = true) :
    Place pl f (pl.program.func f).insts[pc].defV (codeCells (codeOf (pl.cells f) (pl.program.func f).insts[pc].defV)) := by
  have good := ct.good f now.inRange
  obtain ⟨clean, _, _⟩ := flow good h now.clean
  have e := (released_free clean).1
  rw [some', ite_eq_left rfl] at e
  rw [e] at clean
  exact place_of good.located (release_clean (positive good.located) clean).2.1

theorem Framed.regs {w : Memory} {e sp : Nat} {lr lr' : Located} (h : Framed pl f w e sp lr) (slots : lr'.slots = lr.slots) (entry : lr'.entry = lr.entry)
    (four : vget lr'.gpr 4 = vget lr.gpr 4) (five : pl.fp f = true → vget lr'.gpr 5 = vget lr.gpr 5) : Framed pl f w e sp lr' :=
  ⟨h.low, h.high, h.align, h.room, h.exact, h.tight, slots ▸ h.count, fun i lt => by unfold slotWord; rw [slots]; exact h.slots i lt, fun i lt => entry ▸ h.saves i lt,
    fun fp => ⟨entry ▸ (h.base fp).1, by rw [five fp]; exact (h.base fp).2⟩, four ▸ h.spReg⟩

theorem slot_word (s : Mach) (off : Nat) (h : s.sp.toNat + off < 2 ^ 64) : (s.slot off).toNat = s.sp.toNat + off := add_nat h

theorem Mirror.slot {m : Memory} {e base : Nat} {s : Mach} {lr : Located} (mir : Mirror pl f m e base s lr) (sized : Sized pl f)
    (dead : ∀ y, base + pl.base f ≤ y → y < e → ¬InFrames s.memory.frames y) {i : Nat} (lt : i < pl.slotCount f) (x : Word) :
    ∃ w', s.memory.put (s.slot (pl.base f + 8 * i)) 8 x = some w' ∧ Mirror pl f m e base { s with memory := w' } { lr with slots := aset lr.slots i x } ∧
      ∀ y, s.memory.InStack y → e ≤ y → w'.byte y = s.memory.byte y := by
  have fr := mir.framed
  have room := fr.room
  have high := fr.high
  have low := fr.low
  have cap := mir.matched.right.high
  have end_ := pl.slot_end (f := f)
  have data := sized.data
  have sp : s.sp.toNat = base := by unfold Mach.sp rsp; rw [mir.gpr]; exact fr.spReg
  have at_ : (s.slot (pl.base f + 8 * i)).toNat = base + pl.base f + 8 * i := by rw [slot_word s _ (by omega), sp]; omega
  obtain ⟨w', put, matched, holds, beyond⟩ := mir.matched.put_dead (a := s.slot (pl.base f + 8 * i)) x (by omega) (by omega) fun y lo hi => dead y (by omega) (by omega)
  rw [at_] at holds beyond
  obtain ⟨lows, highs, _⟩ := same_stack mir.matched matched
  have keep {a : Nat} {z : Word} (h : Holds s.memory a z) (lo : base + pl.base f ≤ a) (hi : a + 8 ≤ e + 8) (apart : a + 8 ≤ base + pl.base f + 8 * i ∨ base + pl.base f + 8 * i + 8 ≤ a) :
      Holds w' a z := fun k kt => by
    rw [beyond _ ⟨by omega, by omega⟩ (by omega)]
    exact h k kt
  have link : pl.fp f = true → pl.link f = 8 := fun h => ite_eq_left h
  refine ⟨w', put, ⟨mir.gpr, mir.vec, mir.mask, ⟨?_, ?_, fr.align, fr.room, fr.exact, fr.tight, (size_aset _ _ _).trans fr.count, fun j jt => ?_, fun j jt => ?_, fun fp => ⟨?_, (fr.base fp).2⟩, fr.spReg⟩, matched⟩,
    fun y iny ey => beyond y iny (by omega)⟩
  · show w'.stackLow ≤ base; omega
  · show e + 8 ≤ w'.stackHigh; omega
  · unfold slotWord
    rw [arrGetD_aset_of]
    by_cases same : i = j
    · subst same
      rw [ite_eq_left ⟨rfl, by rw [fr.count]; exact lt⟩]
      exact holds
    · rw [ite_eq_right (fun h => same h.1)]
      exact keep (fr.slots j jt) (by omega) (by omega) (by omega)
  · exact keep (fr.saves j jt) (by omega) (by omega) (by omega)
  · have := link fp
    exact keep (fr.base fp).1 (by omega) (by omega) (by omega)

theorem Mirror.slots {m : Memory} {e base : Nat} (sized : Sized pl f) : ∀ (xs : List Word) {i : Nat} {s : Mach} {lr : Located}, Mirror pl f m e base s lr →
    (∀ y, base + pl.base f ≤ y → y < e → ¬InFrames s.memory.frames y) → i + xs.length ≤ pl.slotCount f →
    ∃ w', s.memory.putWords (s.slot (pl.base f + 8 * i)) xs = some w' ∧ Mirror pl f m e base { s with memory := w' } { lr with slots := setSlots lr.slots i xs } ∧
      ∀ y, s.memory.InStack y → e ≤ y → w'.byte y = s.memory.byte y
  | [], i, s, lr, mir, _, _ => ⟨s.memory, rfl, mir, fun _ _ _ => rfl⟩
  | x :: xs, i, s, lr, mir, dead, fits => by
    rw [List.length_cons] at fits
    obtain ⟨w1, put, mir1, same1⟩ := mir.slot sized dead (i := i) (by omega) x
    obtain ⟨low1, high1, frames1⟩ := same_stack mir.matched mir1.matched
    obtain ⟨w2, puts, mir2, same2⟩ := mir1.slots sized xs (i := i + 1) (by rw [frames1]; exact dead) (by omega)
    refine ⟨w2, ?_, mir2, fun y iny ey => (same2 y (by unfold Memory.InStack at *; rwa [low1, high1]) ey).trans (same1 y iny ey)⟩
    rw [Memory.putWords, put, Option.bind_some, ← puts]
    congr 1
    show s.sp + _ + 8 = s.sp + _
    rw [UInt64.add_assoc]
    congr 1
    apply UInt64.toNat_inj.mp
    simp
    omega

theorem Mirror.write {m : Memory} {e base : Nat} {s : Mach} {lr : Located} (mir : Mirror pl f m e base s lr) (sized : Sized pl f) (ours : Ours pl code)
    (dead : ∀ y, base + pl.base f ≤ y → y < e → ¬InFrames s.memory.frames y) {v : VReg} {cs : List Nat} (place : Place pl f v cs) {x : Val}
    (cls : x.regClass = vregClass (pl.program.func f) v) {lr' : Located} (put : pl.put f lr v x = .ok lr') :
    ∃ s', s.writeV pl.program code f v x = some s' ∧ Mirror pl f m e base s' lr' ∧ s'.place = s.place ∧
      ∀ y, s.memory.InStack y → e ≤ y → s'.memory.byte y = s.memory.byte y := by
  have loc : (code.placement pl.program).loc f v = pl.loc f v := by
    unfold Placement.loc Placement.alloc Code.placement
    rw [ours.allocations]
  unfold Placement.put at put
  unfold Mach.writeV
  rw [loc]
  cases place with
  | gpr r hc hl home =>
    rw [hc] at cls
    rw [hl] at put ⊢
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    cases put
    obtain ⟨quiet, five⟩ := home_quiet home
    refine ⟨_, rfl, ⟨?_, mir.vec, mir.mask, mir.framed.regs rfl rfl ?_ ?_, mir.matched⟩, rfl, fun _ _ _ => rfl⟩
    · dsimp only; rw [mir.gpr]
    · exact vget_vset_ne _ _ fun h => quiet.2.2.1 (UInt8.toNat_inj.mp h)
    · exact fun fp => vget_vset_ne _ _ fun h => five fp (UInt8.toNat_inj.mp h)
  | vec r hc hl lt =>
    rw [hc] at cls
    rw [hl] at put ⊢
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    cases put
    exact ⟨_, rfl, ⟨mir.gpr, by dsimp only; rw [mir.vec], mir.mask, mir.framed.regs rfl rfl rfl fun _ => rfl, mir.matched⟩, rfl, fun _ _ _ => rfl⟩
  | mask r hc hl ge lt =>
    rw [hc] at cls
    rw [hl] at put ⊢
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    cases put
    exact ⟨_, rfl, ⟨mir.gpr, mir.vec, by dsimp only; rw [mir.mask], mir.framed.regs rfl rfl rfl fun _ => rfl, mir.matched⟩, rfl, fun _ _ _ => rfl⟩
  | word off hc hl fits room =>
    rw [hl] at put ⊢
    have at_ := slot_at fits
    have one (x : Word) (put : (do let i ← pl.slot f off 8; pure { lr with slots := aset lr.slots i x } : Eval Located) = .ok lr') :
        ∃ s', (s.memory.put (s.slot off) 8 x).map (fun memory => { s with memory }) = some s' ∧ Mirror pl f m e base s' lr' ∧ s'.place = s.place ∧
          ∀ y, s.memory.InStack y → e ≤ y → s'.memory.byte y = s.memory.byte y := by
      rw [slot_ok fits] at put
      cases put
      obtain ⟨w', done, mir', same⟩ := mir.slot sized dead room x
      rw [at_] at done
      exact ⟨_, by rw [done]; rfl, mir', rfl, same⟩
    cases x with
    | word x => exact one x put
    | mask x => exact one x put
    | vec x => exact absurd cls.symm hc
  | wide off hc hl fits room =>
    rw [hc] at cls
    rw [hl] at put ⊢
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    rename_i x
    dsimp only at put ⊢
    rw [slot_ok fits] at put
    cases put
    have at_ : pl.base f + 8 * pl.slotIndex f off = off := by
      refine slot_at ?_
      simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq] at fits ⊢
      exact ⟨fits.1, by omega⟩
    obtain ⟨w', done, mir', same⟩ := mir.slots sized x.words (i := pl.slotIndex f off) dead room
    rw [at_] at done
    exact ⟨_, by rw [done]; rfl, mir', rfl, same⟩

end Martel.Semantics
