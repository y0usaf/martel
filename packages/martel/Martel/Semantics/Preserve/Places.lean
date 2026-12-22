import Martel.Semantics.Preserve.Registers
import Martel.Semantics.Preserve.Owners

namespace Martel.Semantics

open Martel.Ir

variable {pl : Placement} {f : FnId}

def Placement.slotIndex (pl : Placement) (f : FnId) (off : Nat) : Nat := (off - (pl.program.func f).slotBase) / 8

def Placement.slotCount (pl : Placement) (f : FnId) : Nat := ((pl.alloc f).frameBytes - (pl.program.func f).slotBase) / 8

inductive Place (pl : Placement) (f : FnId) (v : VReg) : List Nat → Prop where
  | gpr (r : UInt8) : vregClass (pl.program.func f) v = .gpr → pl.loc f v = .reg r →
      (pl.alloc f).gprHome (pl.program.func f) r = true → Place pl f v [r.toNat]
  | vec (r : UInt8) : vregClass (pl.program.func f) v = .vec → pl.loc f v = .reg r →
      r.toNat < 14 → Place pl f v [16 + pl.slotCount f + r.toNat]
  | mask (r : UInt8) : vregClass (pl.program.func f) v = .mask → pl.loc f v = .reg r →
      1 ≤ r.toNat → r.toNat < 7 → Place pl f v [16 + pl.slotCount f + 32 + r.toNat]
  | word (off : Nat) : vregClass (pl.program.func f) v ≠ .vec → pl.loc f v = .spill off →
      slotFits (pl.program.func f) (pl.alloc f) off 8 = true → pl.slotIndex f off < pl.slotCount f → Place pl f v [16 + pl.slotIndex f off]
  | wide (off : Nat) : vregClass (pl.program.func f) v = .vec → pl.loc f v = .spill off →
      slotFits (pl.program.func f) (pl.alloc f) off 64 = true → pl.slotIndex f off + 8 ≤ pl.slotCount f →
      Place pl f v (List.range' (16 + pl.slotIndex f off) 8)

theorem slot_room {off n : Nat} (h : slotFits (pl.program.func f) (pl.alloc f) off (8 * n) = true) :
    pl.slotIndex f off + n ≤ pl.slotCount f := by
  simp only [slotFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have base : (pl.program.func f).slotBase % 8 = 0 := by simp [IrFunc.slotBase, alignUp]
  unfold Placement.slotIndex Placement.slotCount
  omega

theorem code_loc (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs) {v : VReg} (h : codeOf (pl.cells f) v ≠ badCell) :
    codeOf (pl.cells f) v = locCell (pl.program.func f) (pl.alloc f) (vregClass (pl.program.func f) v) (pl.loc f v) := by
  have e : pl.cells f = locCells (pl.program.func f) (pl.alloc f) := rfl
  rw [e] at h ⊢
  unfold codeOf arrGetD at h ⊢
  split at h
  · rename_i lt
    have lt' : v.idx < (pl.program.func f).nVRegs := by simpa [locCells] using lt
    simp [locCells, vregClass, Placement.loc, arrGetD, located, lt']
  · exact absurd rfl h

theorem code_lt {v : VReg} (h : codeOf (pl.cells f) v ≠ badCell) : v.idx < (pl.program.func f).nVRegs := by
  have e : pl.cells f = locCells (pl.program.func f) (pl.alloc f) := rfl
  rw [e] at h
  unfold codeOf arrGetD at h
  split at h
  · rename_i lt
    simpa [locCells] using lt
  · exact absurd rfl h

theorem place_of (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs) {v : VReg} (h : codeOf (pl.cells f) v ≠ badCell) :
    Place pl f v (codeCells (codeOf (pl.cells f) v)) := by
  have e := code_loc located h
  rw [e] at h ⊢
  have single (n : Nat) : codeCells (2 * n) = [n] := by simp [codeCells]
  have eight (n : Nat) : codeCells (2 * n + 1) = List.range' n 8 := by
    rw [codeCells, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]
  cases hc : vregClass (pl.program.func f) v <;> cases hl : pl.loc f v <;> simp only [hc, hl] at h <;> unfold locCell at h ⊢ <;>
    dsimp only at h ⊢ <;> split at h <;> try exact absurd rfl h
  all_goals rename_i ok; simp only [ok, ite_true]
  · rw [single]; exact .gpr _ hc hl ok
  · rw [single]; exact .word _ (by simp [hc]) hl ok (slot_room (n := 1) ok)
  · rw [single]; exact .vec _ hc hl (UInt8.lt_iff_toNat_lt.mp ok)
  · rw [eight]
    rw [Bool.and_eq_true] at ok
    exact .wide _ hc hl ok.2 (slot_room (n := 8) ok.2)
  · rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
    rw [single]; exact .mask _ hc hl (UInt8.le_iff_toNat_le.mp ok.1) (UInt8.lt_iff_toNat_lt.mp ok.2)
  · rw [single]; exact .word _ (by simp [hc]) hl ok (slot_room (n := 1) ok)

theorem positive (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs) : Positive (pl.cells f) := by
  intro v h
  have e := code_loc located h
  rw [e] at h ⊢
  generalize vregClass (pl.program.func f) v = c at h ⊢
  generalize pl.loc f v = l at h ⊢
  unfold locCell at h ⊢
  split at h <;> split at h <;> try exact absurd rfl h
  all_goals rename_i ok; simp only [ok, ite_true, slotCell, vecCell]
  · simp only [Allocation.gprHome, gprCallerHomes, gprCallee6, Bool.or_eq_true, Bool.and_eq_true] at ok
    rcases ok with ok | ok
    · simp at ok; omega
    · have := ok.1.1
      simp at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals omega

theorem home_lt {r : UInt8} (h : (pl.alloc f).gprHome (pl.program.func f) r = true) : r.toNat < 16 := by
  simp only [Allocation.gprHome, gprCallerHomes, gprCallee6, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ok | ok
  · simp at ok; omega
  · have := ok.1.1
    simp at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem size_setSlots : ∀ (ws : List Word) (s : Array Word) (i : Nat), (setSlots s i ws).size = s.size
  | [], _, _ => rfl
  | _ :: ws, s, i => by rw [setSlots, size_setSlots ws, size_aset]

theorem setSlots_other : ∀ (ws : List Word) (s : Array Word) (i j : Nat), j < i ∨ i + ws.length ≤ j →
    arrGetD (setSlots s i ws) j 0 = arrGetD s j 0
  | [], _, _, _, _ => rfl
  | w :: ws, s, i, j, h => by
    rw [List.length_cons] at h
    rw [setSlots, setSlots_other ws _ _ _ (by omega), arrGetD_aset_of, ite_eq_right (by omega)]

theorem setSlots_at : ∀ (ws : List Word) (s : Array Word) (i k : Nat) (h : k < ws.length), i + ws.length ≤ s.size →
    arrGetD (setSlots s i ws) (i + k) 0 = ws[k]
  | w :: ws, s, i, 0, _, room => by
    rw [List.length_cons] at room
    rw [setSlots, setSlots_other _ _ _ _ (by omega), arrGetD_aset_of, ite_eq_left (by omega)]
    rfl
  | w :: ws, s, i, k + 1, h, room => by
    rw [List.length_cons] at room h
    rw [setSlots, show i + (k + 1) = i + 1 + k by omega, setSlots_at ws _ _ k (by omega) (by rw [size_aset]; omega)]
    rfl

theorem slotVec_setSlots (lr : Located) (i : Nat) (x : Vec512) (room : i + 8 ≤ lr.slots.size) :
    slotVec { lr with slots := setSlots lr.slots i x.words } i = x := by
  have k (n : Nat) (h : n < 8) := setSlots_at x.words lr.slots i n h room
  have k0 := k 0 (by decide)
  simp only [slotVec, slotWord, k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide),
    k 6 (by decide), k 7 (by decide)]
  rw [Nat.add_zero] at k0
  rw [k0]
  rfl

theorem slotVec_congr {a b : Located} {i : Nat} (h : ∀ j, i ≤ j → j < i + 8 → slotWord a j = slotWord b j) : slotVec a i = slotVec b i := by
  simp only [slotVec, h i (by omega) (by omega), h (i + 1) (by omega) (by omega), h (i + 2) (by omega) (by omega),
    h (i + 3) (by omega) (by omega), h (i + 4) (by omega) (by omega), h (i + 5) (by omega) (by omega),
    h (i + 6) (by omega) (by omega), h (i + 7) (by omega) (by omega)]

theorem slot_ok {off n : Nat} (h : slotFits (pl.program.func f) (pl.alloc f) off n = true) : pl.slot f off n = .ok (pl.slotIndex f off) := by
  simp only [Placement.slot, h, ite_true]
  rfl

theorem read_congr {v : VReg} {cs : List Nat} (p : Place pl f v cs) {a b : Located}
    (gpr : ∀ r, r < 16 → r ∈ cs → vget a.gpr r = vget b.gpr r)
    (vec : ∀ r, r < 14 → 16 + pl.slotCount f + r ∈ cs → vget a.vec r = vget b.vec r)
    (mask : ∀ r, 1 ≤ r → r < 7 → 16 + pl.slotCount f + 32 + r ∈ cs → vget a.mask r = vget b.mask r)
    (slots : ∀ i, i < pl.slotCount f → 16 + i ∈ cs → slotWord a i = slotWord b i) : pl.read f a v = pl.read f b v := by
  unfold Placement.read
  cases p with
  | gpr r hc hl home => rw [hc, hl]; dsimp only; rw [gpr r.toNat (home_lt home) (by simp)]
  | vec r hc hl lt => rw [hc, hl]; dsimp only; rw [vec r.toNat lt (by simp)]
  | mask r hc hl ge lt => rw [hc, hl]; dsimp only; rw [mask r.toNat ge lt (by simp)]
  | word off hc hl fits room =>
    rw [hl]
    cases h : vregClass (pl.program.func f) v with
    | vec => exact absurd h hc
    | gpr | mask =>
      dsimp only
      rw [slot_ok fits]
      show Except.ok _ = Except.ok _
      rw [slots _ room (by simp)]
  | wide off hc hl fits room =>
    rw [hc, hl]
    dsimp only
    rw [slot_ok fits]
    show Except.ok _ = Except.ok _
    rw [slotVec_congr fun j lo hi => slots j (by omega) (by simp only [List.mem_range'_1]; omega)]

structure Stored (pl : Placement) (f : FnId) (cs : List Nat) (a b : Located) : Prop where
  entry : b.entry = a.entry
  size : b.slots.size = a.slots.size
  gpr : ∀ r, r < 16 → r ∉ cs → vget b.gpr r = vget a.gpr r
  vec : ∀ r, r < 14 → 16 + pl.slotCount f + r ∉ cs → vget b.vec r = vget a.vec r
  mask : ∀ r, 1 ≤ r → r < 7 → 16 + pl.slotCount f + 32 + r ∉ cs → vget b.mask r = vget a.mask r
  slots : ∀ i, i < pl.slotCount f → 16 + i ∉ cs → slotWord b i = slotWord a i

theorem stored_wide (lr : Located) (i : Nat) (ws : List Word) (len : ws.length = 8) :
    Stored pl f (List.range' (16 + i) 8) lr { lr with slots := setSlots lr.slots i ws } := by
  refine ⟨rfl, size_setSlots _ _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun j _ no => ?_⟩
  simp only [List.mem_range'_1] at no
  exact setSlots_other _ _ _ _ (by omega)

theorem put_ok {v : VReg} {cs : List Nat} (p : Place pl f v cs) {lr : Located} {x : Val} (size : lr.slots.size = pl.slotCount f)
    (cls : x.regClass = vregClass (pl.program.func f) v) :
    ∃ lr', pl.put f lr v x = .ok lr' ∧ pl.read f lr' v = .ok x ∧ Stored pl f cs lr lr' := by
  unfold Placement.put Placement.read
  cases p with
  | gpr r hc hl home =>
    rw [hc] at cls ⊢
    rw [hl]
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    refine ⟨_, rfl, ?_, rfl, rfl, fun i _ no => vget_vset_ne _ _ ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · dsimp only
      rw [vget_vset_eq _ _ _ (home_lt home)]
      rfl
    · simpa [eq_comm] using no
  | vec r hc hl lt =>
    rw [hc] at cls ⊢
    rw [hl]
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    refine ⟨_, rfl, ?_, rfl, rfl, fun _ _ _ => rfl, fun i _ no => vget_vset_ne _ _ ?_, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
    · dsimp only
      rw [vget_vset_eq _ _ _ (by omega)]
      rfl
    · simp only [List.mem_singleton] at no; omega
  | mask r hc hl ge lt =>
    rw [hc] at cls ⊢
    rw [hl]
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    refine ⟨_, rfl, ?_, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun i _ _ no => vget_vset_ne _ _ ?_, fun _ _ _ => rfl⟩
    · dsimp only
      rw [vget_vset_eq _ _ _ (by omega)]
      rfl
    · simp only [List.mem_singleton] at no; omega
  | word off hc hl fits room =>
    rw [hl]
    have back (w : Word) : slotWord { lr with slots := aset lr.slots (pl.slotIndex f off) w } (pl.slotIndex f off) = w := by
      rw [slotWord, arrGetD_aset_of, ite_eq_left (by omega)]
    have other (w : Word) (i : Nat) (no : 16 + i ∉ [16 + pl.slotIndex f off]) :
        slotWord { lr with slots := aset lr.slots (pl.slotIndex f off) w } i = slotWord lr i := by
      simp only [List.mem_singleton] at no
      rw [slotWord, arrGetD_aset_of, ite_eq_right (by omega)]
      rfl
    cases x <;> simp only [Val.regClass] at cls <;> rw [← cls] at hc ⊢ <;> dsimp only <;> try rw [slot_ok fits]
    · refine ⟨_, rfl, ?_, rfl, size_aset _ _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun i _ no => other _ i no⟩
      show Except.ok _ = Except.ok _
      rw [back]
    · exact absurd rfl hc
    · refine ⟨_, rfl, ?_, rfl, size_aset _ _ _, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun i _ no => other _ i no⟩
      show Except.ok _ = Except.ok _
      rw [back]
  | wide off hc hl fits room =>
    rw [hc] at cls ⊢
    rw [hl]
    cases x <;> simp only [Val.regClass, reduceCtorEq] at cls
    dsimp only
    rw [slot_ok fits]
    refine ⟨_, rfl, ?_, stored_wide lr _ _ rfl⟩
    show Except.ok _ = Except.ok _
    rw [slotVec_setSlots _ _ _ (by omega)]

theorem Stored.read {cs : List Nat} {a b : Located} (s : Stored pl f cs a b) {w : VReg} {ws : List Nat} (p : Place pl f w ws)
    (apart : ∀ c ∈ ws, c ∉ cs) : pl.read f b w = pl.read f a w :=
  read_congr p (fun r lt h => s.gpr r lt (apart _ h)) (fun r lt h => s.vec r lt (apart _ h))
    (fun r ge lt h => s.mask r ge lt (apart _ h)) (fun i lt h => s.slots i lt (apart _ h))

theorem home_saved {r : UInt8} (h : (pl.alloc f).gprHome (pl.program.func f) r = true) (callee : r.toNat ∈ calleeSavedGprs) :
    (pl.alloc f).savesGpr (pl.program.func f) r = true := by
  simp only [Allocation.gprHome, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · simp [gprCallerHomes] at h
    simp [calleeSavedGprs] at callee
    omega
  · simp only [Allocation.savesGpr, h.1.2, Bool.true_or]

theorem Stored.kept {v : VReg} {cs : List Nat} {a b : Located} {vr vr' : Virtual} (s : Stored pl f cs a b) (p : Place pl f v cs)
    (width : vr'.size = vr.size) (k : Kept pl f vr a) : Kept pl f vr' b := by
  refine ⟨width.trans k.width, s.size.trans k.slots, fun r hr no => ?_⟩
  rw [s.entry, s.gpr r (calleeSaved_lt hr), k.saved r hr no]
  intro mem
  cases p with
  | gpr q hc hl home =>
    simp only [List.mem_singleton] at mem
    subst mem
    rw [show q.toNat.toUInt8 = q by simp, home_saved home hr] at no
    exact absurd no (by decide)
  | vec | mask | word => have := calleeSaved_lt hr; simp only [List.mem_singleton] at mem; omega
  | wide => have := calleeSaved_lt hr; simp only [List.mem_range'_1] at mem; omega

end Martel.Semantics
