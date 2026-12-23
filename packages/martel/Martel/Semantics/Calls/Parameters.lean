import Martel.Semantics.Calls.Arguments

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch} {a : Allocation}

def Content (reg : UInt8 → Word) (w : Memory) (sp : Nat) (loc : Loc) (x : Word) : Prop :=
  match loc with
  | .reg r => reg r = x
  | .spill off => Holds w (sp + off) x

def LocApart : Loc → Loc → Prop
  | .reg r, .reg q => r ≠ q
  | .spill x, .spill y => x + 8 ≤ y ∨ y + 8 ≤ x
  | _, _ => True

theorem LocApart.symm {x y : Loc} (h : LocApart x y) : LocApart y x := by
  cases x <;> cases y <;> simp only [LocApart] at * <;> first | exact Ne.symm h | exact h.symm

def Fits (fp : Bool) (lo hi : Nat) (loc : Loc) : Prop :=
  match loc with
  | .reg r => Quiet4 r ∧ (fp = true → r ≠ 5)
  | .spill off => lo ≤ off ∧ off + 8 ≤ hi

structure Touches (m : Memory) (s t : Mach) (sp : Nat) (locs : List Loc) : Prop where
  matched : Matches m t.memory
  regs : ∀ y, y ≠ 0 → .reg y ∉ locs → t.reg y = s.reg y
  bytes : ∀ y, s.memory.InStack y → (∀ off, .spill off ∈ locs → y < sp + off ∨ sp + off + 8 ≤ y) → t.memory.byte y = s.memory.byte y
  vec : t.vec = s.vec
  mask : t.mask = s.mask
  block : t.place.block = s.place.block

theorem Touches.none {m : Memory} {s : Mach} {sp : Nat} (e : Matches m s.memory) (locs : List Loc) : Touches m s s sp locs :=
  ⟨e, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem Touches.trans {m : Memory} {s t u : Mach} {sp : Nat} {xs ys zs : List Loc} (h : Touches m s t sp xs) (k : Touches m t u sp ys) (e : Matches m s.memory)
    (xz : ∀ x ∈ xs, x ∈ zs) (yz : ∀ y ∈ ys, y ∈ zs) : Touches m s u sp zs := by
  obtain ⟨low, high, _⟩ := same_stack e h.matched
  exact ⟨k.matched, fun y h0 no => (k.regs y h0 fun h => no (yz _ h)).trans (h.regs y h0 fun h => no (xz _ h)),
    fun y iny out => (k.bytes y (by unfold Memory.InStack at *; rwa [low, high]) fun off h => out off (yz _ h)).trans (h.bytes y iny fun off h => out off (xz _ h)),
    k.vec.trans h.vec, k.mask.trans h.mask, k.block.trans h.block⟩

theorem Touches.wider {m : Memory} {s t : Mach} {sp : Nat} {xs zs : List Loc} (h : Touches m s t sp xs) (xz : ∀ x ∈ xs, x ∈ zs) : Touches m s t sp zs :=
  ⟨h.matched, fun y h0 no => h.regs y h0 fun h => no (xz _ h), fun y iny out => h.bytes y iny fun off h => out off (xz _ h), h.vec, h.mask, h.block⟩

theorem Touches.content {m : Memory} {s t : Mach} {sp lo hi : Nat} {fp : Bool} {xs : List Loc} (h : Touches m s t sp xs) {loc : Loc} {x : Word} (fits : Fits fp lo hi loc)
    (low : s.memory.stackLow ≤ sp) (high : sp + hi ≤ s.memory.stackHigh) (apart : ∀ y ∈ xs, LocApart loc y) (c : Content s.reg s.memory sp loc x) :
    Content t.reg t.memory sp loc x := by
  cases loc with
  | reg r => exact (h.regs r fits.1.1 fun mem => apart _ mem rfl).trans c
  | spill off =>
    intro k lt
    have := fits.2
    rw [h.bytes _ ⟨by omega, by omega⟩ fun off' mem => ?_]
    · exact c k lt
    · have : off + 8 ≤ off' ∨ off' + 8 ≤ off := apart _ mem
      omega

theorem store_touches {m : Memory} {s t : Mach} {sp off : Nat} {x : Word} {rest : List Op} {r : UInt8} (up : Upcoming code l s (.store 4 off r :: rest))
    (e : Matches m s.memory) (spe : s.sp.toNat = sp) (value : s.reg r = x) (low : s.memory.stackLow ≤ sp) (high : sp + off + 8 ≤ s.memory.stackHigh)
    (dead : ∀ y, sp + off ≤ y → y < sp + off + 8 → ¬InFrames s.memory.frames y) {full : Prop} (_ : t = s) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Touches m s t sp [.spill off] ∧ Content t.reg t.memory sp (.spill off) x ∧ t.gpr = s.gpr := by
  have top := e.right.high
  refine (do_store (m := m) (a := sp + off) up e (by rw [offset_nat (by rw [← sp_reg]; omega), ← sp_reg, spe]) (by omega) (by omega) dead).mono
    fun u ⟨up1, gpr, vec, mask, block, st⟩ => ⟨up1, ⟨st.matched, fun y _ _ => by unfold Mach.reg; rw [gpr], fun y iny out => st.beyond y iny (out off (by simp)), vec, mask, block⟩,
      value ▸ st.holds, gpr⟩

theorem saved_params {m : Memory} {sp hi lo : Nat} {fp : Bool} (reg : UInt8 → Word) : ∀ (zs : List (Loc × UInt8)) {s : Mach} {rest : List Op} {full : Prop},
    (∀ z ∈ zs, Fits fp lo hi z.1 ∧ z.2 ≠ 0) → (zs.map (·.1)).Pairwise LocApart → (∀ y, y ≠ 0 → s.reg y = reg y) → Matches m s.memory → s.sp.toNat = sp →
    s.memory.stackLow ≤ sp → sp + hi ≤ s.memory.stackHigh → (∀ y, sp + lo ≤ y → y < sp + hi → ¬InFrames s.memory.frames y) →
    Upcoming code l s ((zs.filterMap fun (d, r) => match d with | .spill off => some (Op.store 4 off r) | .reg _ => none) ++ rest) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ (∃ xs, Touches m s t sp xs ∧ ∀ x ∈ xs, x ∈ zs.map (·.1) ∧ ∃ off, x = .spill off) ∧ t.gpr = s.gpr ∧
      ∀ z ∈ zs, ∀ off, z.1 = .spill off → Content t.reg t.memory sp z.1 (reg z.2)
  | [], s, rest, full, _, _, _, e, _, _, _, _, up => .pure ⟨up, ⟨[], .none e _, fun _ h => absurd h List.not_mem_nil⟩, rfl, fun _ h => absurd h List.not_mem_nil⟩
  | (d, r) :: zs, s, rest, full, fits, apart, regs, e, spe, low, high, dead, up => by
    rw [List.map_cons, List.pairwise_cons] at apart
    rw [List.filterMap_cons] at up
    have more : ∀ z ∈ zs, Fits fp lo hi z.1 ∧ z.2 ≠ 0 := fun z h => fits z (List.mem_cons_of_mem _ h)
    obtain ⟨fit, r0⟩ := fits (d, r) (List.mem_cons_self ..)
    cases d with
    | reg q =>
      refine (saved_params reg zs more apart.2 regs e spe low high dead up).mono fun t ⟨up', ⟨xs, touch, sub⟩, gpr, got⟩ =>
        ⟨up', ⟨xs, touch, fun x h => ⟨List.mem_cons_of_mem _ (sub x h).1, (sub x h).2⟩⟩, gpr, fun z h off ez => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · cases ez
      · exact got z h off ez
    | spill off =>
      have fit : lo ≤ off ∧ off + 8 ≤ hi := fit
      refine (store_touches (t := s) up e spe (regs r r0) low (by omega) (fun y l u => dead y (by omega) (by omega)) rfl).bind fun t ⟨up1, touch1, got1, gpr1⟩ => ?_
      obtain ⟨low1, high1, frames1⟩ := same_stack e touch1.matched
      have sp1 : t.sp.toNat = sp := by rw [← spe]; unfold Mach.sp; rw [gpr1]
      refine (saved_params reg zs more apart.2 (fun y h => (touch1.regs y h (by simp)).trans (regs y h)) touch1.matched sp1 (by omega) (by omega) (by rw [frames1]; exact dead) up1).mono
        fun u ⟨up', ⟨xs, touch, sub⟩, gpr, got⟩ => ⟨up', ⟨.spill off :: xs, touch1.trans touch e (by simp) (by simp +contextual), fun x h => ?_⟩, gpr.trans gpr1, fun z h off' ez => ?_⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨List.mem_cons_self .., off, rfl⟩
        · exact ⟨List.mem_cons_of_mem _ (sub x h).1, (sub x h).2⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact touch.content (fp := fp) (lo := lo) (hi := hi) fit (by omega) (by omega) (fun y h => apart.1 y (sub y h).1) got1
        · exact got z h off' ez

theorem stacked_params {m w : Memory} {sp hi lo e : Nat} : ∀ (zs : List (Loc × Int)) (val : Loc × Int → Word) {s : Mach} {rest : List Op} {full : Prop},
    (∀ z ∈ zs, Fits true lo hi z.1 ∧ ∃ k : Nat, z.2 = (k : Int) ∧ 16 ≤ k ∧ e + k ≤ w.stackHigh ∧ Holds w (e - 8 + k) (val z)) → (zs.map (·.1)).Pairwise LocApart →
    (∀ y, w.InStack y → e ≤ y → s.memory.byte y = w.byte y) → w.stackLow = s.memory.stackLow → w.stackHigh = s.memory.stackHigh →
    Matches m s.memory → s.sp.toNat = sp → (s.reg 5).toNat = e - 8 → 8 ≤ e →
    s.memory.stackLow ≤ sp → sp + hi ≤ e → e ≤ s.memory.stackHigh → (∀ y, sp + lo ≤ y → y < sp + hi → ¬InFrames s.memory.frames y) →
    Upcoming code l s ((zs.flatMap fun (d, off) => match d with
      | .reg r => [Op.load r 5 off]
      | .spill slot => [.load gprScratchA 5 off, .store 4 slot gprScratchA]) ++ rest) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ Touches m s t sp (zs.map (·.1)) ∧ t.sp.toNat = sp ∧ ∀ z ∈ zs, Content t.reg t.memory sp z.1 (val z)
  | [], _, s, rest, full, _, _, _, _, _, e, spe, _, _, _, _, _, _, up => .pure ⟨up, .none e _, spe, fun _ h => absurd h List.not_mem_nil⟩
  | (d, off) :: zs, val, s, rest, full, fits, apart, above, lw, hw, matched, spe, five, pos, low, high, top, dead, up => by
    have cap := matched.right.high
    rw [List.map_cons, List.pairwise_cons] at apart
    rw [List.flatMap_cons, List.append_assoc] at up
    have more : ∀ z ∈ zs, Fits true lo hi z.1 ∧ ∃ k : Nat, z.2 = (k : Int) ∧ 16 ≤ k ∧ e + k ≤ w.stackHigh ∧ Holds w (e - 8 + k) (val z) :=
      fun z h => fits z (List.mem_cons_of_mem _ h)
    obtain ⟨fit, k, ek, k16, inside, holds⟩ := fits (d, off) (List.mem_cons_self ..)
    dsimp only at ek
    subst ek
    have from5 : (s.reg 5 + X86.toU64 (k : Int)).toNat = e - 8 + k := by rw [offset_nat (by omega), five]
    have value : s.memory.whole.load (s.reg 5 + X86.toU64 (k : Int)) 8 = some (val (d, (k : Int))) := by
      refine Holds.load matched.right ?_ (by omega) (by omega)
      rw [from5]
      intro j lt
      rw [above _ ⟨by omega, by omega⟩ (by omega)]
      exact holds j lt
    have go {t : Mach} (up1 : Upcoming code l t ((zs.flatMap fun (d, off) => match d with
          | .reg r => [Op.load r 5 off]
          | .spill slot => [.load gprScratchA 5 off, .store 4 slot gprScratchA]) ++ rest))
        (touch1 : Touches m s t sp [d]) (sp1 : t.sp.toNat = sp) (got1 : Content t.reg t.memory sp d (val (d, (k : Int)))) :
        Does p code words l t full fun t => Upcoming code l t rest ∧ Touches m s t sp (((d, (k : Int)) :: zs).map (·.1)) ∧ t.sp.toNat = sp ∧
          ∀ z ∈ (d, (k : Int)) :: zs, Content t.reg t.memory sp z.1 (val z) := by
      obtain ⟨low1, high1, frames1⟩ := same_stack matched touch1.matched
      refine (stacked_params zs val more apart.2 (fun y iny ey => ?_) (by omega) (by omega) touch1.matched sp1 ?_ pos (by omega) high (by omega) (by rw [frames1]; exact dead) up1).mono
        fun u ⟨up', touch, spu, got⟩ => ⟨up', touch1.trans touch matched (by simp) (by simp +contextual), spu, fun z h => ?_⟩
      · rw [touch1.bytes y (by unfold Memory.InStack at *; omega) fun off mem => ?_]
        · exact above y iny ey
        · rw [List.mem_singleton] at mem
          subst mem
          have : lo ≤ off ∧ off + 8 ≤ hi := fit
          omega
      · rw [touch1.regs 5 (by decide)]
        · exact five
        · intro mem
          rw [List.mem_singleton] at mem
          subst mem
          exact fit.2 rfl rfl
      · rcases List.mem_cons.mp h with rfl | h
        · exact touch.content (hi := hi) fit (by omega) (by omega) apart.1 got1
        · exact got z h
    cases d with
    | reg r =>
      have q := fit.1
      refine (do_load q.2.2.2.2 up value).bind fun t ⟨up1, moved, regs⟩ => ?_
      refine go up1 ⟨moved.memory ▸ matched, fun y _ no => ?_, fun _ _ _ => by rw [moved.memory], moved.vec, moved.mask, moved.block⟩ (by rw [sp_same regs q.2.2.1]; exact spe) ?_
      · rw [regs, ite_eq_right]
        intro same
        exact no (by simp [same])
      · exact (regs r).trans (ite_eq_left rfl)
    | spill slot =>
      have fit' : lo ≤ slot ∧ slot + 8 ≤ hi := fit
      refine (do_load (d := gprScratchA) (by decide) up value).bind fun t ⟨up1, moved, regs⟩ => ?_
      refine (store_touches (m := m) (t := t) (sp := sp) (x := val (.spill slot, (k : Int))) up1 (moved.memory ▸ matched) (by rw [sp_same regs (by decide)]; exact spe) ((regs gprScratchA).trans (ite_eq_left rfl)) (by rw [moved.memory]; exact low)
        (by rw [moved.memory]; omega) (fun y l u => by rw [moved.memory]; exact dead y (by omega) (by omega)) rfl).bind fun u ⟨up2, touch, got, gpr⟩ => ?_
      refine go up2 ⟨touch.matched, fun y h0 no => (touch.regs y h0 no).trans ((regs y).trans (ite_eq_right (Ne.symm h0))), fun y iny out => ?_, touch.vec.trans moved.vec,
        touch.mask.trans moved.mask, touch.block.trans moved.block⟩ ?_ got
      · rw [touch.bytes y (by rw [moved.memory]; exact iny) out, moved.memory]
      · unfold Mach.sp
        rw [gpr]
        exact (congrArg UInt64.toNat (sp_same regs (by decide))).trans spe

theorem moves_nodup : ∀ (zs : List (Loc × UInt8)), (zs.map (·.1)).Pairwise LocApart →
    ((zs.filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none).map (·.1)).Nodup
  | [], _ => .nil
  | (d, r) :: zs, h => by
    rw [List.map_cons, List.pairwise_cons] at h
    rw [List.filterMap_cons]
    cases d with
    | spill off => exact moves_nodup zs h.2
    | reg d =>
      refine List.nodup_cons.mpr ⟨fun mem => ?_, moves_nodup zs h.2⟩
      obtain ⟨n, mem, eq⟩ := List.mem_map.mp mem
      obtain ⟨⟨d', r'⟩, there, eq'⟩ := List.mem_filterMap.mp mem
      dsimp only at eq'
      split at eq'
      · rename_i q
        cases eq'
        exact h.1 (.reg q) (List.mem_map.mpr ⟨_, there, rfl⟩) eq.symm
      · cases eq'

theorem params_run {m : Memory} {func : IrFunc} {fp : Bool} {lo hi e sp : Nat} (val : Nat → Word) {s : Mach} {rest : List Op} {full : Prop}
    (fits : ∀ q ∈ func.params.toList, Fits fp lo hi (locOf a q.1)) (apart : (func.params.toList.map fun q => locOf a q.1).Pairwise LocApart) (many : 6 < func.params.size → fp = true)
    (matched : Matches m s.memory) (spe : s.sp.toNat = sp) (five : fp = true → (s.reg 5).toNat = e - 8) (pos : 8 ≤ e) (low : s.memory.stackLow ≤ sp) (high : sp + hi ≤ e)
    (top : e ≤ s.memory.stackHigh) (dead : ∀ y, sp + lo ≤ y → y < sp + hi → ¬InFrames s.memory.frames y) (inRegs : ∀ i, i < func.params.size → i < 6 → s.reg (argReg i) = val i)
    (inStack : ∀ i, i < func.params.size → 6 ≤ i → e + 16 + 8 * (i - 6) ≤ s.memory.stackHigh ∧ Holds s.memory (e + 8 + 8 * (i - 6)) (val i))
    (up : Upcoming code l s (paramOps func a ++ rest)) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Touches m s t sp (func.params.toList.map fun q => locOf a q.1) ∧ t.sp.toNat = sp ∧
      ∀ i, ∀ h : i < func.params.size, Content t.reg t.memory sp (locOf a func.params[i].1) (val i) := by
  unfold paramOps paramPlaces at up
  dsimp only at up
  rw [List.append_assoc, List.append_assoc] at up
  generalize hz : (func.params.toList.map fun (v, _) => locOf a v).zip argumentRegisters = zs at up
  generalize ylist : ((func.params.toList.drop 6).zipIdx.map fun ((v, _), i) => (locOf a v, 16 + ((i * 8 : Nat) : Int))) = ys at up
  replace up : Upcoming code l s ((zs.filterMap fun (d, r) => match d with | .spill off => some (Op.store 4 off r) | .reg _ => none) ++
    (moveOps (zs.filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none) ++ ((ys.flatMap fun (d, off) => match d with
      | .reg r => [Op.load r 5 off]
      | .spill slot => [.load gprScratchA 5 off, .store 4 slot gprScratchA]) ++ rest))) := up
  replace ylist := ylist.symm
  have zfst : zs.map (·.1) = (func.params.toList.map fun q => locOf a q.1).take 6 := by
    rw [← hz, zip_fst]; rfl
  have zsub : (zs.map (·.1)).Sublist (func.params.toList.map fun q => locOf a q.1) := zfst ▸ List.take_sublist _ _
  have zfits (z : Loc × UInt8) (h : z ∈ zs) : Fits fp lo hi z.1 := by
    obtain ⟨q, mem, eq⟩ := List.mem_map.mp (zsub.subset (List.mem_map.mpr ⟨z, h, rfl⟩))
    exact eq ▸ fits q mem
  have znot0 (z : Loc × UInt8) (h : z ∈ zs) : z.2 ≠ 0 := by
    have : z.2 ∈ argumentRegisters := (List.of_mem_zip (hz ▸ h)).2
    intro e0
    rw [e0] at this
    exact absurd this (by decide)
  refine (saved_params s.reg zs (fun z h => ⟨zfits z h, znot0 z h⟩) (apart.sublist zsub) (fun _ _ => rfl) matched spe low (by omega) dead up).bind
    fun t ⟨up1, ⟨xs, touch1, sub1⟩, gpr1, got1⟩ => ?_
  obtain ⟨low1, high1, _frames1⟩ := same_stack matched touch1.matched
  have regs1 (y : UInt8) : t.reg y = s.reg y := by unfold Mach.reg; rw [gpr1]
  have pick (n : UInt8 × UInt8) : n ∈ (zs.filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none) ↔ (Loc.reg n.1, n.2) ∈ zs := by
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨d, r⟩, mem, eq⟩
      dsimp only at eq
      split at eq
      · cases eq; exact mem
      · cases eq
    · exact fun h => ⟨_, h, rfl⟩
  have nodup := moves_nodup zs (apart.sublist zsub)
  refine (parallel_moves nodup (fun n h => ?_) up1).bind fun u ⟨up2, moved2, got2, other2⟩ => ?_
  · have q : Quiet4 n.1 := (zfits _ ((pick n).mp h)).1
    exact ⟨q.2.2.2.2, q.1⟩
  have sp2 : u.sp = s.sp := by
    refine (other2 4 (by decide) fun n h eq => ?_).trans (regs1 4)
    exact ((zfits _ ((pick n).mp h)).1 : Quiet4 n.1).2.2.1 eq
  have _locs := func.params.toList.map fun q => locOf a q.1
  have touch2 : Touches m s u sp (zs.map (·.1)) := by
    refine ⟨moved2.memory ▸ touch1.matched, fun y h0 no => ?_, fun y iny out => ?_, moved2.vec.trans touch1.vec, moved2.mask.trans touch1.mask, moved2.block.trans touch1.block⟩
    · exact (other2 y h0 fun n h eq => no (List.mem_map.mpr ⟨_, (pick n).mp h, by rw [eq]⟩)).trans (regs1 y)
    · rw [moved2.memory]
      exact touch1.bytes y iny fun off mem => out off (sub1 _ mem).1
  have got (z : Loc × UInt8) (h : z ∈ zs) : Content u.reg u.memory sp z.1 (s.reg z.2) := by
    obtain ⟨d, r⟩ := z
    cases d with
    | reg d => exact (got2 (d, r) ((pick (d, r)).mpr h)).trans (regs1 r)
    | spill off =>
      show Holds u.memory _ _
      rw [moved2.memory]
      exact got1 _ h off rfl
  have entry (i : Nat) (h : i < func.params.size) (six : i < 6) : (locOf a func.params[i].1, argReg i) ∈ zs := by
    rw [← hz, List.mem_iff_getElem]
    refine ⟨i, by rw [List.length_zip, List.length_map]; exact Nat.lt_min.mpr ⟨by simpa using h, six⟩, ?_⟩
    rw [List.getElem_zip]
    exact Prod.ext (by simp) (argument_get i six)
  have _inside := matched.right.high
  obtain ⟨low2, high2, frames2⟩ := same_stack matched touch2.matched

  have yfst : ys.map (·.1) = (func.params.toList.map fun q => locOf a q.1).drop 6 := by
    rw [ylist, List.map_map, ← List.map_drop]
    conv => rhs; rw [← List.zipIdx_map_fst 0 (func.params.toList.drop 6), List.map_map]
    rfl
  by_cases big : 6 < func.params.size
  · have fpt := many big
    subst fpt
    have each (z : Loc × Int) (h : z ∈ ys) : ∃ i, ∃ h : 6 + i < func.params.size, z = (locOf a func.params[6 + i].1, 16 + ((i * 8 : Nat) : Int)) := by
      rw [ylist, List.mem_iff_getElem] at h
      obtain ⟨i, hi, eq⟩ := h
      simp only [List.length_map, List.length_zipIdx, List.length_drop, Array.length_toList] at hi
      refine ⟨i, by omega, ?_⟩
      rw [← eq]
      simp
    let v (z : Loc × Int) : Word := val (6 + (z.2.toNat - 16) / 8)
    have pair : (func.params.toList.map fun q => locOf a q.1) = zs.map (·.1) ++ ys.map (·.1) := by rw [zfst, yfst, List.take_append_drop]
    have pairs := apart
    rw [pair, List.pairwise_append] at pairs
    refine (stacked_params (w := s.memory) (e := e) (lo := lo) (hi := hi) (m := m) ys v (fun z h => ?_) pairs.2.1 (fun y iny ey => ?_) low2.symm high2.symm touch2.matched (by rw [sp2]; exact spe) ?_ pos (by omega) high (by omega)
      (by rw [frames2]; exact dead) up2).mono fun x ⟨up3, touch3, sp3, got3⟩ => ⟨up3, touch2.trans touch3 matched (fun x h => pair ▸ List.mem_append_left _ h) (fun x h => pair ▸ List.mem_append_right _ h), sp3, fun i h => ?_⟩
    · obtain ⟨i, hi', rfl⟩ := each z h
      have := inStack (6 + i) hi' (by omega)
      rw [Nat.add_sub_cancel_left] at this
      refine ⟨fits _ (by simp), 16 + 8 * i, by dsimp only; omega, by omega, by omega, ?_⟩
      have ev : v (locOf a func.params[6 + i].1, 16 + ((i * 8 : Nat) : Int)) = val (6 + i) := by
        show val _ = val _
        congr 1
        dsimp only
        omega
      rw [ev, show e - 8 + (16 + 8 * i) = e + 8 + 8 * i by omega]
      exact this.2
    · refine touch2.bytes y iny fun off mem => ?_
      obtain ⟨z, mem, eq⟩ := List.mem_map.mp mem
      have := zfits z mem
      rw [eq] at this
      have : lo ≤ off ∧ off + 8 ≤ hi := this
      omega
    · rw [touch2.regs 5 (by decide)]
      · exact five rfl
      · intro mem
        obtain ⟨z, mem, eq⟩ := List.mem_map.mp mem
        have := zfits z mem
        rw [eq] at this
        exact this.2 rfl rfl
    · by_cases six : i < 6
      · have c := got _ (entry i h six)
        rw [inRegs i h six] at c
        exact touch3.content (hi := hi) (zfits _ (entry i h six)) (by omega) (by omega) (fun y mem => pairs.2.2 _ (List.mem_map.mpr ⟨_, entry i h six, rfl⟩) y mem) c
      · obtain ⟨j, rfl⟩ : ∃ j, i = 6 + j := ⟨i - 6, by omega⟩
        have mem : (locOf a func.params[6 + j].1, 16 + ((j * 8 : Nat) : Int)) ∈ ys := by
          rw [ylist, List.mem_iff_getElem]
          refine ⟨j, by simp; omega, by simp⟩
        have := got3 _ mem
        have ev : v (locOf a func.params[6 + j].1, 16 + ((j * 8 : Nat) : Int)) = val (6 + j) := by
          show val _ = val _
          congr 1
          dsimp only
          omega
        rwa [ev] at this
  · have none' : ys = [] := by
      rw [ylist, List.drop_eq_nil_of_le (by simp; omega)]
      rfl
    subst none'
    refine .pure ⟨up2, touch2.wider fun x h => zsub.subset h, by rw [sp2]; exact spe, fun i h => ?_⟩
    have c := got _ (entry i h (by omega))
    rwa [inRegs i h (by omega)] at c

end Martel.Semantics
