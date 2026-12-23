import Martel.Semantics.Calls.Opening

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch} {a : Allocation}

theorem toU64_nat (n : Nat) : X86.toU64 (n : Int) = n.toUInt64 := rfl

theorem offset_nat {b : Word} {n : Nat} (h : b.toNat + n < 2 ^ 64) : (b + X86.toU64 (n : Int)).toNat = b.toNat + n := by
  rw [toU64_nat]; exact add_nat h

def Quiet4 (r : UInt8) : Prop := r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 4 ∧ r ≠ 11 ∧ r.toNat < 16

def At (reg : UInt8 → Word) (w : Memory) (sp : Nat) (loc : Loc) (x : Word) : Prop :=
  match loc with
  | .reg r => reg r = x ∧ Quiet4 r
  | .spill off => Holds w (sp + off) x ∧ sp + off + 8 ≤ w.stackHigh

structure Ran (m : Memory) (s t : Mach) (lo hi : Nat) : Prop where
  matched : Matches m t.memory
  same : Same s.memory t.memory lo hi
  sp : t.sp = s.sp
  vec : t.vec = s.vec
  mask : t.mask = s.mask
  block : t.place.block = s.place.block

theorem Ran.trans {m : Memory} {s t u : Mach} {lo hi : Nat} (h : Ran m s t lo hi) (k : Ran m t u lo hi) (e : Matches m s.memory) : Ran m s u lo hi := by
  obtain ⟨low, high, _⟩ := same_stack e h.matched
  exact ⟨k.matched, h.same.trans k.same low high, k.sp.trans h.sp, k.vec.trans h.vec, k.mask.trans h.mask, k.block.trans h.block⟩

theorem Moved.ran {m : Memory} {s t : Mach} (h : Moved s t) (sp : t.sp = s.sp) (e : Matches m s.memory) (lo hi : Nat) : Ran m s t lo hi :=
  ⟨h.memory ▸ e, h.memory ▸ .refl _ _ _, sp, h.vec, h.mask, h.block⟩

theorem sp_same {s t : Mach} {d : UInt8} {x : Word} (regs : ∀ y, t.reg y = if d = y then x else s.reg y) (h : d ≠ 4) : t.sp = s.sp := by
  rw [sp_reg, sp_reg, regs, ite_eq_right h]

theorem stack_run {m : Memory} {reg : UInt8 → Word} {w : Memory} {sp pushed : Nat} (val : Nat → Word) : ∀ (vs : List VReg) (k : Nat) {s : Mach} {rest : List Op} {full : Prop},
    (∀ i, ∀ h : i < vs.length, At reg w sp (locOf a vs[i]) (val (k + i))) →
    Upcoming code l s (stackArguments a vs pushed k ++ rest) → Matches m s.memory → s.sp.toNat + pushed = sp → s.memory.stackLow ≤ s.sp.toNat →
    8 * (k + vs.length) ≤ pushed → sp ≤ s.memory.stackHigh → (∀ y, y < sp → ¬InFrames s.memory.frames y) → (∀ y, y ≠ 0 → y ≠ 4 → s.reg y = reg y) →
    Same w s.memory s.sp.toNat sp → w.stackHigh = s.memory.stackHigh → w.stackLow = s.memory.stackLow →
    Does p code words l s full fun t => Upcoming code l t rest ∧ Ran m s t (s.sp.toNat + 8 * k) (s.sp.toNat + 8 * (k + vs.length)) ∧
      (∀ y, y ≠ 0 → y ≠ 4 → t.reg y = s.reg y) ∧ ∀ i, i < vs.length → Holds t.memory (s.sp.toNat + 8 * (k + i)) (val (k + i))
  | [], k, s, rest, full, _, up, e, _, _, _, _, _, _, _, _, _ => .pure ⟨up, ⟨e, .refl _ _ _, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | v :: vs, k, s, rest, full, at_, up, e, spe, lo, fits, hi, dead, regs, same, highw, loww => by
    have top := e.right.high
    simp only [List.length_cons] at fits ⊢
    have first := at_ 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at first
    have storeAt : (s.reg 4 + X86.toU64 (((k * 8 : Nat) : Int))).toNat = s.sp.toNat + 8 * k := by
      rw [offset_nat (by rw [← sp_reg]; omega), ← sp_reg]; omega
    have step (r : UInt8) {t : Mach} (up : Upcoming code l t (.store 4 ((k * 8 : Nat) : Int) r :: (stackArguments a vs pushed (k + 1) ++ rest)))
        (moved : Moved s t) (sp' : t.sp = s.sp) (regs' : ∀ y, y ≠ 0 → y ≠ 4 → t.reg y = s.reg y) (value : t.reg r = val k) :
        Does p code words l t full fun t => Upcoming code l t rest ∧ Ran m s t (s.sp.toNat + 8 * k) (s.sp.toNat + 8 * (k + (vs.length + 1))) ∧
          (∀ y, y ≠ 0 → y ≠ 4 → t.reg y = s.reg y) ∧ ∀ i, i < vs.length + 1 → Holds t.memory (s.sp.toNat + 8 * (k + i)) (val (k + i)) := by
      refine (do_store (m := m) (a := s.sp.toNat + 8 * k) up (moved.memory ▸ e) (by rw [← sp_reg, sp', sp_reg]; exact storeAt) (by rw [moved.memory]; omega) (by rw [moved.memory]; omega)
        (by rw [moved.memory]; exact fun y _ h => dead y (by omega))).bind fun u ⟨up2, gpr2, vec2, mask2, block2, st⟩ => ?_
      have regs2 (y : UInt8) : u.reg y = t.reg y := by unfold Mach.reg; rw [gpr2]
      have sp2 : u.sp = s.sp := by rw [sp_reg, regs2, ← sp_reg, sp']
      have keep : Same s.memory u.memory (s.sp.toNat + 8 * k) (s.sp.toNat + 8 * k + 8) := ⟨fun y iny out => moved.memory ▸ st.beyond y (moved.memory ▸ iny) out⟩
      obtain ⟨low, high, frames⟩ := same_stack e st.matched
      have ran : Ran m s u (s.sp.toNat + 8 * k) (s.sp.toNat + 8 * (k + (vs.length + 1))) :=
        ⟨st.matched, keep.wider (Nat.le_refl _) (by omega), sp2, vec2.trans moved.vec, mask2.trans moved.mask, block2.trans moved.block⟩
      refine (stack_run (reg := reg) (w := w) (sp := sp) val vs (k + 1) (fun i h => ?_) up2 st.matched (by rw [sp2]; exact spe) (by rw [sp2, low]; exact lo) (by omega) (by omega)
        (by rw [frames]; exact dead) (fun y h0 h4 => by rw [regs2, regs' y h0 h4]; exact regs y h0 h4) ?_ (by omega) (by omega)).mono
        fun x ⟨up3, ran3, regs3, holds3⟩ => ?_
      · have := at_ (i + 1) (by simpa using h)
        rwa [List.getElem_cons_succ, show k + (i + 1) = k + 1 + i by omega] at this
      · rw [sp2]
        exact same.trans (keep.wider (by omega) (by omega)) loww.symm highw.symm
      · rw [sp2] at ran3 holds3
        refine ⟨up3, ran.trans ⟨ran3.matched, ran3.same.wider (by omega) (by omega), ran3.sp, ran3.vec, ran3.mask, ran3.block⟩ e,
          fun y h0 h4 => by rw [regs3 y h0 h4, regs2, regs' y h0 h4], fun i h => ?_⟩
        cases i with
        | zero =>
          have := st.holds
          rw [value] at this
          exact this.same ran3.same (by omega) (by omega) (.inl (by omega))
        | succ i =>
          have := holds3 i (by omega)
          rwa [show k + 1 + i = k + (i + 1) by omega] at this
    unfold stackArguments at up
    dsimp only at up
    generalize hl : locOf a v = loc at up first
    cases loc with
    | reg r =>
      obtain ⟨value, h0, _, h4, _⟩ := first
      exact step r up (.refl s) rfl (fun _ _ _ => rfl) ((regs r h0 h4).trans value)
    | spill off =>
      obtain ⟨holds, room⟩ := first
      have holds : Holds s.memory (sp + off) (val k) := holds.same same (by omega) (by omega) (.inr (by omega))
      have place : (s.reg 4 + X86.toU64 ((off : Int) + pushed)).toNat = sp + off := by
        rw [show ((off : Int) + (pushed : Nat)) = ((off + pushed : Nat) : Int) by omega, offset_nat (by rw [← sp_reg]; omega), ← sp_reg]; omega
      refine (do_load (d := gprScratchA) (by decide) up (x := val k) (Holds.load e.right (by rw [place]; exact holds) (by rw [place]; omega) (by rw [place]; omega))).bind
        fun t ⟨up1, moved, regs1⟩ => ?_
      exact step gprScratchA up1 moved (sp_same regs1 (by decide)) (fun y h0 _ => (regs1 y).trans (ite_eq_right (Ne.symm h0))) (by rw [regs1, ite_eq_left rfl])

theorem loads_run {w : Memory} {sp pushed : Nat} (sound : Sound w) (val : UInt8 → Word) : ∀ (args : List (UInt8 × VReg)) {s : Mach} {rest : List Op} {full : Prop},
    (args.map (·.1)).Nodup → (∀ dv ∈ args, dv.1 ≠ 4 ∧ dv.1.toNat < 16 ∧ ∀ off, locOf a dv.2 = .spill off → Holds w (sp + off) (val dv.1) ∧ sp + off + 8 ≤ w.stackHigh) →
    s.memory = w → s.sp.toNat + pushed = sp → w.stackLow ≤ s.sp.toNat →
    Upcoming code l s ((args.filterMap fun (d, v) => match locOf a v with | .reg _ => none | .spill off => some (Op.load d 4 ((off : Int) + pushed))) ++ rest) →
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp = s.sp ∧
      (∀ dv ∈ args, ∀ off, locOf a dv.2 = .spill off → t.reg dv.1 = val dv.1) ∧
      ∀ y, (∀ dv ∈ args, dv.1 = y → ∃ r, locOf a dv.2 = .reg r) → t.reg y = s.reg y
  | [], s, rest, full, _, _, _, _, _, up => .pure ⟨up, .refl s, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | (d, v) :: args, s, rest, full, nodup, at_, mem, spe, lo, up => by
    rw [List.map_cons, List.nodup_cons] at nodup
    have top := sound.high
    rw [List.filterMap_cons] at up
    obtain ⟨d4, d16, value⟩ := at_ (d, v) (List.mem_cons_self ..)
    dsimp only at up d4 d16 value
    generalize hl : locOf a v = loc at up value
    cases loc with
    | reg r =>
      refine (loads_run sound val args nodup.2 (fun dv h => at_ dv (List.mem_cons_of_mem _ h)) mem spe lo up).mono fun t ⟨up', moved, sp', got, other⟩ =>
        ⟨up', moved, sp', fun dv h off e => ?_, fun y no => other y fun dv h => no dv (List.mem_cons_of_mem _ h)⟩
      rcases List.mem_cons.mp h with rfl | h
      · rw [hl] at e; cases e
      · exact got dv h off e
    | spill off =>
      obtain ⟨holds, room⟩ := value off rfl
      have place : (s.reg 4 + X86.toU64 ((off : Int) + pushed)).toNat = sp + off := by
        rw [show ((off : Int) + (pushed : Nat)) = ((off + pushed : Nat) : Int) by omega, offset_nat (by rw [← sp_reg]; omega), ← sp_reg]; omega
      refine (do_load d16 up (x := val d) (by rw [mem]; exact Holds.load sound (by rw [place]; exact holds) (by rw [place]; omega) (by rw [place]; omega))).bind
        fun t ⟨up1, moved1, regs1⟩ => ?_
      have sp1 := sp_same regs1 d4
      refine (loads_run sound val args nodup.2 (fun dv h => at_ dv (List.mem_cons_of_mem _ h)) (moved1.memory.trans mem) (by rw [sp1]; exact spe) (by rw [sp1]; exact lo) up1).mono
        fun u ⟨up', moved, sp', got, other⟩ => ⟨up', moved1.trans moved, sp'.trans sp1, fun dv h off e => ?_, fun y no => ?_⟩
      · rcases List.mem_cons.mp h with rfl | h
        · rw [other d fun dv h e => absurd (List.mem_map.mpr ⟨dv, h, e⟩) nodup.1, regs1, ite_eq_left rfl]
        · exact got dv h off e
      · rw [other y fun dv h => no dv (List.mem_cons_of_mem _ h), regs1, ite_eq_right]
        intro e
        obtain ⟨r, e'⟩ := no (d, v) (List.mem_cons_self ..) e
        rw [hl] at e'
        cases e'

theorem argumentLoads_run {w : Memory} {sp pushed : Nat} (sound : Sound w) (val : UInt8 → Word) (args : List (UInt8 × VReg)) {s : Mach} {rest : List Op} {full : Prop}
    (nodup : (args.map (·.1)).Nodup) (dests : ∀ dv ∈ args, dv.1 ≠ 4 ∧ dv.1 ≠ 0 ∧ dv.1.toNat < 16) (at_ : ∀ dv ∈ args, At s.reg w sp (locOf a dv.2) (val dv.1))
    (mem : s.memory = w) (spe : s.sp.toNat + pushed = sp) (lo : w.stackLow ≤ s.sp.toNat) (up : Upcoming code l s (argumentLoads a args pushed ++ rest)) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp = s.sp ∧ (∀ dv ∈ args, t.reg dv.1 = val dv.1) ∧
      ∀ y, y ≠ 0 → (∀ dv ∈ args, dv.1 ≠ y) → t.reg y = s.reg y := by
  unfold argumentLoads at up
  rw [List.append_assoc] at up
  have pick (m : UInt8 × UInt8) (h : m ∈ args.filterMap fun (d, v) => match locOf a v with | .reg r => some (d, r) | .spill _ => none) :
      ∃ v, (m.1, v) ∈ args ∧ locOf a v = .reg m.2 := by
    obtain ⟨⟨d, v⟩, mem, e⟩ := List.mem_filterMap.mp h
    dsimp only at e
    split at e
    · rename_i hl
      cases e
      exact ⟨v, mem, hl⟩
    · cases e
  have sub : ((args.filterMap fun (d, v) => match locOf a v with | .reg r => some (d, r) | .spill _ => none).map (·.1)).Sublist (args.map (·.1)) := by
    clear up pick at_ dests nodup
    induction args with
    | nil => exact .slnil
    | cons dv args ih =>
      rw [List.filterMap_cons, List.map_cons]
      dsimp only
      split
      · exact ih.cons _
      · rename_i e
        split at e
        · cases e; exact ih.cons_cons _
        · cases e
  refine (parallel_moves (sub.nodup nodup) (fun m h => ?_) up).bind fun t ⟨up1, moved1, got1, other1⟩ => ?_
  · obtain ⟨v, mem, _⟩ := pick m h
    exact ⟨(dests _ mem).2.2, (dests _ mem).2.1⟩
  have sp1 : t.sp = s.sp := other1 4 (by decide) fun m h e => by
    obtain ⟨v, mem, _⟩ := pick m h
    exact (dests _ mem).1 e
  refine (loads_run (sp := sp) sound val args nodup (fun dv h => ⟨(dests dv h).1, (dests dv h).2.2, fun off e => ?_⟩) (moved1.memory.trans mem) (by rw [sp1]; exact spe)
    (by rw [sp1]; exact lo) up1).mono fun u ⟨up2, moved2, sp2, got2, other2⟩ => ⟨up2, moved1.trans moved2, sp2.trans sp1, fun dv h => ?_, fun y h0 no => ?_⟩
  · have := at_ dv h
    rwa [e] at this
  · cases hl : locOf a dv.2 with
    | spill off => exact got2 dv h off hl
    | reg r =>
      rw [other2 dv.1 fun dv' h' e => ?_, got1 (dv.1, r) (List.mem_filterMap.mpr ⟨dv, h, by dsimp only; rw [hl]⟩)]
      · have := at_ dv h
        rw [hl] at this
        exact this.1
      · obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp h
        obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp h'
        have : i = j := (nodup.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simp [ei, ej, e])
        subst this
        rw [← ej, ei]
        exact ⟨r, hl⟩
  · rw [other2 y fun dv h e => absurd e (no dv h)]
    refine other1 y h0 fun m h => ?_
    obtain ⟨v, mem, _⟩ := pick m h
    exact no _ mem

def argReg (i : Nat) : UInt8 := argumentRegisters.getD i 0

theorem argument_get : ∀ i, ∀ h : i < 6, argumentRegisters[i]'h = argReg i := by decide

theorem zip_fst {α β : Type} : ∀ (xs : List α) (ys : List β), (xs.zip ys).map (·.1) = xs.take ys.length
  | [], _ => by simp
  | _ :: _, [] => rfl
  | x :: xs, _y :: ys => congrArg (x :: ·) (zip_fst xs ys)

structure Passed (s : Mach) (e n : Nat) (val : Nat → Word) : Prop where
  regs : ∀ i, i < n → i < 6 → s.reg (argReg i) = val i
  stack : ∀ i, i < n → 6 ≤ i → Holds s.memory (e + 8 * (i - 6)) (val i)

theorem At.moved {reg reg' : UInt8 → Word} {w w' : Memory} {sp lo hi : Nat} {loc : Loc} {x : Word} (h : At reg w sp loc x) (same : Same w w' lo hi) (below : hi ≤ sp)
    (inside : w.stackLow ≤ sp) (high : w'.stackHigh = w.stackHigh) (regs : ∀ y, Quiet4 y → reg' y = reg y) : At reg' w' sp loc x := by
  cases loc with
  | reg r => exact ⟨(regs r h.2).trans h.1, h.2⟩
  | spill off => exact ⟨h.1.same same (by omega) (by have := h.2; omega) (.inr (by omega)), by rw [high]; exact h.2⟩

theorem argumentOps_run {m : Memory} (args : List VReg) (val : Nat → Word) {s : Mach} {rest : List Op} {full : Prop}
    (at_ : ∀ i, ∀ h : i < args.length, At s.reg s.memory s.sp.toNat (locOf a args[i]) (val i)) (up : Upcoming code l s (argumentOps a args ++ rest))
    (e : Matches m s.memory) (lo : s.memory.stackLow ≤ s.sp.toNat) (hi : s.sp.toNat ≤ s.memory.stackHigh) (dead : ∀ y, y < s.sp.toNat → ¬InFrames s.memory.frames y)
    (short : s.sp.toNat < s.memory.stackLow + outgoingBytes args.length → full) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Matches m t.memory ∧ Same s.memory t.memory t.sp.toNat s.sp.toNat ∧
      t.sp.toNat = s.sp.toNat - outgoingBytes args.length ∧ s.memory.stackLow + outgoingBytes args.length ≤ s.sp.toNat ∧ t.vec = s.vec ∧ t.mask = s.mask ∧
      t.place.block = s.place.block ∧ Passed t t.sp.toNat args.length val ∧ ∀ y, y ≠ 0 → y ≠ 4 → y ∉ argumentRegisters → t.reg y = s.reg y := by
  unfold argumentOps at up
  dsimp only at up
  rw [List.append_assoc] at up
  have loads {t : Mach} (up : Upcoming code l t (argumentLoads a (argumentRegisters.zip args) (outgoingBytes args.length) ++ rest)) (e' : Matches m t.memory)
      (same : Same s.memory t.memory t.sp.toNat s.sp.toNat) (spt : t.sp.toNat = s.sp.toNat - outgoingBytes args.length)
      (room : s.memory.stackLow + outgoingBytes args.length ≤ s.sp.toNat) (vec : t.vec = s.vec) (mask : t.mask = s.mask) (block : t.place.block = s.place.block)
      (regs : ∀ y, y ≠ 0 → y ≠ 4 → t.reg y = s.reg y) (holds : ∀ i, i < args.length → 6 ≤ i → Holds t.memory (t.sp.toNat + 8 * (i - 6)) (val i)) :
      Does p code words l t full fun t => Upcoming code l t rest ∧ Matches m t.memory ∧ Same s.memory t.memory t.sp.toNat s.sp.toNat ∧
        t.sp.toNat = s.sp.toNat - outgoingBytes args.length ∧ s.memory.stackLow + outgoingBytes args.length ≤ s.sp.toNat ∧ t.vec = s.vec ∧ t.mask = s.mask ∧
        t.place.block = s.place.block ∧ Passed t t.sp.toNat args.length val ∧ ∀ y, y ≠ 0 → y ≠ 4 → y ∉ argumentRegisters → t.reg y = s.reg y := by
    obtain ⟨low, high, _⟩ := same_stack e e'
    have dests (dv : UInt8 × VReg) (h : dv ∈ argumentRegisters.zip args) : dv.1 ∈ argumentRegisters := (List.of_mem_zip h).1
    have small : ∀ d ∈ argumentRegisters, d ≠ 4 ∧ d ≠ 0 ∧ d.toNat < 16 := by decide
    have nodup : ((argumentRegisters.zip args).map (·.1)).Nodup := by
      have : ((argumentRegisters.zip args).map (·.1)).Sublist argumentRegisters := by
        rw [zip_fst]
        exact List.take_sublist _ _
      exact this.nodup (by decide)
    have index : ∀ i, i < 6 → argumentRegisters.idxOf (argReg i) = i := by decide
    refine (argumentLoads_run (sp := s.sp.toNat) e'.right (fun d => val (argumentRegisters.idxOf d)) _ nodup (fun dv h => small _ (dests dv h)) (fun dv h => ?_) rfl (by omega) (by omega) up).mono
      fun u ⟨up2, moved2, sp2, got, other⟩ => ⟨up2, moved2.memory ▸ e', by rw [moved2.memory, sp2]; exact same, by rw [sp2]; exact spt, room, moved2.vec.trans vec, moved2.mask.trans mask,
        moved2.block.trans block, ⟨fun i lt six => ?_, fun i lt six => by rw [moved2.memory, sp2]; exact holds i lt six⟩,
        fun y h0 h4 no => (other y h0 fun dv h e => no (e ▸ dests dv h)).trans (regs y h0 h4)⟩
    · obtain ⟨i, hi', ei⟩ := List.mem_iff_getElem.mp h
      have hi' : i < 6 ∧ i < args.length := Nat.lt_min.mp (by rw [List.length_zip] at hi'; exact hi')
      have ei : dv = (argReg i, args[i]) := by
        rw [← ei, List.getElem_zip]
        exact Prod.ext (argument_get i hi'.1) rfl
      subst ei
      dsimp only
      rw [index i hi'.1]
      exact (at_ i hi'.2).moved same (Nat.le_refl _) lo high fun y q => regs y q.1 q.2.2.1
    · have := got (argReg i, args[i]) (List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨six, lt⟩, by
        rw [List.getElem_zip]; exact Prod.ext (argument_get i six) rfl⟩)
      dsimp only at this
      rwa [index i six] at this
  by_cases z : outgoingBytes args.length = 0
  · rw [ite_eq_left (by simpa using z)] at up
    refine loads up e (.refl _ _ _) (by omega) (by omega) rfl rfl rfl (fun _ _ _ => rfl) fun i lt six => ?_
    unfold outgoingBytes at z
    omega
  · rw [ite_eq_right (by simpa using z)] at up
    refine (do_lower up rfl short).bind fun t ⟨up1, moved1, sp1, room, regs1⟩ => ?_
    refine (stack_run (reg := s.reg) (w := s.memory) (sp := s.sp.toNat) (m := m) (fun i => val (6 + i)) (args.drop 6) 0 (fun i h => ?_) up1 (moved1.memory ▸ e) (by omega) (by rw [moved1.memory]; omega)
      (by rw [List.length_drop]; unfold outgoingBytes; omega) (by rw [moved1.memory]; exact hi) (by rw [moved1.memory]; exact dead) (fun y _ h => regs1 y h)
      (by rw [moved1.memory]; exact .refl _ _ _) (by rw [moved1.memory]) (by rw [moved1.memory])).bind fun u ⟨up2, ran, regs2, holds⟩ => ?_
    · rw [List.length_drop] at h
      rw [List.getElem_drop, Nat.zero_add]
      exact at_ (6 + i) (by omega)
    · rw [List.length_drop] at ran holds
      have cap : 8 * (args.length - 6) ≤ outgoingBytes args.length := by unfold outgoingBytes; omega
      have same := ran.same
      rw [moved1.memory] at same
      refine loads up2 ran.matched (by rw [ran.sp]; exact same.wider (by omega) (by omega)) (by rw [ran.sp]; exact sp1) room (ran.vec.trans moved1.vec) (ran.mask.trans moved1.mask)
        (ran.block.trans moved1.block) (fun y h0 h4 => (regs2 y h0 h4).trans (regs1 y h4)) fun i lt six => ?_
      have := holds (i - 6) (by omega)
      rwa [Nat.zero_add, show 6 + (i - 6) = i by omega, ← ran.sp] at this

end Martel.Semantics
