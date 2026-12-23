import Martel.Semantics.Calls.Chain

namespace Martel.Semantics

open Martel.Ir Martel.Emit

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem write_word {func : IrFunc} {vr vr' : Virtual} {v : VReg} {x : Word} (h : Virtual.write func vr v (some (.word x)) = .ok vr') :
    v.idx < vr.size ∧ vregClass func v = .gpr ∧ vr' = aset vr v.idx (some (.word x)) := by
  unfold Virtual.write at h
  split at h
  · rename_i lt
    dsimp only at h
    split at h
    · rename_i cls
      cases h
      exact ⟨lt, (class_eq cls).symm, rfl⟩
    · cases h
  · cases h

theorem bind_facts {func : IrFunc} {args : Array Word} : ∀ (ps : List (VReg × Ty)) (i : Nat) {vr vr' : Virtual}, i + ps.length ≤ args.size →
    (ps.map (·.1.id)).Nodup → bindParams (Virtual.write func) args ps i vr = .ok vr' →
    (∀ q ∈ ps, vregClass func q.1 = .gpr) ∧ ∀ v x, arrGetD vr' v none = some x →
      arrGetD vr v none = some x ∨ ∃ k, ∃ h : k < ps.length, v = ps[k].1.idx ∧ x = .word (arrGetD args (i + k) 0)
  | [], _, _, _, _, _, h => by cases h; exact ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ h => .inl h⟩
  | (v, ty) :: ps, i, vr, vr', enough, nodup, h => by
    rw [List.length_cons] at enough
    rw [List.map_cons, List.nodup_cons] at nodup
    rw [bindParams] at h
    have arg : args[i]? = some (arrGetD args i 0) := by
      simp [arrGetD, show i < args.size by omega]
    rw [arg] at h
    cases hw : Virtual.write func vr v (some (.word (arrGetD args i 0))) with
    | error e => rw [Option.map_some, hw] at h; cases h
    | ok vr1 =>
      rw [Option.map_some, hw] at h
      obtain ⟨_lt, cls, e⟩ := write_word hw
      obtain ⟨more, vals⟩ := bind_facts ps (i + 1) (by omega) nodup.2 h
      refine ⟨fun q mem => ?_, fun w x hx => ?_⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact cls
        · exact more q mem
      · rcases vals w x hx with old | ⟨k, hk, ew, ex⟩
        · rw [e, arrGetD_aset_of] at old
          split at old
          · rename_i same
            cases old
            exact .inr ⟨0, by simp, same.1.symm, rfl⟩
          · exact .inl old
        · exact .inr ⟨k + 1, by simpa using hk, by simpa using ew, by rw [ex, show i + 1 + k = i + (k + 1) by omega]⟩

theorem home_quiet {r : UInt8} (h : (pl.alloc f).gprHome (pl.program.func f) r = true) : Quiet4 r ∧ (pl.fp f = true → r ≠ 5) := by
  obtain ⟨safe, five⟩ := home_safe h
  have lt := home_lt h
  have four : r ≠ 4 := by
    rintro rfl
    simp [Allocation.gprHome, gprCallerHomes, gprCallee6] at h
  refine ⟨⟨?_, ?_, four, ?_, lt⟩, fun fp e => five fp (by rw [e]; rfl)⟩ <;>
    · rintro rfl
      exact safe (by decide)

theorem place_fits {v : VReg} {cs : List Nat} (h : Place pl f v cs) (cls : vregClass (pl.program.func f) v = .gpr) :
    Fits (pl.fp f) (pl.base f) (pl.bytes f) (pl.loc f v) := by
  cases h with
  | gpr r _ hl home => rw [hl]; exact home_quiet home
  | vec _ hc | mask _ hc | wide _ hc => rw [cls] at hc; cases hc
  | word off _ hl fits _ =>
    rw [hl]
    simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq] at fits
    exact ⟨fits.1.2, fits.2⟩

theorem places_apart {v w : VReg} {cs ds : List Nat} (h : Place pl f v cs) (k : Place pl f w ds) (cv : vregClass (pl.program.func f) v = .gpr)
    (cw : vregClass (pl.program.func f) w = .gpr) (none' : ∀ c ∈ cs, c ∉ ds) : LocApart (pl.loc f v) (pl.loc f w) := by
  have whole {off : Nat} (fits : slotFits (pl.program.func f) (pl.alloc f) off 8 = true) : (pl.program.func f).slotBase + 8 * pl.slotIndex f off = off := by
    simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fits
    have : (pl.program.func f).slotBase % 8 = 0 := by simp [IrFunc.slotBase, alignUp]
    unfold Placement.slotIndex
    omega
  cases h with
  | vec _ hc | mask _ hc | wide _ hc => rw [cv] at hc; cases hc
  | gpr r _ hl home =>
    cases k with
    | vec _ hc | mask _ hc | wide _ hc => rw [cw] at hc; cases hc
    | gpr q _ hl' _ =>
      rw [hl, hl']
      rintro rfl
      exact none' _ (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl)
    | word off _ hl' _ _ => rw [hl, hl']; trivial
  | word off _ hl fits _ =>
    cases k with
    | vec _ hc | mask _ hc | wide _ hc => rw [cw] at hc; cases hc
    | gpr q _ hl' _ => rw [hl, hl']; trivial
    | word off' _ hl' fits' _ =>
      rw [hl, hl']
      have := whole fits
      have := whole fits'
      have ne : pl.slotIndex f off ≠ pl.slotIndex f off' := fun e => none' _ (List.mem_singleton.mpr rfl) (by rw [e]; exact List.mem_singleton.mpr rfl)
      show _ ∨ _
      omega

theorem Holds.unique {w : Memory} (s : Sound w) {a : Nat} {x y : Word} (h : Holds w a x) (k : Holds w a y) (lo : w.stackLow ≤ a) (hi : a + 8 ≤ w.stackHigh) : x = y := by
  have := s.high
  have e : a.toUInt64.toNat = a := by simp; omega
  have := (Holds.load (a := a.toUInt64) s (e.symm ▸ h) (by omega) (by omega)).symm.trans (Holds.load (a := a.toUInt64) s (e.symm ▸ k) (by omega) (by omega))
  exact Option.some.inj this

theorem slot_at {off : Nat} (fits : slotFits (pl.program.func f) (pl.alloc f) off 8 = true) : pl.base f + 8 * pl.slotIndex f off = off := by
  simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fits
  have : (pl.program.func f).slotBase % 8 = 0 := by simp [IrFunc.slotBase, alignUp]
  unfold Placement.slotIndex Placement.base
  omega

theorem content_read {w : Memory} (sound : Sound w) {sp : Nat} {lr : Located} {v : VReg} {cs : List Nat} {x : Word} (h : Place pl f v cs)
    (cls : vregClass (pl.program.func f) v = .gpr) (low : w.stackLow ≤ sp) (high : sp + pl.bytes f ≤ w.stackHigh)
    (slots : ∀ i, i < pl.slotCount f → Holds w (sp + pl.base f + 8 * i) (slotWord lr i)) :
    Content (fun r => vget lr.gpr r.toNat) w sp (pl.loc f v) x ↔ pl.read f lr v = .ok (.word x) := by
  unfold Placement.read
  cases h with
  | vec _ hc | mask _ hc | wide _ hc => rw [cls] at hc; cases hc
  | gpr r _ hl _ =>
    rw [cls, hl]
    constructor
    · intro h
      have h : vget lr.gpr r.toNat = x := h
      dsimp only
      rw [h]; rfl
    · intro h
      injection h with h
      injection h
  | word off _ hl fits room =>
    rw [cls, hl]
    dsimp only
    rw [show pl.slot f off 8 = .ok (pl.slotIndex f off) by unfold Placement.slot; rw [ite_eq_left fits]; rfl]
    have at_ := slot_at fits
    have here := slots _ room
    rw [show sp + pl.base f + 8 * pl.slotIndex f off = sp + off by omega] at here
    have inside : off + 8 ≤ pl.bytes f := by
      simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq] at fits
      exact fits.2
    constructor
    · intro h
      show Except.ok _ = Except.ok _
      rw [Holds.unique sound here h (by omega) (by omega)]
    · intro h
      injection h with h
      injection h with h
      exact h ▸ here

theorem param_places {callee : FnId} (h : callee.toNat < pl.program.funcs.size) : Clean (ct.own callee 0) ∧
    ∃ o, Grows (ct.own callee 0) o ∧ ∀ v ∈ (pl.program.func callee).params.toList.map (·.1), Owns (pl.cells callee) o v := by
  have good := ct.good callee h
  have entry := good.entry
  rw [paramsDisjoint_fold] at entry
  obtain ⟨clean, grows, owned⟩ := foldClaim_clean (positive good.located) _ entry
  exact ⟨clean, _, grows, owned⟩

theorem owns_apart {o : Owners} {v w : VReg} (h : Owns (pl.cells f) o v) (k : Owns (pl.cells f) o w) (ne : v.idx ≠ w.idx) :
    ∀ c ∈ codeCells (codeOf (pl.cells f) v), c ∉ codeCells (codeOf (pl.cells f) w) := by
  intro c hc hd
  have := h.held c hc
  have := k.held c hd
  omega

theorem slots_exist {w : Memory} (sound : Sound w) (a n : Nat) (lo : w.stackLow ≤ a) (hi : a + 8 * n ≤ w.stackHigh) :
    ∃ slots : Array Word, slots.size = n ∧ ∀ i, i < n → Holds w (a + 8 * i) (arrGetD slots i 0) := by
  have each (i : Fin n) : ∃ x, Holds w (a + 8 * i.val) x := holds_word sound (by omega) (by omega)
  refine ⟨Array.ofFn fun i => Classical.choose (each i), Array.size_ofFn, fun i lt => ?_⟩
  have := Classical.choose_spec (each ⟨i, lt⟩)
  simpa [arrGetD, lt] using this

theorem Upcoming.start {s : Mach} {block : Spot} (h : s.place = ⟨block, 0⟩) : Upcoming code l s (code.ops l.main block) := by
  unfold Upcoming
  rw [h]
  rfl

theorem do_end {s t : Mach} (_up : Upcoming code l s []) (e : ∀ c, (machine pl.program code words l).step c s = .next t) {full : Prop} {Q : Mach → Prop}
    (q : Q t) : Does pl.program code words l s full Q := .goes (.step e .refl) q

theorem mach_step (p : Program) (c : Choice) (s : Mach) : (machine p code words l).step c s = s.step p code words l.main c := rfl

structure Setting (pl : Placement) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch) : Prop where
  ours : Ours pl code
  good : GoodLaunch l
  sized : ∀ f : FnId, f.toNat < pl.program.funcs.size → Sized pl f
  callable : ∀ f : FnId, f.toNat < pl.program.funcs.size → callable (pl.program.func f) = true
  distinct : words.Distinct code l.main
  hush : ∀ f, K f → (pl.program.func f).usesVectors = false ∧ ∀ i ∈ (pl.program.func f).insts, callsIndirectly i = false ∧
    ∀ g ∈ directCallees #[i], K g
  helped : ∀ stubs, pl.program.rc = some stubs → K stubs.dec
  counts : pl.program.countsAsUsual = true

theorem enter_runs (set : Setting pl K code words l) (hf : f.toNat < pl.program.funcs.size) {s : Mach} {m : Memory} {vs top frames low} {vr : Virtual} {args : Array Word}
    {e : Nat} {full : Prop} (place : s.place = ⟨.entry f, 0⟩) (sp : s.sp.toNat = e) (matched : Matches m s.memory) (align : e % 8 = 0) (lo : s.memory.stackLow ≤ e)
    (hi : top ≤ s.memory.stackHigh) (stack : s.memory.frames = frames) (chain : Chain pl ct K code words l s.memory vs e top s.gpr frames low)
    (calm : Calm K low f s.vec s.mask) (lows : s.memory.stackLow = l.memory.stackLow) (highs : s.memory.stackHigh = l.memory.stackHigh)
    (passed : Passed s (e + 8) args.size fun i => arrGetD args i 0) (above : e + 8 + 8 * (args.size - 6) ≤ s.memory.stackHigh) (enough : (pl.program.func f).params.size ≤ args.size)
    (entered : Virtual.enter (pl.program.func f) args = .ok vr) (short : e < s.memory.stackLow + pl.bytes f + 8 * (pl.saved f).size + 79 → full) :
    Does pl.program code words l s full fun t => t.place = ⟨.site f 0, 0⟩ ∧ ∃ stale base lr,
      Here pl ct K code words l (m.openFrame stale base (pl.program.stackSize f)) f 0 base top vr vs t lr e frames low := by
  have sized := set.sized f hf
  have gap := chain.gap
  have beyond := chain.above set.sized set.good
  have dead : ∀ y, y < e → ¬InFrames s.memory.frames y := by
    rw [stack]
    rintro y lt ⟨fr, mem, lo, _hi⟩
    have := beyond fr mem
    omega
  have callable := set.callable f hf
  simp only [Semantics.callable, Bool.and_eq_true, decide_eq_true_eq] at callable
  have nodup := callable.1.1.1.2
  obtain ⟨classes, values⟩ := bind_facts _ 0 (by simpa using enough) (by simpa [List.map_map] using nodup) entered
  obtain ⟨clean, o, _grows, owned⟩ := param_places (ct := ct) hf
  have good := ct.good f hf
  have owns (q : VReg × Ty) (h : q ∈ (pl.program.func f).params.toList) := owned q.1 (List.mem_map.mpr ⟨q, h, rfl⟩)
  have at_ (q : VReg × Ty) (h : q ∈ (pl.program.func f).params.toList) := place_of good.located (owns q h).usable
  have fits : ∀ q ∈ (pl.program.func f).params.toList, Fits (pl.fp f) (pl.base f) (pl.bytes f) (locOf (pl.alloc f) q.1) :=
    fun q h => place_fits (at_ q h) (classes q h)
  have apart : ((pl.program.func f).params.toList.map fun q => locOf (pl.alloc f) q.1).Pairwise LocApart := by
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj lt
    refine places_apart (at_ _ (List.getElem_mem hi)) (at_ _ (List.getElem_mem hj)) (classes _ (List.getElem_mem hi)) (classes _ (List.getElem_mem hj))
      (owns_apart (owns _ (List.getElem_mem hi)) (owns _ (List.getElem_mem hj)) fun same => ?_)
    have := (nodup.getElem_inj (hi := by simpa using hi) (hj := by simpa using hj)).mp (by simpa using UInt32.toNat_inj.mp same)
    omega
  have up := Upcoming.start (l := l) (code := code) place
  have ops : code.ops l.main (.entry f) = prologueOps (pl.alloc f) (pl.fp f) ++ (paramOps (pl.program.func f) (pl.alloc f) ++ []) := by
    rw [List.append_nil]; exact set.ours.entry f
  rw [ops] at up
  refine (prologue_runs sized up matched sp lo (by omega) align dead short).bind fun t ⟨up1, opened, matched1, same1, vec1, mask1, block1, five, regs1⟩ => ?_
  obtain ⟨low1, high1, frames1⟩ := same_stack matched matched1
  have room := opened.room
  have lowsp := opened.low
  have data := sized.data
  have dead1 : ∀ y, y < e → ¬InFrames t.memory.frames y := by rw [frames1]; exact dead
  have params : ∀ y, y < argumentRegisters.length → argReg y ≠ 4 ∧ argReg y ≠ 5 := by decide
  refine (params_run (m := m) (e := e) (sp := t.sp.toNat) (lo := pl.base f) (hi := pl.bytes f) (fp := pl.fp f) (fun i => arrGetD args i 0) fits apart (fun big => ?_) matched1 rfl five (by have := matched.right.low; omega)
    lowsp (by omega) (by omega) (fun y _ lt => dead1 y (by omega)) (fun i lt six => ?_) (fun i lt six => ⟨by omega, ?_⟩) up1).bind fun u ⟨up2, touch, sp2, got⟩ => ?_
  · unfold Placement.fp Allocation.needsFp
    simp [big]
  · rw [regs1 _ (params i six).1 fun _ => (params i six).2]
    exact passed.regs i (by omega) six
  · exact (passed.stack i (by omega) six).same same1 (by omega) (by omega) (.inr (by omega))
  obtain ⟨low2, high2, frames2⟩ := same_stack matched1 touch.matched
  obtain ⟨slots, count, slotAt⟩ := slots_exist touch.matched.right (t.sp.toNat + pl.base f) (pl.slotCount f) (by omega) (by have := pl.slot_end (f := f); omega)
  have outside (y : Nat) (iny : s.memory.InStack y) (past : t.sp.toNat + pl.bytes f ≤ y) : u.memory.byte y = t.memory.byte y := by
    refine touch.bytes y (by unfold Memory.InStack at *; omega) fun off mem => ?_
    obtain ⟨q, mem, eq⟩ := List.mem_map.mp mem
    have := fits q mem
    rw [eq] at this
    have : pl.base f ≤ off ∧ off + 8 ≤ pl.bytes f := this
    omega
  have hold {a : Nat} {x : Word} (h : Holds t.memory a x) (lo : t.sp.toNat + pl.bytes f ≤ a) (hi : a + 8 ≤ s.memory.stackHigh) : Holds u.memory a x := fun k lt => by
    rw [outside _ ⟨by omega, by omega⟩ (by omega)]
    exact h k lt
  have link : pl.fp f = true → pl.link f = 8 := fun h => ite_eq_left h
  have untouched (y : UInt8) (h0 : y ≠ 0) (no : ∀ q ∈ (pl.program.func f).params.toList, locOf (pl.alloc f) q.1 ≠ .reg y) : u.reg y = t.reg y :=
    touch.regs y h0 fun mem => by
      obtain ⟨q, mem, eq⟩ := List.mem_map.mp mem
      exact no q mem eq
  let lr : Located := { gpr := u.gpr, vec := u.vec, mask := u.mask, slots, entry := s.gpr }
  let final : Mach := { u with memory := u.memory.push u.sp.toNat (pl.program.stackSize f) }.go (.site f 0) 0
  have small := size_base (pl := pl) (f := f)
  have pushedM : Matches (m.openFrame u.memory.byte u.sp.toNat (pl.program.stackSize f)) (u.memory.push u.sp.toNat (pl.program.stackSize f)) :=
    touch.matched.push (by omega) (by omega)
  have regions : (u.memory.push u.sp.toNat (pl.program.stackSize f)).byte = u.memory.byte := by unfold Memory.push; split <;> rfl
  have lowp : (u.memory.push u.sp.toNat (pl.program.stackSize f)).stackLow = u.memory.stackLow := by unfold Memory.push; split <;> rfl
  have highp : (u.memory.push u.sp.toNat (pl.program.stackSize f)).stackHigh = u.memory.stackHigh := by unfold Memory.push; split <;> rfl
  have holdp {a : Nat} {x : Word} (h : Holds u.memory a x) : Holds (u.memory.push u.sp.toNat (pl.program.stackSize f)) a x := fun k lt => by rw [regions]; exact h k lt
  refine do_end (t := final) up2 (fun c => ?_) ⟨rfl, u.memory.byte, u.sp.toNat, lr, ?_⟩
  · rw [mach_step]
    unfold Mach.step
    have block : u.place.block = .entry f := by rw [touch.block, block1, place]
    rw [up2.ended, block]
    rfl
  · refine ⟨⟨hf, clean, fun v x own hx => ?_, ⟨?_, count, fun r hr no => ?_⟩⟩, rfl, rfl, rfl, ?_, pushedM, by
        rw [show final.memory = u.memory.push u.sp.toNat (pl.program.stackSize f) from rfl, Memory.push_frames, frames2, frames1, stack], ?_, ?_, ?_, ?_⟩
    · rcases values v.idx x hx with old | ⟨k, hk, ev, ex⟩
      · unfold arrGetD arrReplicate at old
        split at old
        · rw [Array.getElem_replicate] at old; cases old
        · cases old
      · have hk : k < (pl.program.func f).params.size := by simpa using hk
        have mem : (pl.program.func f).params[k] ∈ (pl.program.func f).params.toList := by simp
        have same : v = (pl.program.func f).params[k].1 := by
          have ev : v.idx = (pl.program.func f).params[k].1.idx := by simpa using ev
          exact congrArg VReg.mk (UInt32.toNat_inj.mp ev)
        subst same
        rw [ex]
        refine (content_read (lr := lr) touch.matched.right (sp := t.sp.toNat) (at_ _ mem) (classes _ mem) (by omega) (by omega) slotAt).mp ?_
        have := got k hk
        rw [Nat.zero_add]
        exact this
    · have (vr' : Virtual) : ∀ (ps : List (VReg × Ty)) (i : Nat) {vr : Virtual}, bindParams (Virtual.write (pl.program.func f)) args ps i vr = .ok vr' → vr'.size = vr.size := by
        intro ps
        induction ps with
        | nil => intro i vr h; cases h; rfl
        | cons q ps ih =>
          intro i vr h
          rw [bindParams] at h
          cases hw : Virtual.write (pl.program.func f) vr q.1 (args[i]?.map .word) with
          | error e => rw [hw] at h; cases h
          | ok vr1 =>
            rw [hw] at h
            rw [ih _ h]
            unfold Virtual.write at hw
            repeat' first | split at hw | cases hw
            all_goals exact size_aset _ _ _
      exact (this vr _ _ entered).trans (Array.size_replicate ..)
    · have back : r.toUInt8.toNat = r := by have := calleeSaved_lt hr; simp; omega
      have ne := callee_ne (r := r.toUInt8) (by rw [back]; exact hr)
      have no5 : pl.fp f = true → r.toUInt8 ≠ 5 := fun fp e5 => by
        rw [Allocation.savesGpr, e5] at no
        have : (pl.alloc f).needsFp (pl.program.func f) = true := fp
        simp [this] at no
      have := (untouched r.toUInt8 (fun e0 => by rw [e0] at back; rw [← back] at hr; exact absurd hr (by decide)) fun q mem eq => ?_).trans (regs1 _ ne.1 no5)
      · unfold Mach.reg at this
        rwa [back] at this
      · have home := at_ q mem
        have cls := classes q mem
        generalize codeCells _ = cs at home
        cases home with
        | vec _ hc | mask _ hc | wide _ hc => rw [cls] at hc; cases hc
        | word off _ hl _ _ => rw [show pl.loc f q.1 = locOf (pl.alloc f) q.1 from rfl, eq] at hl; cases hl
        | gpr r' _ hl home =>
          rw [show pl.loc f q.1 = locOf (pl.alloc f) q.1 from rfl, eq] at hl
          cases hl
          rw [home_saved home (by rw [back]; exact hr)] at no
          cases no
    · rw [show final.memory = u.memory.push u.sp.toNat (pl.program.stackSize f) from rfl, sp2]
      rw [sp2] at lowp highp holdp
      refine ⟨by rw [lowp]; omega, by rw [highp]; omega, opened.align, room, opened.exact, opened.tight, count, fun i lt => holdp (slotAt i lt), fun i lt => holdp (hold (opened.saves i lt) (by omega) (by omega)),
        fun fp => ⟨holdp (hold (opened.base fp) (by have := link fp; omega) (by omega)), ?_⟩, sp2⟩
      · refine Eq.trans (congrArg UInt64.toNat (untouched 5 (by decide) fun q mem eq => ?_)) (five fp)
        have := fits q mem
        rw [eq] at this
        exact this.2 fp rfl
    · refine (chain.keep set.sized set.good (by have := set.good.top.2.2.1; omega) (lowp.trans (low2.trans low1)) (highp.trans (high2.trans high1)) fun y ey hy _ => ?_)
      show (u.memory.push u.sp.toNat (pl.program.stackSize f)).byte y = _
      rw [regions, outside y ⟨by omega, by omega⟩ (by omega)]
      exact same1.bytes y ⟨by omega, by omega⟩ (.inr ey)
    · rw [show final.vec = s.vec from touch.vec.trans vec1, show final.mask = s.mask from touch.mask.trans mask1]
      exact calm
    · exact (lowp.trans (low2.trans low1)).trans lows
    · exact (highp.trans (high2.trans high1)).trans highs

end Martel.Semantics
