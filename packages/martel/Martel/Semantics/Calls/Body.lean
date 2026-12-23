import Martel.Semantics.Calls.Tails

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem eval_memory {m w : Memory} (e : Matches m w) (p : Program) (base : Nat) (args : CallArgs) (read : ReadReg) (inst : Inst) :
    Refines (eval p m base args read inst) (eval p w.whole base args read inst) := by
  cases inst
  case load dst kind addr =>
    refine Refines.bind (.refl _) fun a => ?_
    cases kind
    case v64U8 =>
      intro x h
      dsimp only at h ⊢
      cases got : m.loadVec a with
      | none => rw [got] at h; cases h
      | some v => rw [got] at h; rw [e.loadVec_whole got]; exact h
    all_goals
      intro x h
      dsimp only at h ⊢
      split at h
      · rename_i got; rw [e.load_whole got]; exact h
      · cases h
  case atomicLoad dst addr =>
    refine Refines.bind (.refl _) fun a => ?_
    intro x h
    split at h
    · rename_i got; rw [e.load_whole got]; exact h
    · cases h
  case ret v => cases v <;> exact .refl _
  all_goals exact .refl _

theorem Holds.loadVec {w : Memory} (s : Sound w) {a : Word} {xs : Nat → Word} (h : ∀ k, k < 8 → Holds w (a.toNat + 8 * k) (xs k)) (lo : w.stackLow ≤ a.toNat)
    (hi : a.toNat + 64 ≤ w.stackHigh) : w.whole.loadVec a = some ⟨xs 0, xs 1, xs 2, xs 3, xs 4, xs 5, xs 6, xs 7⟩ := by
  obtain ⟨i, hi', at_, _, c, _⟩ := locate_stack (n := 63) s lo hi
  unfold Memory.loadVec
  rw [at_]
  have each : ∀ k, k < 8 → (arrGetD w.regions i default).loadWord (a.toNat + 8 * k) 8 = xs k := by
    intro k lt
    simp only [arrGetD, hi', dite_true]
    rw [loadWord_joined (w := xs k), joined_eight]
    intro j jt
    rw [← h k lt j jt, s.tidy.byte hi' (covers_part c (by omega) (by omega))]
  show some (Vec512.mk ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _)
    ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _) ((arrGetD w.regions i default).loadWord _ _)) = _
  rw [each 0 (by decide), each 1 (by decide), each 2 (by decide), each 3 (by decide), each 4 (by decide), each 5 (by decide), each 6 (by decide), each 7 (by decide)]

section
variable {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem code_loc_same (ours : Ours pl code) (g : FnId) (v : VReg) : (code.placement pl.program).loc g v = pl.loc g v := by
  unfold Placement.loc Placement.alloc Code.placement
  rw [ours.allocations]

theorem Here.readV (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (set : Setting pl K code words l) (h : pc < (pl.program.func g).insts.size) {v : VReg} {x : Val}
    (mem : v ∈ instReads (pl.program.func g).callArgs (pl.program.func g).insts[pc]) (read : vr.read v = .ok x) : s.readV pl.program code g v = .ok x := by
  obtain ⟨read', place⟩ := here.reads h mem read
  have framed := here.framed
  have low_ := framed.low
  have high := framed.high
  have room := framed.room
  have sound := here.matched.right
  have cap := sound.high
  obtain ⟨sps, _⟩ := here.dead set
  have slot (off : Nat) (h : off + 8 ≤ pl.bytes g) : (s.slot off).toNat = base + off := by rw [← sps]; exact slot_word s off (by omega)
  unfold Mach.readV
  rw [code_loc_same set.ours]
  unfold Placement.read at read'
  generalize codeCells _ = cs at place
  cases place with
  | gpr r cls loc _ => rw [cls, loc] at read' ⊢; dsimp only at read' ⊢; rw [here.gpr]; exact read'
  | vec r cls loc _ => rw [cls, loc] at read' ⊢; dsimp only at read' ⊢; rw [here.vec]; exact read'
  | mask r cls loc _ _ => rw [cls, loc] at read' ⊢; dsimp only at read' ⊢; rw [here.mask]; exact read'
  | word off cls loc fits lt =>
    have at_ := slot_at fits
    have inside : off + 8 ≤ pl.bytes g := by simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq] at fits; exact fits.2
    have holds := framed.slots _ lt
    rw [show base + pl.base g + 8 * pl.slotIndex g off = base + off by omega] at holds
    have got : s.memory.whole.load (s.slot off) 8 = some (slotWord lr (pl.slotIndex g off)) :=
      Holds.load sound (by rw [slot off inside]; exact holds) (by rw [slot off inside]; omega) (by rw [slot off inside]; omega)
    cases c : vregClass (pl.program.func g) v with
    | vec => exact absurd c cls
    | gpr | mask =>
      rw [c, loc] at read'
      rw [loc]
      dsimp only at read' ⊢
      rw [slot_ok fits] at read'
      rw [got]
      exact read'
  | wide off cls loc fits lt =>
    have fits8 : slotFits (pl.program.func g) (pl.alloc g) off 8 = true := by simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fits ⊢; omega
    have at_ := slot_at fits8
    have inside : off + 64 ≤ pl.bytes g := by simp only [slotFits, Bool.and_eq_true, decide_eq_true_eq] at fits; exact fits.2
    have sl := slot off (by omega)
    have got := Holds.loadVec (a := s.slot off) (xs := fun k => slotWord lr (pl.slotIndex g off + k)) sound (fun k kt => by
      have := framed.slots (pl.slotIndex g off + k) (by omega)
      rwa [show base + pl.base g + 8 * (pl.slotIndex g off + k) = (s.slot off).toNat + 8 * k by omega] at this) (by omega) (by omega)
    rw [cls, loc] at read' ⊢
    dsimp only at read' ⊢
    rw [slot_ok fits] at read'
    rw [got]
    exact read'

theorem Here.eval (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (set : Setting pl K code words l) (h : pc < (pl.program.func g).insts.size) {action : Action}
    (ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok action) :
    Semantics.eval pl.program s.memory.whole s.sp.toNat (pl.program.func g).callArgs (s.readV pl.program code g) (pl.program.func g).insts[pc] = .ok action := by
  rw [(here.dead set).1]
  exact eval_memory here.matched _ _ _ _ _ _ (eval_refines _ _ _ _ _ (fun v mem x read => here.readV set h mem read) _ ev)

theorem vset_get {n : Nat} (v : Vector Word n) (d r : Nat) (w : Word) (hr : r < n) : vget (vset v d w) r = if d = r then w else vget v r := by
  by_cases e : d = r
  · subst e; rw [ite_eq_left rfl]; exact vget_vset_eq _ _ _ hr
  · rw [ite_eq_right e]; exact vget_vset_ne _ _ (fun h => e h)

theorem finish_exact (s : Mach) (ours : Ours pl code) (junk : Junk) (inst : Inst) {lr : Located} (gpr : s.gpr = lr.gpr) (vec : s.vec = lr.vec) (mask : s.mask = lr.mask) (novec : isVecClobber inst = false) :
    pl.clobber ⟨(s.finish pl.program code junk g inst).gpr, (s.finish pl.program code junk g inst).vec, (s.finish pl.program code junk g inst).mask, fun _ => 0⟩ g inst lr =
      { lr with gpr := (s.finish pl.program code junk g inst).gpr, vec := (s.finish pl.program code junk g inst).vec, mask := (s.finish pl.program code junk g inst).mask } ∧
    SameVecs lr.vec lr.mask (s.finish pl.program code junk g inst).vec (s.finish pl.program code junk g inst).mask ∧ vget (s.finish pl.program code junk g inst).gpr 5 = vget s.gpr 5 ∧
      vget (s.finish pl.program code junk g inst).gpr 4 = vget s.gpr 4 := by
  have place : code.placement pl.program = pl := by unfold Code.placement; rw [ours.allocations]
  have regs : ∀ r, r < 16 → ¬Clobbered pl g inst r → vget (s.finish pl.program code junk g inst).gpr r = vget lr.gpr r := by
    intro r lt no
    unfold Mach.finish
    rw [place]
    dsimp only
    rw [vset_get _ _ _ _ lt, clobber_gpr _ _ _ _ lt]
    split
    · rename_i e; subst e; rw [gpr]
    · exact (ite_eq_right no).trans (by dsimp only; rw [gpr])
  have vecs : SameVecs lr.vec lr.mask (s.finish pl.program code junk g inst).vec (s.finish pl.program code junk g inst).mask := by
    unfold Mach.finish
    rw [place]
    unfold Placement.clobber
    dsimp only
    rw [novec]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rw [vec, mask]
    refine ⟨fun r _lt no => ?_, fun r _lt no => vget_vset_ne _ _ (Ne.symm no)⟩
    simp only [scratchVecs, List.mem_cons, List.not_mem_nil, or_false, not_or] at no
    obtain ⟨a, b, c, d⟩ := no
    simp only [scratchVecs, List.foldl_cons, List.foldl_nil]
    rw [vget_vset_ne _ _ (Ne.symm d), vget_vset_ne _ _ (Ne.symm c), vget_vset_ne _ _ (Ne.symm b), vget_vset_ne _ _ (Ne.symm a)]
  refine ⟨clobber_exact _ _ _ _ regs fun _ => vecs, vecs, ?_, ?_⟩
  · exact (vset_get _ _ _ _ (by decide)).trans (ite_eq_left rfl)
  · rw [regs 4 (by decide) ?_, gpr]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h) <;> revert h <;> decide

theorem gpr_only (set : Setting pl K code words l) {low : Low} {v : VReg} (quiet : ∃ a, low = some a) (calm : ∀ a, low = some a → K g) : vregClass (pl.program.func g) v = .gpr := by
  obtain ⟨a, ha⟩ := quiet
  have no := (set.hush g (calm a ha)).1
  by_cases c : vregClass (pl.program.func g) v = .gpr
  · exact c
  · rw [uses_of_class c] at no; cases no

structure Settled (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch) (m : Memory) (g : FnId) (base top : Nat) (vs : List (Frame Virtual))
    (t : Mach) (lr : Located) (e : Nat) (frames : List (Nat × Nat)) (low : Low) : Prop where
  mirror : Mirror pl g m e base t lr
  stack : t.memory.frames = pushed base (pl.program.stackSize g) frames
  chain : Chain pl ct K code words l t.memory vs e top lr.entry frames low
  calm : Calm K low g t.vec t.mask
  lows : t.memory.stackLow = l.memory.stackLow
  highs : t.memory.stackHigh = l.memory.stackHigh

theorem Settled.rel {t : Mach} (st : Settled pl ct K code words l m g base top vs t lr e frames low) (regs : Regs pl ct g pc vr lr) (place : t.place = ⟨.site g pc, 0⟩) :
    Rel pl ct K code words l ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ t :=
  .mk ⟨regs, st.mirror.gpr, st.mirror.vec, st.mirror.mask, st.mirror.framed, st.mirror.matched, st.stack, st.chain, st.calm, st.lows, st.highs⟩ place

theorem Here.settle (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (set : Setting pl K code words l) {inst : Inst} (junk : Junk) (novec : isVecClobber inst = false)
    {m' w' : Memory} (matched : Matches m' w') (moved : Unmoved s.memory w') (frames' : w'.frames = s.memory.frames) (lows : w'.stackLow = s.memory.stackLow) (highs : w'.stackHigh = s.memory.stackHigh)
    (place : CodePlace) : ∃ junk', Settled pl ct K code words l m' g base top vs { s.finish pl.program code junk g inst with memory := w', place } (pl.clobber junk' g inst lr) e frames low := by
  obtain ⟨exact_, vecs, five, four⟩ := finish_exact (g := g) s set.ours junk inst here.gpr here.vec here.mask novec
  have sized := set.sized g here.regs.inRange
  have framed := here.framed
  have low_ := framed.low
  have high := framed.high
  have room := framed.room
  have data := sized.data
  have small := size_base (pl := pl) (f := g)
  have above := here.chain.above set.sized set.good
  have clear := clear_between sized here.stack above
  refine ⟨⟨(s.finish pl.program code junk g inst).gpr, (s.finish pl.program code junk g inst).vec, (s.finish pl.program code junk g inst).mask, fun _ => 0⟩, ?_⟩
  rw [exact_]
  refine ⟨⟨rfl, rfl, rfl, ?_, matched⟩, frames'.trans here.stack, ?_, ?_, lows.trans here.lows, highs.trans here.highs⟩
  · refine (framed.keep data lows highs fun y lo hi => moved y ⟨by omega, by omega⟩ (clear y lo hi)).regs rfl rfl ?_ fun _ => ?_
    · exact four.trans (by rw [here.gpr])
    · exact five.trans (by rw [here.gpr])
  · refine here.chain.moved set here.lows here.highs lows highs (by omega) fun y iny le no => moved y iny ?_
    rw [here.stack]
    rintro ⟨fr, mem, lo, hi⟩
    rcases mem_pushed mem with rfl | mem
    · dsimp only at lo hi; omega
    · exact no ⟨fr, mem, lo, hi⟩
  · intro a ha
    refine ⟨(here.calm a ha).1, (here.calm a ha).2.trans ?_⟩
    rw [here.vec, here.mask]
    exact vecs

theorem Settled.wrote {t : Mach} (st : Settled pl ct K code words l m g base top vs t lr e frames low) (set : Setting pl K code words l) (sized : Sized pl g) {v : VReg} {x : Val} {lr' : Located} {cs : List Nat}
    (place : Place pl g v cs) (cls : x.regClass = vregClass (pl.program.func g) v) (put : pl.put g lr v x = .ok lr') (entry : lr'.entry = lr.entry) :
    ∃ t', t.writeV pl.program code g v x = some t' ∧ t'.place = t.place ∧ Settled pl ct K code words l m g base top vs t' lr' e frames low := by
  have above := st.chain.above set.sized set.good
  obtain ⟨t', done, mir, place', same⟩ := st.mirror.write sized set.ours (fun y lo hi => clear_between sized st.stack above y lo (by omega)) place cls put
  obtain ⟨low', high', frames'⟩ := same_stack st.mirror.matched mir.matched
  have := st.mirror.framed.low
  have := st.mirror.framed.room
  refine ⟨t', done, place', mir, frames'.trans st.stack, ?_, ?_, low'.trans st.lows, high'.trans st.highs⟩
  · rw [entry]
    exact st.chain.moved set st.lows st.highs low' high' (by omega) fun y iny le _ => same y iny le
  · intro a ha
    refine ⟨(st.calm a ha).1, ?_⟩
    have c := gpr_only (v := v) set ⟨a, ha⟩ fun a ha => (st.calm a ha).1
    rw [c] at cls
    cases x with
    | word x =>
      obtain ⟨ev, em⟩ := put_word_rest put
      rw [mir.vec, mir.mask, ev, em, ← st.mirror.vec, ← st.mirror.mask]
      exact (st.calm a ha).2
    | vec _ | mask _ => cases cls

theorem write_class {func : IrFunc} {vr vr' : Virtual} {v : VReg} {x : Val} (h : Virtual.write func vr v (some x) = .ok vr') : x.regClass = vregClass func v := by
  unfold Virtual.write at h
  split at h
  · dsimp only at h
    split at h
    · rename_i cls; exact class_eq cls
    · cases h
  · cases h

theorem Here.writes (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (set : Setting pl K code words l) (h : pc < (pl.program.func g).insts.size)
    (falls_ : falls (pl.program.func g).insts[pc] = true) (junk : Junk) (novec : isVecClobber (pl.program.func g).insts[pc] = false)
    {m' w' : Memory} (matched : Matches m' w') (moved : Unmoved s.memory w') (frames' : w'.frames = s.memory.frames) (lows : w'.stackLow = s.memory.stackLow) (highs : w'.stackHigh = s.memory.stackHigh)
    {x : Val} {vr' : Virtual} {d : VReg} (same : d = (pl.program.func g).insts[pc].defV) (hw : Virtual.write (pl.program.func g) vr d (some x) = .ok vr') :
    ∃ t, Mach.writeV pl.program code { s.finish pl.program code junk g (pl.program.func g).insts[pc] with memory := w', place := ⟨.site g (pc + 1), 0⟩ } g d x = some t ∧
      Rel pl ct K code words l ⟨m', ⟨⟨g, pc + 1, base, top, vr'⟩, vs⟩⟩ t := by
  subst same
  obtain ⟨junk', st⟩ := here.settle set junk novec matched moved frames' lows highs ⟨.site g (pc + 1), 0⟩
  obtain ⟨lr', wrote, regs, entry⟩ := write_regs junk' junk' h falls_ here.regs hw
  have cls := write_class hw
  have put : pl.put g (pl.clobber junk' g (pl.program.func g).insts[pc] lr) (pl.program.func g).insts[pc].defV x = .ok lr' := by
    unfold Placement.write at wrote
    dsimp only at wrote
    split at wrote
    · exact wrote
    · cases wrote
  have place := def_place h here.regs (write_defined (ct.good g here.regs.inRange).narrow here.regs.kept.width hw)
  obtain ⟨t', done, place', st'⟩ := st.wrote set (set.sized g here.regs.inRange) place cls put (by rw [clobber_entry]; exact entry)
  exact ⟨t', done, st'.rel regs place'⟩

theorem Here.nexts (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (set : Setting pl K code words l) (h : pc < (pl.program.func g).insts.size)
    (falls_ : falls (pl.program.func g).insts[pc] = true) (quiet : (pl.program.func g).insts[pc].defV.isSome = false) (junk : Junk) (novec : isVecClobber (pl.program.func g).insts[pc] = false)
    {m' w' : Memory} (matched : Matches m' w') (moved : Unmoved s.memory w') (frames' : w'.frames = s.memory.frames) (lows : w'.stackLow = s.memory.stackLow) (highs : w'.stackHigh = s.memory.stackHigh) :
    Rel pl ct K code words l ⟨m', ⟨⟨g, pc + 1, base, top, vr⟩, vs⟩⟩ { s.finish pl.program code junk g (pl.program.func g).insts[pc] with memory := w', place := ⟨.site g (pc + 1), 0⟩ } := by
  obtain ⟨junk', st⟩ := here.settle set junk novec matched moved frames' lows highs ⟨.site g (pc + 1), 0⟩
  exact st.rel (after_regs junk' h falls_ here.regs quiet) rfl
end

end Martel.Semantics
