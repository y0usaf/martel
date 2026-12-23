import Martel.Semantics.Calls.Ordinary

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}
variable {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem Settled.go {t : Mach} (st : Settled pl ct K code words l m g base top vs t lr e frames low) (block : Spot) (at_ : Nat) :
    Settled pl ct K code words l m g base top vs (t.go block at_) lr e frames low :=
  ⟨⟨st.mirror.gpr, st.mirror.vec, st.mirror.mask, st.mirror.framed, st.mirror.matched⟩, st.stack, st.chain, st.calm, st.lows, st.highs⟩

theorem Here.adjust (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (inst : Inst) {t : Mach} (moved : Moved s t) (regs : ∀ y, y ≠ 0 → t.reg y = s.reg y) :
    ∃ junk, Settled pl ct K code words l m g base top vs t (pl.clobber junk g inst lr) e frames low := by
  have gprs : ∀ r, r < 16 → r ≠ 0 → vget t.gpr r = vget lr.gpr r := by
    intro r lt no
    have back : r.toUInt8.toNat = r := by simp; omega
    have := regs r.toUInt8 (by rintro e; rw [e] at back; exact no back.symm)
    unfold Mach.reg at this
    rw [back] at this
    rw [this, here.gpr]
  have exact_ : pl.clobber ⟨t.gpr, t.vec, t.mask, fun _ => 0⟩ g inst lr = { lr with gpr := t.gpr, vec := t.vec, mask := t.mask } := by
    refine clobber_exact _ _ _ _ (fun r lt no => gprs r lt ?_) fun _ => ?_
    · rintro rfl; exact no (.inr (.inr (.inr (by decide))))
    · rw [moved.vec, moved.mask, here.vec, here.mask]; exact .refl _ _
  refine ⟨⟨t.gpr, t.vec, t.mask, fun _ => 0⟩, ?_⟩
  rw [exact_]
  have mem := moved.memory
  refine ⟨⟨rfl, rfl, rfl, ?_, by rw [mem]; exact here.matched⟩, by rw [mem]; exact here.stack, by rw [mem]; exact here.chain, by rw [moved.vec, moved.mask]; exact here.calm,
    by rw [mem]; exact here.lows, by rw [mem]; exact here.highs⟩
  rw [mem]
  exact here.framed.regs rfl rfl (gprs 4 (by decide) (by decide)) fun _ => gprs 5 (by decide) (by decide)

theorem read_written {func : IrFunc} {vr vr' : Virtual} {v : VReg} {x : Word} (h : Virtual.write func vr v (some (.word x)) = .ok vr') : vr'.read v = .ok (.word x) := by
  obtain ⟨lt, _, rfl⟩ := write_word h
  unfold Virtual.read
  rw [arrGetD_aset_of, ite_eq_left ⟨rfl, lt⟩]
  rfl

theorem const_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {dst : VReg} {val : I64} (is : (pl.program.func g).insts[pc] = .constI64 dst val) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  have ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok (.write dst (.word val.bits)) := by rw [is]; rfl
  have step (c : Choice) := means_perform (l := l) (top := top) (vs := vs) h (by trivial) ev c
  cases hw : Virtual.write (pl.program.func g) vr dst (some (.word val.bits)) with
  | error why => exact undefined_progress ((step _).trans (perform_error hw))
  | ok vr' =>
  have quiet := fixed_step fun c => (step c).trans (perform_next hw)
  have block : s.place.block = .site g pc := by rw [place]
  have up := Upcoming.start (l := l) (code := code) place
  have ops : code.ops l.main (.site g pc) = ((code.site g pc).map (·.1)).getD [] := rfl
  have site := set.ours.site g pc
  unfold siteOps at site
  rw [here.inst h, is] at site
  dsimp only at site
  by_cases fused : returnsAtOnce (pl.program.func g) pc dst = true
  · rw [ite_eq_left fused] at site
    rw [ops, site] at up
    unfold returnsAtOnce at fused
    split at fused
    case h_2 => cases fused
    rename_i r found
    have same := vreg_eq fused
    subst same
    obtain ⟨h', is'⟩ := Array.getElem?_eq_some_iff.mp found
    obtain ⟨t, go, up', moved, regs⟩ := (do_const (p := pl.program) (words := words) (full := False) (by decide) up).goes'
    refine (Forth.before go quiet (finish_forth set here h' moved (sp_same regs (by decide)) (moved.block.trans block) (fun r hr => (regs r).trans (ite_eq_right ?_))
      (fun x hx => ?_) up' (value := some val.bits) ?_)).progress
    · rintro rfl; revert hr; decide
    · cases hx; exact (regs 0).trans (ite_eq_left rfl)
    · rw [is']
      show (readWord _ _ >>= _) = _
      unfold readWord
      rw [read_written hw]
      rfl
  rw [ite_eq_right fused] at site
  have same : dst = (pl.program.func g).insts[pc].defV := by rw [is]; rfl
  have falls_ : falls (pl.program.func g).insts[pc] = true := by rw [is]; rfl
  have finish {t : Mach} (moved : Moved s t) (regs : ∀ y, y ≠ 0 → t.reg y = s.reg y) :
      ∃ t', t.on.writeV pl.program code g dst (.word val.bits) = some t' ∧ t'.place = t.on.place ∧ Rel pl ct K code words l ⟨m, ⟨⟨g, pc + 1, base, top, vr'⟩, vs⟩⟩ (t'.go (.site g (pc + 1)) 0) := by
    obtain ⟨junk, st⟩ := here.adjust (pl.program.func g).insts[pc] moved regs
    have st := st.go t.place.block (t.place.at_ + 1)
    have hw' := hw
    rw [same] at hw'
    obtain ⟨lr', wrote, regs', entry⟩ := write_regs junk junk h falls_ here.regs hw'
    have cls := write_class hw'
    have put : pl.put g (pl.clobber junk g (pl.program.func g).insts[pc] lr) (pl.program.func g).insts[pc].defV (.word val.bits) = .ok lr' := by
      unfold Placement.write at wrote
      dsimp only at wrote
      split at wrote
      · exact wrote
      · cases wrote
    have placeD := def_place h here.regs (write_defined (ct.good g here.regs.inRange).narrow here.regs.kept.width hw')
    obtain ⟨t', done, place', st'⟩ := st.wrote set (set.sized g here.regs.inRange) placeD cls put (by rw [clobber_entry]; exact entry)
    rw [same]
    exact ⟨t', done, place', (st'.go _ _).rel regs' rfl⟩
  have close {t t' : Mach} {op : Op} (go : (machine pl.program code words l).Goes s t) (up : Upcoming code l t [op]) (exec : t.exec pl.program words op = .next t') (place' : t'.place = t.on.place)
      (blockt : t.place.block = .site g pc) {ops : List Op} (site : code.site g pc = some (ops, pc + 1)) (rel : Rel pl ct K code words l ⟨m, ⟨⟨g, pc + 1, base, top, vr'⟩, vs⟩⟩ (t'.go (.site g (pc + 1)) 0)) :
      Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
    have last := site_end (pl := pl) (words := words) (up.next (t := t') place') (by rw [place']; exact blockt) site
    refine (Forth.before go .refl (.goes ⟨t', fun c => (up.step c).trans exec, .step last .refl⟩ quiet rel)).progress
  cases loc : locOf (pl.alloc g) dst with
  | reg r =>
    rw [loc] at site
    rw [ops, site] at up
    obtain ⟨t', done, place', rel⟩ := finish (.refl s) fun _ _ => rfl
    refine close .refl up ?_ place' block site rel
    unfold Mach.writeV at done
    rw [code_loc_same set.ours, show pl.loc g dst = _ from loc] at done
    cases done
    rfl
  | spill off =>
    rw [loc] at site
    rw [ops, site] at up
    obtain ⟨t, go, up', moved, regs⟩ := (do_const (p := pl.program) (words := words) (full := False) (by decide) up).goes'
    obtain ⟨t', done, place', rel⟩ := finish moved fun y no => (regs y).trans (ite_eq_right (Ne.symm no))
    refine close go up' ?_ place' (moved.block.trans block) site rel
    unfold Mach.writeV at done
    rw [code_loc_same set.ours, show pl.loc g dst = _ from loc] at done
    have r0 : t.reg gprScratchA = val.bits := (regs _).trans (ite_eq_left rfl)
    show orBadAddress ((t.memory.put (t.sp + _) 8 (t.reg gprScratchA)).map _) = _
    rw [r0]
    exact congrArg orBadAddress done

end Martel.Semantics
