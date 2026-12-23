import Martel.Semantics.Calls.Thunks

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}
variable {m m' : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem goesOn_after {S : Type} {A : System S} {s t u v : S} (go : A.Goes s t) (e : ∀ c, A.step c t = .next u) (k : A.GoesOn u v) : A.GoesOn s v := by
  have rest : A.Goes u v := .step k.choose_spec.1 k.choose_spec.2
  cases go with
  | refl => exact ⟨u, e, rest⟩
  | step first go => exact ⟨_, first, go.trans (.step e rest)⟩

theorem two_params {func : IrFunc} {x y : Word} {vr : Virtual} (params : func.params.toList.map (·.1) = [⟨0⟩, ⟨1⟩]) (h : Virtual.enter func #[x, y] = .ok vr) :
    vr.read ⟨0⟩ = .ok (.word x) ∧ vr.read ⟨1⟩ = .ok (.word y) := by
  unfold Virtual.enter at h
  revert h params
  generalize func.params.toList = ps
  intro params h
  match ps, params with
  | [(a, ta), (b, tb)], params =>
    cases params
    simp only [bindParams] at h
    cases first : Virtual.write func (arrReplicate func.nVRegs none) ⟨0⟩ (some (.word x)) with
    | error why => rw [show ((#[x, y] : Array Word)[0]?.map Val.word) = some (.word x) from rfl, first] at h; cases h
    | ok vr1 =>
      rw [show ((#[x, y] : Array Word)[0]?.map Val.word) = some (.word x) from rfl, first] at h
      cases second : Virtual.write func vr1 ⟨1⟩ (some (.word y)) with
      | error why =>
        change (Virtual.write func vr1 ⟨1⟩ (some (.word y)) >>= _) = _ at h
        rw [second] at h
        cases h
      | ok vr2 =>
        change (Virtual.write func vr1 ⟨1⟩ (some (.word y)) >>= _) = _ at h
        rw [second] at h
        cases h
        exact ⟨((written_reads second).2 ⟨0⟩ (by decide)).trans (written_reads first).1, (written_reads second).1⟩

theorem shaped_range {start : Array Inst} {back : UInt32} (shaped : Shaped pl.program f start back) : f.toNat < pl.program.funcs.size := by
  refine Decidable.byContradiction fun no => ?_
  have params := shaped.params
  unfold Program.func arrGetD at params
  rw [dite_eq_right no] at params
  cases params

theorem count_enters {start : Array Inst} {back : UInt32} (shaped : Shaped pl.program f start back) {x : Word} {v : State Virtual}
    (step : ∀ c, (meaning 8 pl.program l).step c v = enterAligned 8 pl.program c m f base vs #[x, 1]) (align : base % 8 = 0) (lo : m.stackLow ≤ base) (hi : base ≤ m.stackHigh) :
    (meaning 8 pl.program l).Undefined (FairStack pl.program l) v ∨
      ∃ vr, (meaning 8 pl.program l).Quiet (FairStack pl.program l) 1 v ⟨m, ⟨⟨f, 0, base, base, vr⟩, vs⟩⟩ ∧ vr.read ⟨0⟩ = .ok (.word x) ∧ vr.read ⟨1⟩ = .ok (.word 1) := by
  have hf := shaped_range shaped
  have params : (pl.program.func f).params.size = 2 := by
    have := congrArg List.length shaped.params
    simpa using this
  have fair : FairStack pl.program l (stackChoice (fun _ => 0) base f (some base)) := stackChoice_fair (fun h => nomatch h) fun b h => by cases h; omega
  have fits : (base % 8 == 0 && m.stackLow ≤ base && base + pl.program.stackSize f ≤ base && base ≤ m.stackHigh) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    have := shaped.stack
    omega
  cases entered : Virtual.enter (pl.program.func f) #[x, 1] with
  | error why =>
    refine .inl ⟨0, v, _, why, .refl, fair, (step _).trans ?_⟩
    unfold enterAligned
    rw [ite_eq_left hf, ite_eq_right (by rw [params]; show ¬2 < 2; decide), stackChoice_at]
    dsimp only
    rw [ite_eq_left fits, entered]
  | ok vr =>
    refine .inr ⟨vr, .step fair ((step _).trans ?_) .refl, two_params shaped.params entered⟩
    unfold enterAligned
    rw [ite_eq_left hf, ite_eq_right (by rw [params]; show ¬2 < 2; decide), stackChoice_at]
    dsimp only
    rw [ite_eq_left fits, entered]
    dsimp only
    rw [shaped.stack]
    rfl

theorem count_returns (h : pc < (pl.program.func g).insts.size) (rc : isRcCall pl.program.rc (pl.program.func g).insts[pc] = true) {x : Word} {v : State Virtual} {start : Array Inst} {back : UInt32}
    (shaped : Shaped pl.program f start back) (step : ∀ c, (meaning 8 pl.program l).step c v = enterAligned 8 pl.program c m f base (⟨g, pc, base, top, vr⟩ :: vs) #[x, 1])
    (align : base % 8 = 0) (lo : m.stackLow ≤ base) (hi : base ≤ m.stackHigh) {Q : Memory → Prop}
    (runs : ∀ vf : Virtual, vf.read ⟨0⟩ = .ok (.word x) → vf.read ⟨1⟩ = .ok (.word 1) → Runs pl l f base base (⟨g, pc, base, top, vr⟩ :: vs) m 0 vf (AtReturn pl f Q)) :
    (meaning 8 pl.program l).Undefined (FairStack pl.program l) v ∨
      ∃ n m', (meaning 8 pl.program l).Quiet (FairStack pl.program l) (n + 1) v ⟨m', ⟨⟨g, pc + 1, base, top, vr⟩, vs⟩⟩ ∧ Q m' := by
  rcases count_enters (l := l) shaped step align lo hi with u | ⟨vf, first, r0, r1⟩
  · exact .inl u
  rcases runs vf r0 r1 with u | ⟨n, m', pc', vf', q, is, holds⟩
  · exact .inl (first.undefined u)
  obtain ⟨h', is⟩ := inst_of is
  have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
  have noDst := (rc_facts rc).2.1
  refine .inr ⟨1 + n, m', (first.trans q).trans (fixed_step fun c => (means_leave (value := none) h' (by rw [is]; rfl)).trans ?_), holds⟩
  unfold leaveFrame
  dsimp only
  rw [inst, noDst]
  unfold Memory.closeFrame
  rw [shaped.stack]
  rfl

theorem counts_shaped (counts : pl.program.countsAsUsual = true) (hg : g.toNat < pl.program.funcs.size) (h : pc < (pl.program.func g).insts.size) {stubs : RtStubs} (some' : pl.program.rc = some stubs)
    {kind : UInt8} (is : rcThunkKind (some stubs) (pl.program.func g).insts[pc] = some kind) :
    (kind = 0 → Shaped pl.program stubs.inc (incFunction stubs.mtBss) 0 ∧ (pl.program.func stubs.inc).insts.size = 15) ∧
      (kind = 1 → Shaped pl.program stubs.dec (decFunctionStart stubs.mtBss) 1) := by
  have calls : pl.program.funcs.any (·.insts.any (rcThunkKind pl.program.rc · == some kind)) = true := by
    rw [Array.any_eq_true]
    refine ⟨g.toNat, hg, ?_⟩
    have e : pl.program.func g = pl.program.funcs[g.toNat] := by unfold Program.func arrGetD; rw [dite_eq_left hg]
    rw [← e, Array.any_eq_true]
    exact ⟨pc, h, by rw [some', is]; exact beq_self_eq_true _⟩
  unfold Program.countsAsUsual at counts
  dsimp only at counts
  split at counts
  · rename_i none'; rw [none'] at some'; cases some'
  · rename_i stubs' some''
    cases some''.symm.trans some'
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at counts
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases counts.1 with no | yes
      · rw [calls] at no; cases no
      · exact ⟨opens_shaped yes.1, eq_of_beq yes.2⟩
    · rintro rfl
      rcases counts.2 with no | yes
      · rw [calls] at no; cases no
      · exact opens_shaped yes

theorem countcall_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {dst : VReg} {cls : RegClass} {start : UInt32} {len : UInt8} (is : (pl.program.func g).insts[pc] = .call dst cls f start len)
    (rc : isRcCall pl.program.rc (pl.program.func g).insts[pc] = true) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  obtain ⟨⟨stubs, some'⟩, _, _⟩ := rc_facts rc
  have rc' := rc
  rw [some', is] at rc'
  obtain ⟨rfl, kind, target⟩ := rc_shape rc'
  have ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] =
      (readArgs vr.read (pl.program.func g).callArgs start.toNat 1 #[]).bind fun xs =>
        (if cls != RegClass.vec && (arrGetD xs 0 0 &&& 1) != 0 then Except.error Stuck.taggedPointer else Except.ok (xs.push 1)).bind fun ys => .ok (.enter f (unpackCtorArgs pl.program.rc f ys)) := by
    rw [is] at rc ⊢
    show (readArgs _ _ _ _ _ >>= _) = _
    unfold rcCallArgs
    simp only [rc]
    rfl
  cases read : readArgs vr.read (pl.program.func g).callArgs start.toNat 1 #[] with
  | error why => exact undefined_progress (why := why) (means_error h (by rw [ev, read]; rfl))
  | ok xs =>
  obtain ⟨size, _, at_⟩ := here.arguments h (start := start) (len := 1) (fun v mem => by rw [is]; exact mem) read
  have size : xs.size = 1 := size
  obtain ⟨x, rfl⟩ : ∃ x, xs = #[x] := by
    match xs, size with
    | ⟨[x]⟩, _ => exact ⟨x, rfl⟩
  have at0 : At s.reg s.memory s.sp.toNat (locOf (pl.alloc g) (arrGetD (pl.program.func g).callArgs start.toNat (VReg.none, .gpr)).1) x := at_ 0 (by show 0 < 1; decide)
  rw [read] at ev
  by_cases bad : (cls != RegClass.vec) = true ∧ ((x &&& 1) != 0) = true
  · refine undefined_progress (why := .taggedPointer) (means_error h ?_)
    rw [ev]
    show (if cls != RegClass.vec && (x &&& 1) != 0 then _ else _ : Eval _).bind _ = _
    rw [bad.1, bad.2]
    rfl
  have ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok (.enter f #[x, 1]) := by
    rw [ev]
    show (if cls != RegClass.vec && (x &&& 1) != 0 then _ else _ : Eval _).bind _ = _
    rw [ite_eq_right (by rw [Bool.and_eq_true]; exact bad)]
    show Except.ok (Action.enter f (unpackCtorArgs pl.program.rc f #[x, 1])) = _
    unfold unpackCtorArgs
    rw [some']
    rfl
  cases full : lockedCountFull pl.program m (pl.program.func g).insts[pc] #[x, 1] with
  | true =>
    refine undefined_progress (why := .badOperand) ?_
    show meaningStep 8 pl.program _ ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
    unfold meaningStep
    dsimp only
    rw [dite_eq_left h, ev]
    dsimp only
    rw [full]
    rfl
  | false =>
  have step (c : Choice) := means_enter (l := l) (top := top) (vs := vs) (c := c) h ev full
  have framed := here.framed
  have low_ := framed.low
  have high := framed.high
  have room := framed.room
  have mlow := here.matched.low
  have mhigh := here.matched.high
  have shapes := counts_shaped set.counts here.regs.inRange h some' (by rw [is]; exact kind)
  let dec : Bool := f == stubs.dec
  have decis : (dec = true → f = stubs.dec) ∧ (dec = false → f = stubs.inc ∧ (f == stubs.dec) = false) :=
    ⟨eq_of_beq, fun no => ⟨target.resolve_right fun e => absurd ((beq_iff_eq.mpr e).symm.trans no) (by decide), no⟩⟩
  have small : dec = false → x ≠ 0 → x &&& 1 = 0 → ∀ w, m.load (flagOf pl.program stubs.mtBss) 8 = some w → w ≠ 0 → m.load x 4 ≠ some 0xffffffff := by
    intro no nz even w flag wz four
    unfold lockedCountFull at full
    rw [some', is, kind, (decis.2 no).2] at full
    change (x != 0 && x &&& 1 == 0 && m.load x 4 == some 0xffffffff && (m.load (flagOf pl.program stubs.mtBss) 8).any (· != 0)) = false at full
    rw [four, flag, even] at full
    simp [nz, wz] at full
  have counted : (dec = true ∧ Slow pl.program stubs.mtBss m x ∧ x &&& 1 = 0) ∨ (meaning 8 pl.program l).Undefined (FairStack pl.program l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ ∨
      ∃ n m', (meaning 8 pl.program l).Quiet (FairStack pl.program l) (n + 1) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ ⟨m', ⟨⟨g, pc + 1, base, top, vr⟩, vs⟩⟩ ∧ Counted pl.program stubs.mtBss dec m m' x := by
    cases d : dec with
    | true =>
      have shaped := shapes.2 (by rw [show (f == stubs.dec) = true from d]; rfl)
      rw [← decis.1 d] at shaped
      by_cases slow : Slow pl.program stubs.mtBss m x ∧ x &&& 1 = 0
      · exact .inl ⟨rfl, slow⟩
      · exact .inr (count_returns h rc shaped step framed.align.1 (by omega) (by omega) fun vf r0 r1 => (dec_runs shaped r0 r1).resolve_left slow)
    | false =>
      obtain ⟨shaped, fifteen⟩ := shapes.1 (by rw [(decis.2 d).2]; rfl)
      rw [← (decis.2 d).1] at shaped fifteen
      exact .inr (count_returns h rc shaped step framed.align.1 (by omega) (by omega) fun vf r0 r1 => inc_runs shaped fifteen r0 r1)
  have kindDec : ((if f == stubs.dec then (1 : UInt8) else 0) == 1) = dec := by
    show _ = (f == stubs.dec)
    cases f == stubs.dec <;> rfl
  obtain ⟨t, r, at', ops, go, up, moved, regs, tr, r4, block, tat, site⟩ : ∃ t r at' ops, (machine pl.program code words l).Goes s t ∧ Upcoming code l t [.callRc (cls == .vec) dec r] ∧ Moved s t ∧
      (∀ y, y ≠ 0 → t.reg y = s.reg y) ∧ t.reg r = x ∧ r ≠ 4 ∧ t.place.block = .site g pc ∧ t.place.at_ = at' ∧ code.site g pc = some (ops, pc + 1) := by
    have start_ : s.place.block = .site g pc := by rw [place]
    have site := set.ours.site g pc
    unfold siteOps at site
    rw [here.inst h, is] at site
    dsimp only at site
    rw [some', kind] at site
    dsimp only at site
    rw [kindDec] at site
    have up := Upcoming.start (l := l) (code := code) place
    have opsOf {ops : List Op} {n : Nat} (e : code.site g pc = some (ops, n)) : code.ops l.main (.site g pc) = ops := by
      show ((code.site g pc).map (·.1)).getD [] = ops
      rw [e]
      rfl
    cases loc : locOf (pl.alloc g) (arrGetD (pl.program.func g).callArgs start.toNat (VReg.none, .gpr)).1 with
    | reg r =>
      rw [loc] at site at0
      rw [opsOf site] at up
      exact ⟨s, r, _, _, .refl, up, .refl s, fun _ _ => rfl, at0.1, at0.2.2.2.1, start_, rfl, site⟩
    | spill off =>
      rw [loc] at site at0
      rw [opsOf site] at up
      obtain ⟨sps, _⟩ := here.dead set
      obtain ⟨t, go, up1, moved, _, regs⟩ := (do_fetch (pl := pl) (words := words) (full := False) (d := gprScratchA) (loc := .spill off) (by decide) (by decide) here.matched.right (by omega) at0 up).goes'
      exact ⟨t, gprScratchA, _, _, go, up1, moved, fun y ne => (regs y).trans (ite_eq_right (Ne.symm ne)), (regs gprScratchA).trans (ite_eq_left rfl), by decide, moved.block.trans start_, rfl, site⟩
  have here' := here.rax (t := t) regs moved.vec moved.mask moved.memory
  have next : Upcoming code l t.on [] := up.next rfl
  have exec : t.exec pl.program words (.callRc (cls == .vec) dec r) = if (cls == .vec) && (x &&& 1 != 0) then .next t.on else t.on.push (words.word ⟨.site g pc, at' + 1⟩) fun s => .next (s.go (.rc dec r) 0) := by
    rw [← block, ← tat, ← tr]
    rfl
  rcases counted with ⟨isDec, slow, even⟩ | u | ⟨n, m', quiet, count⟩
  · rw [ite_eq_right (by rw [even]; simp)] at exec
    have big := frameRoom_most pl.program f
    have here'' : Here pl ct K code words l m g pc base top vr vs t.on _ e frames low := here'.rax (t := t.on) (fun _ _ => rfl) rfl rfl rfl
    rcases thunk_push set here'' (at' + 1) (.rc dec r) with ⟨stop, no⟩ | ⟨u, goes, th⟩
    · obtain ⟨c, fair, ⟨why, e⟩ | e⟩ := overflow_choice (pl := pl) (l := l) (f := f) (m := m) (top := base) (vs := ⟨g, pc, base, top, vr⟩ :: vs) (args := #[x, 1]) (by omega)
      · exact .undefined ⟨0, _, _, _, .refl, fair, (step _).trans e⟩
      · exact .stops ⟨t, go, fun c => (up.step c).trans (exec.trans stop)⟩ .refl fair ((step _).trans e) rfl
    · have ux : u.reg r = x := (th.regs r r4).trans tr
      have walked := walk_slow (words := words) set some' ux th.matched slow
      have shaped := shapes.2 (by rw [show (f == stubs.dec) = true from isDec]; rfl)
      have drop : (code.ops l.main (.site g pc)).drop (at' + 1) = [] := by
        have := next
        unfold Upcoming at this
        rwa [show t.on.place = ⟨t.place.block, t.place.at_ + 1⟩ from rfl, block, tat] at this
      have back := set.distinct (.site g pc) at' (.callRc (cls == .vec) dec r) (by rw [← block, ← tat]; exact up.op) rfl
      have enters := slow_enters (x := x) (r := r) set here'' h some' rc (shaped_range shaped) r4 ux site drop back th
      rw [isDec] at goes exec
      have goAll : (machine pl.program code words l).Goes s (u.go (.rc true r) 5) := go.trans (.step (fun c => (up.step c).trans (by rw [isDec]; exact exec.trans goes)) walked)
      refine enters.progress goAll (fun same => ?_) fun c => ?_
      · have := congrArg (·.place.block) same
        change s.place.block = .rc true r at this
        rw [place] at this
        cases this
      · rw [← decis.1 isDec]
        exact step c
  · exact .undefined u
  · have here'' : Here pl ct K code words l m g pc base top vr vs t.on _ e frames low := here'.rax (t := t.on) (fun _ _ => rfl) rfl rfl rfl
    by_cases tagged : ((cls == .vec) && (x &&& 1 != 0)) = true
    · rw [ite_eq_left tagged] at exec
      have odd : x &&& 1 ≠ 0 := by simpa using (Bool.and_eq_true_iff.mp tagged).2
      have same : m' = m := by
        cases count with
        | skip same _ => exact same
        | free same => exact same
        | plain _ even => exact absurd even odd
        | locked _ _ even => exact absurd even odd
      subst same
      obtain ⟨t', go', rel⟩ := back_at_site (t := t.on) set here'' h rc next block site (fun _ => rfl) rfl rfl here''.matched rfl rfl rfl fun _ _ _ _ => rfl
      exact .forced (goesOn_after go (up.step · |>.trans exec) go') quiet rel
    · have even : x = 0 ∨ x &&& 1 = 0 := by
        refine .inr (Decidable.byContradiction fun odd => ?_)
        by_cases c : cls = .vec
        · exact tagged (by rw [c]; simpa using odd)
        · exact bad ⟨by simpa [bne] using c, by simpa using odd⟩
      rw [ite_eq_right tagged] at exec
      have big := frameRoom_most pl.program f
      rcases thunk_push set here'' (at' + 1) (.rc dec r) with ⟨stop, no⟩ | ⟨u, goes, th⟩
      · obtain ⟨c, fair, ⟨why, e⟩ | e⟩ := overflow_choice (pl := pl) (l := l) (f := f) (m := m) (top := base) (vs := ⟨g, pc, base, top, vr⟩ :: vs) (args := #[x, 1]) (by omega)
        · exact .undefined ⟨0, _, _, _, .refl, fair, (step _).trans e⟩
        · exact .stops ⟨t, go, fun c => (up.step c).trans (exec.trans stop)⟩ .refl fair ((step _).trans e) rfl
      · have ux : u.reg r = x := (th.regs r r4).trans tr
        obtain ⟨w', k, walked, ret, matched, un, frames', lows, highs⟩ := walk (words := words) set some' ux th.matched count even small
        have drop : (code.ops l.main (.site g pc)).drop (at' + 1) = [] := by
          have := next
          unfold Upcoming at this
          rwa [show t.on.place = ⟨t.place.block, t.place.at_ + 1⟩ from rfl, block, tat] at this
        have back := set.distinct (.site g pc) at' (.callRc (cls == .vec) dec r) (by rw [← block, ← tat]; exact up.op) rfl
        obtain ⟨t', go', rel⟩ := thunk_back set here'' h some' rc site drop back th ret matched un frames' lows highs
        refine .forced (goesOn_after go (up.step · |>.trans (exec.trans goes)) ?_) quiet rel
        cases walked with
        | refl => exact go'
        | step e rest => exact ⟨_, e, rest.trans (.step go'.choose_spec.1 go'.choose_spec.2)⟩

end Martel.Semantics
