import Martel.Semantics.Calls.Direct

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

def fetch (d : UInt8) (loc : Loc) : Op := match loc with | .reg r => .mov d r | .spill off => .load d 4 off

theorem do_fetch {s : Mach} {d : UInt8} {loc : Loc} {x : Word} {rest : List Op} {full : Prop} (hd : d.toNat < 16) (four : d ≠ 4) (sound : Sound s.memory) (lo : s.memory.stackLow ≤ s.sp.toNat)
    (at_ : At s.reg s.memory s.sp.toNat loc x) (up : Upcoming code l s (fetch d loc :: rest)) :
    Does pl.program code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp = s.sp ∧ ∀ y, t.reg y = if d = y then x else s.reg y := by
  have cap := sound.high
  cases loc with
  | reg r =>
    refine (do_mov hd up).mono fun t ⟨up', moved, regs⟩ => ?_
    have regs : ∀ y, t.reg y = if d = y then x else s.reg y := fun y => by rw [regs, at_.1]
    exact ⟨up', moved, sp_same regs four, regs⟩
  | spill off =>
    have hi := at_.2
    have place : (s.reg 4 + X86.toU64 (off : Int)).toNat = s.sp.toNat + off := offset_nat (b := s.sp) (by omega)
    refine (do_load (x := x) hd up (Holds.load sound (by rw [place]; exact at_.1) (by omega) (by omega))).mono fun t ⟨up', moved, regs⟩ => ?_
    exact ⟨up', moved, sp_same regs four, regs⟩

section
variable {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem Here.inst (_here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size) :
    arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]

theorem indirect_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {dst target : VReg} {cls : RegClass} {start : UInt32} {len : UInt8} (is : (pl.program.func g).insts[pc] = .indirectCall dst cls target start len) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  have plain : isRcCall pl.program.rc (pl.program.func g).insts[pc] = false := by rw [is]; unfold isRcCall; split <;> simp_all
  cases ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] with
  | error why => exact undefined_progress (means_error h ev)
  | ok action =>
  have ev' := ev
  rw [is] at ev'
  obtain ⟨x, hx, ev'⟩ := bind_ok ev'
  obtain ⟨xs, read, ev'⟩ := bind_ok ev'
  cases found : pl.program.functionAt x with
  | none => rw [found] at ev'; cases ev'
  | some f =>
  rw [found] at ev'
  cases ev'
  have step (c : Choice) := means_enter (l := l) (top := top) (vs := vs) (c := c) h ev (not_full plain)
  by_cases hf : f.toNat < pl.program.funcs.size
  case neg => exact undefined_progress (why := .badFunction) ((step _).trans (by unfold enterAligned; rw [ite_eq_right hf]))
  have call : isCall (pl.program.func g).insts[pc] = true := by rw [is]; rfl
  obtain ⟨size, count, at_⟩ := here.arguments h (start := start) (len := len) (fun v mem => by rw [is]; exact List.mem_cons_of_mem _ mem) read
  have target_ := here.at_ h (by rw [is]; exact List.mem_cons_self) (read_word hx)
  have most : outgoingBytes (argumentsOf (pl.program.func g) start len).length ≤ outgoingBytes (mostArguments pl.program) := by
    rw [count]; exact outgoing_mono (most_arguments here.regs.inRange h (.inr ⟨_, _, _, _, is⟩))
  have site : code.site g pc = some (fetch gprScratchC (locOf (pl.alloc g) target) ::
      argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++ [.callAt gprScratchC] ++
      dropArguments len.toNat ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1, (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).2) := by
    rw [set.ours.site]
    unfold siteOps
    rw [here.inst h, is]
    dsimp only
    cases locOf (pl.alloc g) target <;> rfl
  have ops : code.ops l.main (.site g pc) = fetch gprScratchC (locOf (pl.alloc g) target) :: (argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++ .callAt gprScratchC ::
      (dropArguments (argumentsOf (pl.program.func g) start len).length ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1)) := by
    show ((code.site g pc).map (·.1)).getD [] = _
    rw [site, count]
    simp
  have up := Upcoming.start (l := l) (code := code) place
  rw [ops] at up
  have loud : ∀ a, low = some a → False := fun a ha => by
    have := ((set.hush g (here.calm a ha).1).2 _ (Array.getElem_mem h)).1
    rw [is] at this
    cases this
  have room := frameRoom_most pl.program f
  have start_ : s.place.block = .site g pc := by rw [place]
  obtain ⟨t1, go1, up1, moved1, sp1, regs1⟩ := (do_fetch (pl := pl) (words := words) (full := False) (by decide) (by decide) here.matched.right (by rw [(here.dead set).1]; exact here.framed.low) target_ up).goes'
  have r11 : t1.reg gprScratchC = x := (regs1 _).trans (ite_eq_left rfl)
  have rest := call_site set here h call plain (fun i => arrGetD xs i 0) moved1 sp1 (fun y no => (regs1 y).trans (ite_eq_right (Ne.symm no))) start_ at_ up1 rfl site (fun a ha => (loud a ha).elim) most
    (.entry f) fun t block same => by
      show (match pl.program.functionAt (t.reg 11) with | some f => t.on.push (words.word ⟨t.place.block, t.place.at_ + 1⟩) (fun s => s.enter pl.program f) | none => _) = _
      rw [same, show t1.reg 11 = x from r11, found]
      exact call_exec hf block
  refine (Does.bind (.goes go1 rfl) fun t e => e ▸ rest).progress (fun short => by omega) (fun u ⟨pu, _⟩ same => ?_) step fun u ⟨pu, ⟨t, r⟩, passed, above⟩ => ?_
  · rw [← same, place] at pu; cases pu
  · rw [count, ← size] at passed above
    exact r.enters set pu (fun a ha => (loud a ha).elim) passed above

theorem tail_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {start : UInt32} {len : UInt8} (is : (pl.program.func g).insts[pc] = .tailCall f start len) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  cases ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] with
  | error why => exact undefined_progress (means_error h ev)
  | ok action =>
  have ev' := ev
  rw [is] at ev'
  obtain ⟨xs, read, ev'⟩ := bind_ok ev'
  by_cases big : xs.size > 6
  · simp only [big, ite_true] at ev'; cases ev'
  simp only [big, ite_false] at ev'
  cases ev'
  have step (c : Choice) := means_tail (l := l) (top := top) (vs := vs) (c := c) h ev
  by_cases hf : f.toNat < pl.program.funcs.size
  case neg => exact undefined_progress (why := .badFunction) ((step _).trans (by unfold enterAligned; rw [ite_eq_right hf]))
  obtain ⟨size, count, at_⟩ := here.arguments h (start := start) (len := len) (fun v mem => by rw [is]; exact mem) read
  obtain ⟨sps, dead⟩ := here.dead set
  have sized := set.sized g here.regs.inRange
  have framed := here.framed
  have low_ := framed.low
  have high := framed.high
  have room := framed.room
  have site : code.site g pc = some (argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++ epilogueOps (pl.alloc g) (pl.fp g) ++ [.jump f], pc + 1) := by
    rw [set.ours.site]
    unfold siteOps
    rw [here.inst h, is]
    rfl
  have ops : code.ops l.main (.site g pc) = argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++ (epilogueOps (pl.alloc g) (pl.fp g) ++ [.jump f]) := by
    show ((code.site g pc).map (·.1)).getD [] = _
    rw [site, ← List.append_assoc]
    rfl
  have up := Upcoming.start (l := l) (code := code) place
  rw [ops] at up
  have none' : outgoingBytes (argumentsOf (pl.program.func g) start len).length = 0 := by rw [count, ← size]; unfold outgoingBytes; omega
  obtain ⟨t1, go1, up1, matched1, same1, sp1, _, vec1, mask1, block1, passed, regs1⟩ := (argumentOps_run (p := pl.program) (words := words) (full := False) (m := m) _ (fun i => arrGetD xs i 0) at_ up here.matched (by omega) (by omega)
    (by rw [sps]; exact dead) (by rw [none']; omega)).goes'
  rw [none'] at sp1
  obtain ⟨low1, high1, frames1⟩ := same_stack here.matched matched1
  have bytes1 : ∀ y, s.memory.InStack y → t1.memory.byte y = s.memory.byte y := fun y iny => same1.bytes y iny (by omega)
  have framed1 : Framed pl g t1.memory e base lr := framed.keep sized.data low1 high1 fun y lo hi => bytes1 y ⟨by omega, by omega⟩
  have callee : ∀ y : UInt8, y.toNat ∈ calleeSavedGprs → y ≠ 0 ∧ y ≠ 4 ∧ y ∉ argumentRegisters := by
    intro y hy
    refine ⟨?_, ?_, fun mem => ?_⟩
    · rintro rfl; revert hy; decide
    · rintro rfl; revert hy; decide
    · have : ∀ r ∈ argumentRegisters, r.toNat ∉ calleeSavedGprs := by decide
      exact this y mem hy
  obtain ⟨t2, go2, up2, moved2, sp2, regs2⟩ := (epilogue_runs (p := pl.program) (words := words) (full := False) sized framed1 matched1.right here.regs.kept.saved rfl (by omega) (fun r hr => by
    obtain ⟨a, b, c⟩ := callee r hr
    rw [regs1 r a b c]
    unfold Mach.reg
    rw [here.gpr]) up1).goes'
  have block2 : t2.place.block = .site g pc := by rw [moved2.block, block1, place]
  have leaving : t2.on.leaving pl.program = { t2.on with memory := t2.memory.closeFrame (pl.program.stackSize g) } := by
    unfold Mach.leaving
    rw [show t2.on.place.block = .site g pc from block2]
    rfl
  have jump : t2.exec pl.program words (.jump f) = .next ((t2.on.leaving pl.program).go (.entry f) 0) := by
    show (t2.on.leaving pl.program).enter pl.program f = _
    unfold Mach.enter
    rw [ite_eq_left hf]
  rw [leaving] at jump
  obtain ⟨cb, cl, ch⟩ := close_same t2.memory (pl.program.stackSize g)
  have mem2 := moved2.memory
  have lows := here.lows
  have highs := here.highs
  have goAll := go1.trans (go2.trans (Goes.step (fun c => (up2.step c).trans jump) .refl))
  have stack2 : t2.memory.frames = pushed base (pl.program.stackSize g) frames := by rw [mem2, frames1]; exact here.stack
  have calleeGpr : ∀ r ∈ calleeSavedGprs, vget t2.gpr r = vget lr.entry r := by
    intro r hr
    have lt := calleeSaved_lt hr
    have back : r.toUInt8.toNat = r := by simp; omega
    have := regs2 r.toUInt8 (callee _ (by rw [back]; exact hr)).2.1
    rw [back, ite_eq_left hr] at this
    unfold Mach.reg at this
    rwa [back] at this
  have ch2 : Chain pl ct K code words l (t2.memory.closeFrame (pl.program.stackSize g)) vs e top t2.gpr frames low := by
    refine Chain.entry_congr ?_ calleeGpr
    refine here.chain.moved set lows highs (by rw [cl, mem2]; exact low1) (by rw [ch, mem2]; exact high1) (by omega) fun y iny _ _ => ?_
    rw [cb, mem2]; exact bytes1 y iny
  have six : ∀ i, i < xs.size → i < 6 := fun i hi => by omega
  have entered := entry_enters (f := f) (args := xs) set (s := { t2.on with memory := t2.memory.closeFrame (pl.program.stackSize g) }.go (.entry f) 0) rfl sp2
    (by show Matches _ (t2.memory.closeFrame _); rw [mem2]; exact matched1.close _) framed.align.2 (by show (t2.memory.closeFrame _).stackLow ≤ _; rw [cl, mem2]; omega)
    (by show _ ≤ (t2.memory.closeFrame _).stackHigh; rw [ch, mem2, high1]; exact here.chain.high set.good highs) (by exact close_pushed stack2) ch2
    (fun a ha => ⟨((set.hush g (here.calm a ha).1).2 _ (Array.getElem_mem h)).2 f (by rw [is]; exact List.mem_cons_self), by
      show SameVecs _ _ t2.vec t2.mask; rw [moved2.vec, moved2.mask, vec1, mask1]; exact (here.calm a ha).2⟩)
    (by show (t2.memory.closeFrame _).stackLow = _; rw [cl, mem2]; omega) (by show (t2.memory.closeFrame _).stackHigh = _; rw [ch, mem2]; omega)
    ⟨fun i hi si => ?_, fun i hi si => absurd (six i hi) (by omega)⟩ (by show _ ≤ (t2.memory.closeFrame _).stackHigh; rw [ch, mem2]; omega)
  · refine entered.progress goAll (fun same => ?_) step
    have := congrArg Mach.place same
    rw [place] at this
    cases this
  · show t2.reg _ = _
    have arg : ∀ i, i < 6 → argReg i ≠ 4 ∧ (argReg i).toNat ∉ calleeSavedGprs := by decide
    rw [regs2 _ (arg i si).1, ite_eq_right (arg i si).2]
    exact passed.regs i (by rw [count, ← size]; exact hi) si

theorem finish_forth (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) {pc' pc'' : Nat} {vr' : Virtual} {t : Mach} {value : Option Word}
    (h : pc' < (pl.program.func g).insts.size) (moved : Moved s t) (sp : t.sp = s.sp) (block : t.place.block = .site g pc'')
    (regs : ∀ r : UInt8, r.toNat ∈ calleeSavedGprs → t.reg r = s.reg r) (rax : ∀ x, value = some x → t.reg 0 = x)
    (up : Upcoming code l t (returnOps (pl.program.func g) (pl.alloc g)))
    (ev : eval pl.program m base (pl.program.func g).callArgs vr'.read (pl.program.func g).insts[pc'] = .ok (.leave value)) :
    Forth pl ct K code words l ⟨m, ⟨⟨g, pc', base, top, vr'⟩, vs⟩⟩ t := by
  have sized := set.sized g here.regs.inRange
  have mem := moved.memory
  obtain ⟨t2, go2, up2, moved2, sp2, regs2⟩ := (epilogue_runs (p := pl.program) (words := words) (full := False) sized here.framed here.matched.right here.regs.kept.saved mem
    (by rw [sp]; exact (here.dead set).1) (fun r hr => (regs r hr).trans (by unfold Mach.reg; rw [here.gpr])) up).goes'
  have mem2 : t2.memory = s.memory := moved2.memory.trans mem
  have low_ := here.framed.low
  have room := here.framed.room
  refine .before go2 .refl (returns set here.chain (value := value) (vr := vr') (base := base) up2 ⟨pc'', by rw [moved2.block]; exact block⟩ sp2 (by rw [mem2]; exact here.matched) (by rw [mem2])
    (by rw [mem2]) (by rw [mem2]) (by rw [mem2]; omega) (by rw [mem2]; exact here.stack) (fun r hr => ?_) (fun x hx => ?_)
    (by rw [moved2.vec, moved2.mask, moved.vec, moved.mask]; exact here.calm) here.lows here.highs _ fun c => means_leave h ev)
  · have back : r.toUInt8.toNat = r := by have := calleeSaved_lt hr; simp; omega
    have := regs2 r.toUInt8 (callee_ne (by rw [back]; exact hr)).1
    rw [back, ite_eq_left hr] at this
    unfold Mach.reg at this
    rwa [back] at this
  · have := regs2 0 (by decide)
    rw [ite_eq_right (by decide)] at this
    exact Eq.trans this (rax x hx)

theorem ret_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {value : Option (VReg × RegClass)} (is : (pl.program.func g).insts[pc] = .ret value) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  have block : s.place.block = .site g pc := by rw [place]
  have up := Upcoming.start (l := l) (code := code) place
  have ops : code.ops l.main (.site g pc) = ((siteOps pl.program.rc (pl.program.func g) (pl.alloc g) pc).map (·.1)).getD [] := by
    show ((code.site g pc).map (·.1)).getD [] = _
    rw [set.ours.site]
  unfold siteOps at ops
  rw [here.inst h, is] at ops
  cases value with
  | none =>
    rw [ops] at up
    exact (finish_forth set here h (.refl s) rfl block (fun _ _ => rfl) (fun _ h => nomatch h) up (value := none) (by rw [is]; rfl)).progress
  | some q =>
    obtain ⟨v, cls⟩ := q
    cases ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] with
    | error why => exact undefined_progress (means_error h ev)
    | ok action =>
    have ev' := ev
    rw [is] at ev'
    obtain ⟨x, hx, ev'⟩ := bind_ok ev'
    cases ev'
    have ops : code.ops l.main (.site g pc) = fetch 0 (locOf (pl.alloc g) v) :: returnOps (pl.program.func g) (pl.alloc g) := by
      rw [ops]
      dsimp only
      cases locOf (pl.alloc g) v <;> rfl
    rw [ops] at up
    obtain ⟨t1, go1, up1, moved1, sp1, regs1⟩ := (do_fetch (pl := pl) (words := words) (full := False) (by decide) (by decide) here.matched.right (by rw [(here.dead set).1]; exact here.framed.low)
      (here.at_ h (by rw [is]; exact List.mem_cons_self) (read_word hx)) up).goes'
    refine (Forth.before go1 .refl (finish_forth set here h moved1 sp1 (moved1.block.trans block) (fun r hr => (regs1 r).trans (ite_eq_right ?_)) (fun y hy => ?_) up1 ev)).progress
    · rintro rfl; revert hr; decide
    · cases hy; exact (regs1 0).trans (ite_eq_left rfl)
end

end Martel.Semantics
