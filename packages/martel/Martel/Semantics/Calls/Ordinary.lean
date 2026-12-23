import Martel.Semantics.Calls.Body

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

def Special : Inst → Bool
  | .constI64 .. | .call .. | .indirectCall .. | .tailCall .. | .ret _ => true
  | _ => false

def Plain : Action → Prop
  | .enter .. | .tail .. | .leave _ => False
  | _ => True

theorem Always.plain {taken : Bool} {target : UInt32} : Plain (Semantics.branch taken target) := by cases taken <;> trivial

theorem eval_plain (p : Program) (m : Memory) (base : Nat) (args : CallArgs) (read : ReadReg) (inst : Inst) (h : Special inst = false) :
    Always Plain (eval p m base args read inst) := by
  cases inst
  case constI64 | call | indirectCall | tailCall | ret => cases h
  all_goals unfold eval; dsimp only
  all_goals repeat' first
    | exact Always.throw
    | exact Always.pure trivial
    | exact Always.pure Always.plain
    | refine Always.bind fun _ => ?_
    | split

theorem plain_none {rc : Option RtStubs} {func : IrFunc} {a : Allocation} {pc : Nat} (h : Special (arrGetD func.insts pc .fence) = false) : siteOps rc func a pc = none := by
  unfold siteOps
  cases i : arrGetD func.insts pc .fence <;> rw [i] at h <;> first | rfl | cases h

theorem sameOutcome_refl (o : Outcome) : SameOutcome o o := by
  cases o with
  | returned v => cases v <;> trivial
  | _ => rfl

theorem store_stack {m m' w w' : Memory} {a : Word} {n : Nat} {x : Word} (e : Matches m w) (h : m.store a n x = some m') (e' : Matches m' w') :
    w'.frames = w.frames ∧ w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh := by
  obtain ⟨_, _, _, rfl⟩ := store_some h
  exact ⟨e'.frames.symm.trans e.frames, e'.low.symm.trans e.low, e'.high.symm.trans e.high⟩

theorem still (w : Memory) : Unmoved w w := fun _ _ _ => rfl

section
variable {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem means_perform {action : Action} (h : pc < (pl.program.func g).insts.size) (plain : Plain action)
    (ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok action) (c : Choice) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ =
      (perform pl.program (virtualFiles pl.program) c m g (pl.program.func g).insts[pc] pc base top vr vs action).reached := by
  show meaningStep 8 pl.program c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
  unfold meaningStep
  dsimp only
  rw [dite_eq_left h, ev]
  cases action <;> first | rfl | exact plain.elim

theorem back_error {c : Choice} {inst : Inst} {x : Val} {why : Stuck} (hw : Virtual.write (pl.program.func g) vr inst.dstV (some x) = .error why) :
    (writeBack (virtualFiles pl.program) c m g inst pc base top vr vs (some x)).reached = .halt (.stuck why) := by
  unfold writeBack
  dsimp only
  rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).finish c.junk g inst vr) inst.dstV (some x) = _ from hw]
  rfl

theorem back_next {c : Choice} {inst : Inst} {x : Val} {vr' : Virtual} (hw : Virtual.write (pl.program.func g) vr inst.dstV (some x) = .ok vr') :
    (writeBack (virtualFiles pl.program) c m g inst pc base top vr vs (some x)).reached = .next ⟨m, ⟨⟨g, pc + 1, base, top, vr'⟩, vs⟩⟩ := by
  unfold writeBack
  dsimp only
  rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).finish c.junk g inst vr) inst.dstV (some x) = _ from hw]
  rfl

theorem perform_error {c : Choice} {inst : Inst} {d : VReg} {x : Val} {why : Stuck} (hw : Virtual.write (pl.program.func g) vr d (some x) = .error why) :
    (perform pl.program (virtualFiles pl.program) c m g inst pc base top vr vs (.write d x)).reached = .halt (.stuck why) := by
  unfold perform
  dsimp only
  rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).finish c.junk g inst vr) d (some x) = _ from hw]
  rfl

theorem perform_next {c : Choice} {inst : Inst} {d : VReg} {x : Val} {vr' : Virtual} (hw : Virtual.write (pl.program.func g) vr d (some x) = .ok vr') :
    (perform pl.program (virtualFiles pl.program) c m g inst pc base top vr vs (.write d x)).reached = .next ⟨m, ⟨⟨g, pc + 1, base, top, vr'⟩, vs⟩⟩ := by
  unfold perform
  dsimp only
  rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).finish c.junk g inst vr) d (some x) = _ from hw]
  rfl

theorem resumes (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size) (place : s.place = ⟨.site g pc, 0⟩)
    (novec : isVecClobber (pl.program.func g).insts[pc] = false) {request : Request} (shape : Shape (pl.program.func g).insts[pc] (.wait request)) (c' : Choice) (reply : Reply) :
    Resumed (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ request reply (s.resume pl.program code c' request reply) := by
  have inst := here.inst h
  have fair := plain_fair (l := l) pl.program
  have back {request : Request} {m' w' : Memory} {value : Word} (matched : Matches m' w') (moved : Unmoved s.memory w') (frames' : w'.frames = s.memory.frames)
      (lows : w'.stackLow = s.memory.stackLow) (highs : w'.stackHigh = s.memory.stackHigh) (falls_ : falls (pl.program.func g).insts[pc] = true)
      (same : (pl.program.func g).insts[pc].dstV = (pl.program.func g).insts[pc].defV)
      (means : (meaning 8 pl.program l).resume plainChoice ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ request reply =
        (writeBack (virtualFiles pl.program) plainChoice m' g (pl.program.func g).insts[pc] pc base top vr vs (some (.word value))).reached) :
      Resumed (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ request reply
        (orBadAddress (Mach.writeV pl.program code { s.finish pl.program code c'.junk g (pl.program.func g).insts[pc] with memory := w', place := ⟨.site g (pc + 1), 0⟩ } g
          (pl.program.func g).insts[pc].dstV (.word value))) := by
    cases hw : Virtual.write (pl.program.func g) vr (pl.program.func g).insts[pc].dstV (some (.word value)) with
    | error why =>
      exact .stuck fair (means.trans (back_error hw))
    | ok vr' =>
      obtain ⟨t, done, rel⟩ := here.writes set h falls_ c'.junk novec matched moved frames' lows highs same hw
      rw [done]
      exact .next fair (means.trans (back_next hw)) rel
  have mean (request : Request) : (meaning 8 pl.program l).resume plainChoice ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ request reply =
      (resume pl.program (virtualFiles pl.program) plainChoice ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ request reply).reached := rfl
  unfold resume at mean
  dsimp only at mean
  rw [inst] at mean
  unfold Mach.resume
  rw [place]
  dsimp only
  rw [inst]
  cases request with
  | syscall n args =>
    cases reply with
    | returned value effects =>
      dsimp only
      split
      · rename_i spares
        split
        · rename_i w' applied
          obtain ⟨m', applied', matched, moved, frames', lows, highs⟩ := here.matched.effects effects spares applied
          refine back matched moved frames' lows highs shape.1 shape.2 ((mean _).trans ?_)
          dsimp only
          rw [applied']
        · exact .impossible
      · exact .impossible
    | gone => exact .halt fair (mean _) rfl
    | mapped | refused => exact .impossible
  | mmap bytes =>
    cases reply with
    | mapped a =>
      dsimp only
      split
      · rename_i w' applied
        obtain ⟨m', applied', matched, moved, frames', lows, highs⟩ := here.matched.effect (f := .map a bytes.toNat true) rfl applied
        have applied' : m.map a bytes.toNat true = some m' := applied'
        refine back matched moved frames' lows highs shape.1 shape.2 ((mean _).trans ?_)
        dsimp only
        rw [applied']
      · exact .impossible
    | refused => exact .halt fair (mean _) rfl
    | returned | gone => exact .impossible
  | munmap a bytes =>
    cases reply with
    | returned value effects =>
      cases effects with
      | nil =>
        dsimp only
        split
        · rename_i no
          refine .next fair ((mean _).trans ?_) (here.nexts set h shape.1 shape.2 c'.junk novec here.matched (still _) rfl rfl rfl)
          dsimp only
          rw [ite_eq_right (by simpa using no)]
          rfl
        · rename_i no
          split
          · rename_i apart
            obtain ⟨matched, moved, frames', lows, highs⟩ := here.matched.unmap apart
            refine .next fair ((mean _).trans ?_) (here.nexts set h shape.1 shape.2 c'.junk novec matched moved frames' lows highs)
            dsimp only
            rw [ite_eq_left (by simpa using no)]
            rfl
          · exact .impossible
      | cons => exact .impossible
    | mapped | refused | gone => exact .impossible

theorem label_beq {i : Inst} {t : UInt32} : i = .label t → (i == .label t) = true := by
  rintro rfl
  exact beq_self_eq_true (α := UInt32) t

theorem body_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (place : s.place = ⟨.site g pc, 0⟩)
    (plain : Special (arrGetD (pl.program.func g).insts pc .fence) = false) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  have fair := plain_fair (l := l) pl.program
  by_cases h : pc < (pl.program.func g).insts.size
  case neg =>
    refine undefined_progress (why := .endOfFunction) ?_
    show meaningStep 8 pl.program _ ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
    unfold meaningStep
    dsimp only
    rw [dite_eq_right h]
  cases ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] with
  | error why => exact undefined_progress (means_error h ev)
  | ok action =>
  have site : code.site g pc = none := by rw [set.ours.site]; exact plain_none plain
  rw [here.inst h] at plain
  have easy := eval_plain _ _ _ _ _ _ plain _ ev
  have shape := eval_shape _ _ _ _ _ _ _ ev
  have novec : isVecClobber (pl.program.func g).insts[pc] = false := by
    revert plain ev
    cases (pl.program.func g).insts[pc] <;> intro plain ev <;> first | rfl | (cases plain; done) | (cases ev; done)
  have step (c : Choice) := means_perform (l := l) (top := top) (vs := vs) h easy ev c
  have ev' := here.eval set h ev
  have go (c : Choice) : (machine pl.program code words l).step c s = s.body pl.program code c g pc := by
    rw [mach_step]
    unfold Mach.step
    have none' : (code.ops l.main s.place.block)[s.place.at_]? = none := by
      rw [place]
      show (((code.site g pc).map (·.1)).getD [])[0]? = none
      rw [site]
      rfl
    rw [none', place]
    dsimp only
    rw [site]
  unfold Mach.body at go
  dsimp only at go
  simp only [h, dite_true, ev'] at go
  cases action with
  | enter | tail | leave => exact easy.elim
  | next =>
    refine .free fun c => ?_
    rw [go]
    exact .next fair (step _) (here.nexts set h shape.1 shape.2 c.junk novec here.matched (still _) rfl rfl rfl)
  | halt o =>
    refine .free fun c => ?_
    rw [go]
    exact .halt fair (step _) (sameOutcome_refl o)
  | wait request =>
    refine .free fun c => ?_
    rw [go]
    exact .wait fair (step _) (fun x n => (here.matched.load x n).symm) fun c' reply => resumes set here h place novec shape c' reply
  | write d x =>
    cases hw : Virtual.write (pl.program.func g) vr d (some x) with
    | error why =>
      exact undefined_progress (why := why) ((step _).trans (perform_error hw))
    | ok vr' =>
      refine .free fun c => ?_
      rw [go]
      obtain ⟨t, done, rel⟩ := here.writes set h shape.1 c.junk novec here.matched (still _) rfl rfl rfl shape.2 hw
      show Free _ _ _ _ _ (orBadAddress (Mach.writeV pl.program code { s.finish pl.program code c.junk g (pl.program.func g).insts[pc] with memory := s.memory, place := ⟨.site g (pc + 1), 0⟩ } g d x))
      rw [done]
      exact .next fair ((step _).trans (perform_next hw)) rel
  | store a n x =>
    cases stored : m.store a n x with
    | none =>
      refine undefined_progress (why := .badAddress) ((step _).trans ?_)
      unfold perform
      dsimp only
      rw [stored]
      rfl
    | some m' =>
      obtain ⟨w', put, matched, moved⟩ := here.matched.store stored
      obtain ⟨frames', lows, highs⟩ := store_stack here.matched stored matched
      refine .free fun c => ?_
      rw [go]
      dsimp only
      rw [put]
      refine .next fair ((step _).trans ?_) (here.nexts set h shape.1 shape.2 c.junk novec matched moved frames' lows highs)
      unfold perform
      dsimp only
      rw [stored]
      rfl
  | exchangeAdd a x d =>
    cases loaded : m.load a 8 with
    | none =>
      refine undefined_progress (why := .badAddress) ((step _).trans ?_)
      unfold perform
      dsimp only
      rw [loaded]
      rfl
    | some old =>
    cases stored : m.store a 8 (old + x) with
    | none =>
      refine undefined_progress (why := .badAddress) ((step _).trans ?_)
      unfold perform
      dsimp only
      rw [loaded]
      dsimp only
      rw [stored]
      rfl
    | some m' =>
    have step (c : Choice) : (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ =
        (perform pl.program (virtualFiles pl.program) c m' g (pl.program.func g).insts[pc] pc base top vr vs (.write d (.word old))).reached := by
      rw [step]
      unfold perform
      dsimp only
      rw [loaded]
      dsimp only
      rw [stored]
    cases hw : Virtual.write (pl.program.func g) vr d (some (.word old)) with
    | error why => exact undefined_progress (why := why) ((step _).trans (perform_error hw))
    | ok vr' =>
      obtain ⟨w', put, matched, moved⟩ := here.matched.store stored
      obtain ⟨frames', lows, highs⟩ := store_stack here.matched stored matched
      refine .free fun c => ?_
      rw [go]
      dsimp only
      rw [here.matched.load_whole loaded]
      obtain ⟨t, done, rel⟩ := here.writes set h shape.1 c.junk novec matched moved frames' lows highs shape.2 hw
      show Free _ _ _ _ _ (orBadAddress ((s.memory.put a 8 (old + x)).bind fun memory =>
        Mach.writeV pl.program code { s.finish pl.program code c.junk g (pl.program.func g).insts[pc] with memory, place := ⟨.site g (pc + 1), 0⟩ } g d (.word old)))
      rw [put]
      show Free _ _ _ _ _ (orBadAddress (Mach.writeV pl.program code { s.finish pl.program code c.junk g (pl.program.func g).insts[pc] with memory := w', place := ⟨.site g (pc + 1), 0⟩ } g d (.word old)))
      rw [done]
      exact .next fair ((step _).trans (perform_next hw)) rel
  | goto target =>
    obtain ⟨jumps, same, quiet⟩ := shape
    by_cases label : arrGetD (pl.program.func g).insts (arrGetD (arrGetD pl.program.labels g.toNat #[]) target.toNat (pl.program.func g).insts.size) .fence = .label target
    · refine .free fun c => ?_
      rw [go]
      dsimp only
      rw [ite_eq_left (label_beq label)]
      obtain ⟨junk', st⟩ := here.settle set c.junk novec here.matched (still _) rfl rfl rfl
        ⟨.site g (arrGetD (arrGetD pl.program.labels g.toNat #[]) target.toNat (pl.program.func g).insts.size), 0⟩
      refine .next fair ((step _).trans ?_) (st.rel (jump_regs junk' h jumps quiet (by rw [same]; exact label) here.regs) rfl)
      unfold perform
      dsimp only
      rw [label]
      dsimp only
      rw [ite_eq_left (beq_self_eq_true _)]
      rfl
    · refine undefined_progress (why := .badLabel) ((step _).trans ?_)
      unfold perform
      dsimp only
      split
      · rename_i id is
        rw [ite_eq_right]
        · rfl
        · intro e
          rw [is, eq_of_beq e] at label
          exact label rfl
      · rfl
end

end Martel.Semantics
