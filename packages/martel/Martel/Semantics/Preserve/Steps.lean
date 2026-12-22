import Martel.Semantics.Preserve.Calls

namespace Martel.Semantics

open Martel.Ir

variable {pl : Placement} {ct : Certificate pl}

def Shape (inst : Inst) : Action → Prop
  | .next | .store .. | .wait (.munmap ..) => falls inst = true ∧ inst.defV.isSome = false
  | .write d _ | .exchangeAdd _ _ d => falls inst = true ∧ d = inst.defV
  | .goto t => inst.isBranch = true ∧ inst.branchTargetD = t ∧ inst.defV.isSome = false
  | .enter .. => isCall inst = true
  | .wait _ => falls inst = true ∧ inst.dstV = inst.defV
  | .tail .. | .leave _ | .halt _ => True

def Always {α : Type} (P : α → Prop) (e : Eval α) : Prop := ∀ x, e = .ok x → P x

theorem Always.pure {α : Type} {P : α → Prop} {x : α} (h : P x) : Always P (Pure.pure x) := by
  intro y e
  cases e
  exact h

theorem Always.throw {α : Type} {P : α → Prop} {e : Stuck} : Always P (MonadExcept.throw e) := by
  intro y e
  cases e

theorem Always.bind {α β : Type} {P : β → Prop} {a : Eval α} {f : α → Eval β} (h : ∀ x, Always P (f x)) : Always P (a >>= f) := by
  intro y e
  cases a with
  | error _ => cases e
  | ok x => exact h x y e

theorem Always.branch {taken : Bool} {target : UInt32} {inst : Inst} (b : inst.isBranch = true) (t : inst.branchTargetD = target)
    (f : falls inst = true) (d : inst.defV.isSome = false) : Shape inst (Semantics.branch taken target) := by
  cases taken
  · exact ⟨f, d⟩
  · exact ⟨b, t, d⟩

theorem eval_shape (p : Program) (m : Memory) (base : Nat) (args : CallArgs) (read : ReadReg) (inst : Inst) :
    Always (Shape inst) (eval p m base args read inst) := by
  cases inst
  case ret v => cases v <;> repeat' first | exact Always.pure trivial | refine Always.bind fun _ => ?_
  all_goals unfold eval; dsimp only
  all_goals repeat' first
    | exact Always.throw
    | exact Always.pure ⟨rfl, rfl⟩
    | exact Always.pure ⟨rfl, rfl, rfl⟩
    | exact Always.pure trivial
    | exact Always.pure rfl
    | exact Always.pure (Always.branch rfl rfl rfl rfl)
    | refine Always.bind fun _ => ?_
    | split

theorem jump_regs (junk : Junk) {f : FnId} {pc to : Nat} {vr : Virtual} {lr : Located} (h : pc < (pl.program.func f).insts.size)
    (jumps : (pl.program.func f).insts[pc].isBranch = true) (quiet : (pl.program.func f).insts[pc].defV.isSome = false)
    (label : arrGetD (pl.program.func f).insts to .fence = .label (pl.program.func f).insts[pc].branchTargetD)
    (now : Regs pl ct f pc vr lr) : Regs pl ct f to vr (pl.clobber junk f (pl.program.func f).insts[pc] lr) := by
  have good := ct.good f now.inRange
  obtain ⟨clean, _, _⟩ := flow good h now.clean
  have e := (released_free clean).1
  rw [quiet] at e
  simp only [Bool.false_eq_true, ite_false] at e
  rw [e] at clean
  obtain ⟨clean, grows⟩ := control_jumps jumps clean
  unfold arrGetD at label
  split at label
  · rename_i lt
    rw [good.label to lt _ label] at clean grows
    exact ⟨now.inRange, clean, finish_agrees junk h now quiet grows, clobber_kept junk now.kept⟩
  · cases label

theorem next_follows (junk : Junk) {m : Memory} {f : FnId} {pc base top : Nat} {vr lr vs ls} (h : pc < (pl.program.func f).insts.size)
    (next : falls (pl.program.func f).insts[pc] = true) (quiet : (pl.program.func f).insts[pc].defV.isSome = false)
    (now : Regs pl ct f pc vr lr) (sus : Suspended pl ct lr.entry vs ls) :
    Follows pl ct (.next ⟨m, ⟨⟨f, pc + 1, base, top, vr⟩, vs⟩⟩)
      (.next ⟨m, ⟨⟨f, pc + 1, base, top, pl.clobber junk f (pl.program.func f).insts[pc] lr⟩, ls⟩⟩) :=
  .next (.mk (after_regs junk h next now quiet) (by rw [clobber_entry]; exact sus))

theorem write_cases (junk : Junk) {f : FnId} {pc : Nat} {vr lr} (value : Option Val)
    (h : pc < (pl.program.func f).insts.size) (next : falls (pl.program.func f).insts[pc] = true) {d : VReg}
    (same : d = (pl.program.func f).insts[pc].defV) (now : Regs pl ct f pc vr lr) :
    (∃ e, (virtualFiles pl.program).write junk f ((virtualFiles pl.program).finish junk f (pl.program.func f).insts[pc] vr) d value = .error e) ∨
      ∃ vr' lr', (virtualFiles pl.program).write junk f ((virtualFiles pl.program).finish junk f (pl.program.func f).insts[pc] vr) d value = .ok vr' ∧
        (locatedFiles pl).write junk f ((locatedFiles pl).finish junk f (pl.program.func f).insts[pc] lr) d value = .ok lr' ∧
        Regs pl ct f (pc + 1) vr' lr' ∧ lr'.entry = lr.entry := by
  subst same
  generalize hw : (virtualFiles pl.program).write _ _ _ _ _ = ev
  cases ev with
  | error e => exact .inl ⟨e, rfl⟩
  | ok vr' =>
    obtain ⟨lr', hl, rest⟩ := write_regs junk junk h next now hw
    exact .inr ⟨vr', lr', rfl, hl, rest⟩

theorem perform_follows (c : Choice) (m : Memory) {f : FnId} {pc base top : Nat} {vr lr vs ls} (action : Action)
    (h : pc < (pl.program.func f).insts.size) (shape : Shape (pl.program.func f).insts[pc] action) (now : Regs pl ct f pc vr lr)
    (sus : Suspended pl ct lr.entry vs ls) :
    Follows pl ct (perform pl.program (virtualFiles pl.program) c m f (pl.program.func f).insts[pc] pc base top vr vs action)
      (perform pl.program (locatedFiles pl) c m f (pl.program.func f).insts[pc] pc base top lr ls action) := by
  unfold perform
  cases action with
  | next => exact next_follows c.junk h shape.1 shape.2 now sus
  | write d value =>
    dsimp only
    rcases write_cases c.junk (some value) h shape.1 shape.2 now with ⟨e, hv⟩ | ⟨vr', lr', hv, hl, regs, he⟩
    · rw [hv]; exact .stuck
    · rw [hv, hl]; exact .next (.mk regs (he ▸ sus))
  | store a n w =>
    dsimp only
    split
    · exact next_follows c.junk h shape.1 shape.2 now sus
    · exact .stuck
  | exchangeAdd a w d =>
    dsimp only
    split
    · exact .stuck
    · split
      · exact .stuck
      · rename_i old _ _ _ _
        rcases write_cases c.junk (some (.word old)) h shape.1 shape.2 now with ⟨e, hv⟩ | ⟨vr', lr', hv, hl, regs, he⟩
        · rw [hv]; exact .stuck
        · rw [hv, hl]; exact .next (.mk regs (he ▸ sus))
  | goto target =>
    dsimp only
    split
    · rename_i id label
      split
      · rename_i same
        rw [beq_iff_eq] at same
        have label := label.trans (congrArg Inst.label (same.trans shape.2.1.symm))
        exact .next (.mk (jump_regs c.junk h shape.1 shape.2.2 label now) (by
          rw [show ((locatedFiles pl).finish c.junk f (pl.program.func f).insts[pc] lr).entry = lr.entry from clobber_entry ..]
          exact sus))
      · exact .stuck
    · exact .stuck
  | enter callee args => exact call_follows c m callee args h shape now sus
  | tail callee args => exact tail_follows c _ callee args now sus
  | leave value => exact leave_follows c m value now sus
  | wait request => cases request <;> exact .wait (.mk h shape.1 shape.2 now sus)
  | halt outcome => exact .halt

theorem step_follows (c : Choice) {s : State Virtual} {t : State Located} (sim : Similar pl ct s t) :
    Follows pl ct (step pl.program (virtualFiles pl.program) c s) (step pl.program (locatedFiles pl) c t) := by
  obtain ⟨now, sus⟩ := sim
  rename_i m f pc base top vr lr vs ls
  unfold step
  dsimp only
  split
  · rename_i h
    obtain ⟨_, _, owned⟩ := flow (ct.good f now.inRange) h now.clean
    have same := eval_refines (rv := (virtualFiles pl.program).read f vr) (rl := (locatedFiles pl).read f lr) pl.program m base
      (pl.program.func f).callArgs (pl.program.func f).insts[pc] (by
        intro v hv x hx
        refine now.agrees v x (owned v hv) ?_
        have hx : Virtual.read vr v = .ok x := hx
        unfold Virtual.read at hx
        split at hx
        · rename_i e
          rw [e]
          exact congrArg some (Except.ok.inj hx)
        · cases hx)
    cases hv : eval pl.program m base (pl.program.func f).callArgs ((virtualFiles pl.program).read f vr) (pl.program.func f).insts[pc] with
    | error e => exact .stuck
    | ok action =>
      rw [same action hv]
      exact perform_follows c m action h (eval_shape _ _ _ _ _ _ action hv) now sus
  · exact .stuck

theorem resume_follows (c : Choice) {request : Request} (reply : Reply) {s : State Virtual} {t : State Located} (sim : Waiting pl ct request s t) :
    Follows pl ct (resume pl.program (virtualFiles pl.program) c s request reply) (resume pl.program (locatedFiles pl) c t request reply) := by
  obtain ⟨h, next, shape, now, sus⟩ := sim
  rename_i m f pc base top vr lr vs ls
  have inst : arrGetD (pl.program.func f).insts pc .fence = (pl.program.func f).insts[pc] := by simp [arrGetD, h]
  unfold resume
  dsimp only
  rw [inst]
  cases request with
  | syscall n args =>
    cases reply with
    | returned value effects =>
      dsimp only
      split
      · unfold writeBack
        dsimp only
        rcases write_cases c.junk _ h next shape now with ⟨e, hv⟩ | ⟨vr', lr', hv, hl, regs, he⟩
        · rw [hv]; exact .stuck
        · rw [hv, hl]; exact .next (.mk regs (he ▸ sus))
      · exact .impossible
    | gone => exact .halt
    | mapped | refused => exact .impossible
  | mmap bytes =>
    cases reply with
    | mapped a =>
      dsimp only
      split
      · unfold writeBack
        dsimp only
        rcases write_cases c.junk _ h next shape now with ⟨e, hv⟩ | ⟨vr', lr', hv, hl, regs, he⟩
        · rw [hv]; exact .stuck
        · rw [hv, hl]; exact .next (.mk regs (he ▸ sus))
      · exact .impossible
    | refused => exact .halt
    | returned | gone => exact .impossible
  | munmap a bytes =>
    cases reply with
    | returned value effects =>
      cases effects with
      | nil => exact next_follows c.junk h next shape now sus
      | cons => exact .impossible
    | mapped | refused | gone => exact .impossible

theorem launch_follows (c : Choice) (l : Launch) :
    Follows pl ct (launch pl.program (virtualFiles pl.program) c l) (launch pl.program (locatedFiles pl) c l) :=
  enterFrame_follows c l.memory l.main l.stackTop l.args c.junk.gpr .nil

end Martel.Semantics
