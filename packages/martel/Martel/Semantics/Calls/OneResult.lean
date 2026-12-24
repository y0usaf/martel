import Martel.Semantics.Calls.Turns
import Martel.Semantics.Calls.Statement

namespace Martel.Semantics

open Martel.Ir

theorem SameEvent.symm {a b : Event} (h : SameEvent a b) : SameEvent b a :=
  ⟨h.request.symm, h.reply.symm, fun x n => (h.memory x n).symm⟩

theorem SameEvent.trans {a b c : Event} (h : SameEvent a b) (k : SameEvent b c) : SameEvent a c :=
  ⟨h.request.trans k.request, h.reply.trans k.reply, fun x n => (h.memory x n).trans (k.memory x n)⟩

theorem SameEvents.symm : ∀ {a b : List Event}, SameEvents a b → SameEvents b a
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨h.1.symm, SameEvents.symm h.2⟩

theorem SameEvents.trans : ∀ {a b c : List Event}, SameEvents a b → SameEvents b c → SameEvents a c
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h, k => ⟨h.1.trans k.1, SameEvents.trans h.2 k.2⟩

theorem SameEvents.at_ : ∀ {a b : List Event}, SameEvents a b → ∀ (i : Nat) (e : Event), b[i]? = some e → ∃ d, a[i]? = some d ∧ SameEvent d e
  | [], [], _, _, _, at_ => nomatch at_
  | _ :: _, _ :: _, h, 0, _, rfl => ⟨_, rfl, h.1⟩
  | _ :: _, _ :: _, h, i + 1, e, at_ => SameEvents.at_ h.2 i e at_

def Behaviour.Same : Behaviour → Behaviour → Prop
  | .stops as a, .stops bs b => SameEvents as bs ∧ a = b
  | .runs as, .runs bs =>
    (∀ n, ∃ k, SameEvents (eventsBefore as n) (eventsBefore bs k)) ∧
      ∀ k, ∃ n, SameEvents (eventsBefore as n) (eventsBefore bs k)
  | _, _ => False

theorem stops_answers {events : List Event} {outcome : Outcome} {answer : Nat → Reply}
    (h : ∀ (i : Nat) (e : Event), events[i]? = some e → e.reply = answer i) : (Behaviour.stops events outcome).Answers answer := by
  rintro before ⟨rest, rfl⟩ i e at_
  refine h i e ?_
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1, at_]

theorem Behaviour.Shows.answers {b m : Behaviour} {answer : Nat → Reply} (h : b.Shows m) (a : b.Answers answer) : m.Answers answer := by
  cases b with
  | stops events outcome =>
    cases m with
    | runs _ => exact h.elim
    | stops shown last =>
      refine stops_answers fun i e at_ => ?_
      obtain ⟨d, there, same⟩ := h.1.at_ i e at_
      exact same.reply.symm.trans (a events ⟨[], (List.append_nil _).symm⟩ i d there)
  | runs events =>
    cases m with
    | stops _ _ => exact h.elim
    | runs shown =>
      rintro before ⟨k, rfl⟩ i e at_
      obtain ⟨n, same⟩ := h.2 k
      obtain ⟨d, there, same⟩ := same.at_ i e at_
      exact same.reply.symm.trans (a _ ⟨n, rfl⟩ i d there)

theorem Behaviour.Reaches.answers {b : Behaviour} {before : List Event} {outcome : Outcome} {answer : Nat → Reply} (h : b.Reaches before)
    (a : b.Answers answer) : (Behaviour.stops before outcome).Answers answer := by
  obtain ⟨shown, starts, same⟩ := h
  refine stops_answers fun i e at_ => ?_
  obtain ⟨d, there, same⟩ := same.at_ i e at_
  exact same.reply.symm.trans (a shown starts i d there)

theorem Behaviour.Shows.same {b m m' : Behaviour} (h : b.Shows m) (k : m.Same m') : b.Shows m' := by
  cases b <;> cases m <;> cases m' <;> first | exact h.elim | exact k.elim | skip
  · exact ⟨h.1.trans k.1, k.2 ▸ h.2⟩
  · refine ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨j, first'⟩ := h.1 n
      obtain ⟨i, second⟩ := k.1 j
      exact ⟨i, first'.trans second⟩
    · obtain ⟨j, second⟩ := k.2 n
      obtain ⟨i, first'⟩ := h.2 j
      exact ⟨i, first'.trans second⟩

def Behaviour.SameButResult (a b : Behaviour) : Prop :=
  ∃ as bs v w, a = .stops as (.returned v) ∧ b = .stops bs (.returned w) ∧ SameEvents as bs

theorem shown_alike {a b m : Behaviour} (h : a.Shows m) (k : b.Shows m) :
    a.Same b ∨ (∃ events, m = .stops events (.returned none)) ∧ a.SameButResult b := by
  cases a <;> cases m <;> cases b <;> first | exact h.elim | exact k.elim | skip
  · rename_i as x ms z bs y
    have events := h.1.trans k.1.symm
    have hx := h.2
    have hy := k.2
    unfold SameOutcome at hx hy
    split at hx
    · split at hy
      · exact .inr ⟨⟨_, rfl⟩, _, _, _, _, rfl, rfl, events⟩
      · subst hy
        exact .inr ⟨⟨_, rfl⟩, _, _, _, _, rfl, rfl, events⟩
    · subst hx
      split at hy
      · exact .inr ⟨⟨_, rfl⟩, _, _, _, _, rfl, rfl, events⟩
      · exact .inl ⟨events, hy.symm⟩
  · refine .inl ⟨fun n => ?_, fun n => ?_⟩
    · obtain ⟨j, first'⟩ := h.1 n
      obtain ⟨i, second⟩ := k.2 j
      exact ⟨i, first'.trans second.symm⟩
    · obtain ⟨j, second⟩ := k.1 n
      obtain ⟨i, first'⟩ := h.2 j
      exact ⟨i, first'.trans second.symm⟩

def Defined (runs : Behaviour → Prop) (answer : Nat → Reply) : Prop :=
  ∀ before why, runs (.stops before (.stuck why)) → ¬ (Behaviour.stops before (.stuck why)).Answers answer

def OneMeaning (runs : Behaviour → Prop) (answer : Nat → Reply) : Prop :=
  Defined runs answer ∧ ∀ m m', runs m → runs m' → m.Answers answer → m'.Answers answer → m.Same m'

theorem shown_defined {align : Nat} {compile : Program → Option Code} {p : Program} {code : Code} {words : ReturnWords} {l : Launch}
    {b : Behaviour} {answer : Nat → Reply} (rule : CallsPreserved align compile) (supported : Supported p) (good : GoodLaunch l)
    (e : compile p = some code) (distinct : words.Distinct code l.main) (defined : Defined ((meaning align p l).Behaves (FairStack p l)) answer)
    (runs : (machine p code words l).Behaves (fun _ => True) b) (answers : b.Answers answer) :
    ∃ m, (meaning align p l).Behaves (FairStack p l) m ∧ b.Shows m := by
  obtain ⟨code', e', _, all⟩ := rule p supported
  cases e.symm.trans e'
  rcases all words l distinct good b runs with found | ⟨before, why, stuck, reaches⟩
  · exact found
  · exact absurd (reaches.answers answers) (defined before why stuck)

theorem calls_one_result {align : Nat} {one two : Program → Option Code} {p : Program} {a b : Code} {u v : ReturnWords} {l : Launch}
    {x y : Behaviour} {answer : Nat → Reply} (first : CallsPreserved align one) (second : CallsPreserved align two) (supported : Supported p)
    (good : GoodLaunch l) (ea : one p = some a) (eb : two p = some b) (da : u.Distinct a l.main) (db : v.Distinct b l.main)
    (settled : OneMeaning ((meaning align p l).Behaves (FairStack p l)) answer)
    (hx : (machine p a u l).Behaves (fun _ => True) x) (hy : (machine p b v l).Behaves (fun _ => True) y)
    (ax : x.Answers answer) (ay : y.Answers answer) :
    x.Same y ∨ (∃ events, (meaning align p l).Behaves (FairStack p l) (.stops events (.returned none))) ∧ x.SameButResult y := by
  obtain ⟨m, hm, sx⟩ := shown_defined first supported good ea da settled.1 hx ax
  obtain ⟨m', hm', sy⟩ := shown_defined second supported good eb db settled.1 hy ay
  rcases shown_alike sx (sy.same (settled.2 m' m hm' hm (sy.answers ay) (sx.answers ax))) with same | ⟨⟨events, rfl⟩, same⟩
  · exact .inl same
  · exact .inr ⟨⟨events, hm⟩, same⟩

section
variable {align : Nat} {p : Program} {l : Launch}

theorem enterAligned_placed {a b : Choice} (h : Placed a b) (m : Memory) (callee : FnId) (top : Nat) (callers : List (Frame Virtual))
    (args : Array Word) : enterAligned align p a m callee top callers args = enterAligned align p b m callee top callers args := by
  unfold enterAligned
  rw [h.stack, h.stale]

theorem meaningStep_placed {a b : Choice} (h : Placed a b) (s : State Virtual) : meaningStep align p a s = meaningStep align p b s := by
  unfold meaningStep
  dsimp only
  split
  · split
    · split
      · rfl
      · exact enterAligned_placed h ..
    · exact enterAligned_placed h ..
    · rename_i action no_enter no_tail _
      cases action with
      | enter callee args => exact absurd rfl (no_enter callee args)
      | tail callee args => exact absurd rfl (no_tail callee args)
      | _ => rfl
    · rfl
  · rfl

theorem meaning_by_placement (align : Nat) (p : Program) (l : Launch) : ByPlacement (meaning align p l) where
  start h := enterAligned_placed h ..
  step := meaningStep_placed
  resume _ _ _ _ _ := rfl

end

theorem calls_open_only_in_placement {align : Nat} {one two : Program → Option Code} {p : Program} {a b : Code} {u v : ReturnWords} {l : Launch}
    {x y : Behaviour} {answer : Nat → Reply} (first : CallsPreserved align one) (second : CallsPreserved align two) (supported : Supported p)
    (good : GoodLaunch l) (ea : one p = some a) (eb : two p = some b) (da : u.Distinct a l.main) (db : v.Distinct b l.main)
    (defined : Defined ((meaning align p l).Behaves (FairStack p l)) answer)
    (hx : (machine p a u l).Behaves (fun _ => True) x) (hy : (machine p b v l).Behaves (fun _ => True) y)
    (ax : x.Answers answer) (ay : y.Answers answer) :
    ∃ c ts d us, (FairStack p l c ∧ ∀ n, System.Turn.Ok (FairStack p l) (ts n)) ∧ (FairStack p l d ∧ ∀ n, System.Turn.Ok (FairStack p l) (us n)) ∧
      (∃ m, (meaning align p l).Follows c ts m ∧ x.Shows m) ∧ (∃ m, (meaning align p l).Follows d us m ∧ y.Shows m) ∧
      (Placed c d → (∀ n, Placed (ts n).now (us n).now) → x.Same y ∨ x.SameButResult y) := by
  obtain ⟨m, hm, sx⟩ := shown_defined first supported good ea da defined hx ax
  obtain ⟨m', hm', sy⟩ := shown_defined second supported good eb db defined hy ay
  obtain ⟨c, ts, fair, fairs, fm⟩ := System.behaves_iff_follows.mp hm
  obtain ⟨d, us, fair', fairs', fm'⟩ := System.behaves_iff_follows.mp hm'
  refine ⟨c, ts, d, us, ⟨fair, fairs⟩, ⟨fair', fairs'⟩, ⟨m, fm, sx⟩, ⟨m', fm', sy⟩, fun start each => ?_⟩
  cases (meaning_by_placement align p l).settles start each fm fm' (sx.answers ax) (sy.answers ay)
  exact (shown_alike sx sy).imp_right (·.2)

def Reached.Ready {S : Type} (s : S) (site : Prop) : Reached S → Prop
  | .next _ | .halt _ => True
  | .wait _ w => w = s ∧ site
  | .impossible => False

theorem ready_bad (site : Prop) (s : Mach) (o : Option Mach) : (orBadAddress o).Ready s site := by cases o <;> trivial

theorem ready_lower {site : Prop} (s t : Mach) (n : Nat) (k : Mach → Reached Mach) (h : ∀ t, (k t).Ready s site) : (t.lower n k).Ready s site := by
  unfold Mach.lower
  split
  · trivial
  · exact h _

theorem ready_push {site : Prop} (s t : Mach) (w : Word) (k : Mach → Reached Mach) (h : ∀ t, (k t).Ready s site) : (t.push w k).Ready s site := by
  refine ready_lower s t 8 _ fun t => ?_
  split
  · exact h _
  · trivial

theorem ready_enter {site : Prop} (p : Program) (s t : Mach) (f : FnId) : (t.enter p f).Ready s site := by
  unfold Mach.enter
  split <;> trivial

theorem ready_exec {site : Prop} (p : Program) (words : ReturnWords) (s : Mach) (op : Op) : (s.exec p words op).Ready s site := by
  unfold Mach.exec
  dsimp only
  split
  case h_6 => exact ready_push _ _ _ _ fun _ => trivial
  case h_8 => exact ready_lower _ _ _ _ fun _ => trivial
  case h_10 => exact ready_lower _ _ _ _ fun _ => trivial
  case h_11 => exact ready_push _ _ _ _ fun _ => ready_enter ..
  case h_13 => exact ready_enter ..
  all_goals first
    | trivial
    | exact ready_bad ..
    | (split <;> first
        | trivial
        | exact ready_push _ _ _ _ fun _ => ready_enter ..
        | exact ready_push _ _ _ _ fun _ => trivial
        | (split <;> trivial))
    | exact ready_push _ _ _ _ fun _ => trivial

theorem ready_step {p : Program} {code : Code} {words : ReturnWords} {main : FnId} (c : Choice) (s : Mach) :
    (Mach.step p code words main c s).Ready s (∃ f pc, s.place.block = .site f pc) := by
  unfold Mach.step
  split
  · exact ready_exec ..
  · split
    · trivial
    · trivial
    next f pc e =>
      split
      · trivial
      · unfold Mach.body
        dsimp only
        split
        · split
          · trivial
          · split <;> first | trivial | exact ready_bad .. | exact ⟨rfl, _, _, e⟩ | (split <;> trivial)
        · trivial
    · trivial
    · trivial
    · trivial

theorem machine_live {p : Program} {code : Code} {words : ReturnWords} {l : Launch} (c : Choice) :
    (machine p code words l).Live (fun _ => True) := by
  intro s
  have ready : ((machine p code words l).step c s).Ready s (∃ f pc, s.place.block = .site f pc) := ready_step c s
  cases e : (machine p code words l).step c s with
  | next u => exact ⟨⟨c, c, .gone⟩, ⟨trivial, trivial⟩, .inl ⟨none, u, by simp only [System.act, e]⟩⟩
  | halt outcome => exact ⟨⟨c, c, .gone⟩, ⟨trivial, trivial⟩, .inr ⟨none, outcome, by simp only [System.act, e]⟩⟩
  | impossible => rw [e] at ready; exact ready.elim
  | wait request w =>
    rw [e] at ready
    obtain ⟨rfl, f, pc, block⟩ := ready
    cases request with
    | syscall number args =>
      exact ⟨⟨c, c, .gone⟩, ⟨trivial, trivial⟩, .inr ⟨_, .replaced, by simp only [System.act, e]; simp only [machine, Mach.resume, block]; rfl⟩⟩
    | mmap bytes =>
      exact ⟨⟨c, c, .refused⟩, ⟨trivial, trivial⟩, .inr ⟨_, .exhausted .memory, by simp only [System.act, e]; simp only [machine, Mach.resume, block]; rfl⟩⟩
    | munmap address bytes =>
      exact ⟨⟨c, c, .returned 1 []⟩, ⟨trivial, trivial⟩, .inl ⟨_, _, by
        simp only [System.act, e]; simp only [machine, Mach.resume, block]; exact congrArg _ (ite_eq_left rfl)⟩⟩

theorem machine_goes_on {p : Program} {code : Code} {words : ReturnWords} {l : Launch} {c : Choice} {s t : Mach} {events : List Event}
    (start : (machine p code words l).start c = .next s) (steps : (machine p code words l).Steps (fun _ => True) s events t) :
    ∃ b, (machine p code words l).Behaves (fun _ => True) b ∧ b.StartsWith events :=
  System.run_goes_on (machine_live c) trivial start steps

def registerSystem {R : Type} (p : Program) (files : RegFiles R) (l : Launch) : System (State R) where
  start c := (launch p files c l).reached
  step c s := (step p files c s).reached
  resume c s request reply := (resume p files c s request reply).reached
  memory := State.memory

section
variable {R : Type} {p : Program} {files : RegFiles R} {l : Launch}

theorem reached_next {r : Result R} {s : State R} : r.reached = .next s ↔ r = .next s := by cases r <;> simp [Result.reached]

theorem reached_wait {r : Result R} {request : Request} {s : State R} : r.reached = .wait request s ↔ r = .wait request s := by
  cases r <;> simp [Result.reached]

theorem reached_halt {r : Result R} {outcome : Outcome} : r.reached = .halt outcome ↔ r = .halt outcome := by cases r <;> simp [Result.reached]

theorem Step.registers {s t : State R} {event : Option Event} (h : Step p files s event t) :
    (registerSystem p files l).Step (fun _ => True) s event t := by
  cases h with
  | silent e => exact .silent trivial (reached_next.mpr e)
  | event e e' => exact .event (sys := registerSystem p files l) trivial trivial (reached_wait.mpr e) (reached_next.mpr e')

theorem Halts.registers {s : State R} {last : List Event} {outcome : Outcome} (h : Halts p files s last outcome) :
    (registerSystem p files l).Halts (fun _ => True) s last outcome := by
  cases h with
  | silent e => exact .silent trivial (reached_halt.mpr e)
  | event e e' => exact .event (sys := registerSystem p files l) trivial trivial (reached_wait.mpr e) (reached_halt.mpr e')

theorem Steps.registers {s t : State R} {events : List Event} (h : Steps p files s events t) :
    (registerSystem p files l).Steps (fun _ => True) s events t := by
  induction h with
  | refl => exact .refl
  | cons first _ ih => exact .cons first.registers ih

theorem Behaves.registers {b : Behaviour} (h : Behaves p files l b) : (registerSystem p files l).Behaves (fun _ => True) b := by
  cases h with
  | fails e => exact .fails trivial (reached_halt.mpr e)
  | stops e steps halts => exact .stops trivial (reached_next.mpr e) steps.registers halts.registers
  | runs s events e steps => exact .runs s events trivial (reached_next.mpr e) fun n => (steps n).registers

end

theorem enterFrame_placed {R : Type} {p : Program} {a b : Choice} (h : Placed a b) (m : Memory) (callee : FnId) (top : Nat)
    (callers : List (Frame R)) (regs : Eval R) : enterFrame p a m callee top callers regs = enterFrame p b m callee top callers regs := by
  unfold enterFrame
  rw [h.stack, h.stale]

theorem registers_by_placement (p : Program) (l : Launch) : ByPlacement (registerSystem p (virtualFiles p) l) where
  start h := congrArg Result.reached (enterFrame_placed h ..)
  step {a b} h s := by
    show (step p (virtualFiles p) a s).reached = (step p (virtualFiles p) b s).reached
    refine congrArg Result.reached ?_
    unfold step
    dsimp only
    split
    · split
      · rename_i action _
        cases action with
        | enter callee args => exact enterFrame_placed h ..
        | tail callee args => exact enterFrame_placed h ..
        | _ => rfl
      · rfl
    · rfl
  resume _ _ _ _ _ := rfl

def KeepsMeaning (p : Program) (allocations : Allocations) : Prop :=
  ∀ (l : Launch) (b : Behaviour), BehavesAllocated p allocations l b → BehavesVirtually p l b ∨ GetsStuckWithin p l b

theorem allocations_open_only_in_placement {p : Program} {one two : Allocations} {l : Launch} {x y : Behaviour} {answer : Nat → Reply}
    (first : KeepsMeaning p one) (second : KeepsMeaning p two) (defined : Defined (BehavesVirtually p l) answer)
    (hx : BehavesAllocated p one l x) (hy : BehavesAllocated p two l y) (ax : x.Answers answer) (ay : y.Answers answer) :
    ∃ c ts d us, (registerSystem p (virtualFiles p) l).Follows c ts x ∧ (registerSystem p (virtualFiles p) l).Follows d us y ∧
      (Placed c d → (∀ n, Placed (ts n).now (us n).now) → x = y) := by
  have shown {allocations : Allocations} {b : Behaviour} (rule : KeepsMeaning p allocations) (runs : BehavesAllocated p allocations l b)
      (answers : b.Answers answer) : BehavesVirtually p l b := by
    rcases rule l b runs with found | ⟨before, why, stuck, starts⟩
    · exact found
    · exact absurd (stops_answers fun i e at_ => answers before starts i e at_) (defined before why stuck)
  obtain ⟨c, ts, _, _, fx⟩ := System.behaves_iff_follows.mp (shown first hx ax).registers
  obtain ⟨d, us, _, _, fy⟩ := System.behaves_iff_follows.mp (shown second hy ay).registers
  exact ⟨c, ts, d, us, fx, fy, fun start each => (registers_by_placement p l).settles start each fx fy ax ay⟩

theorem helpers_one_result {stubs : RtStubs} {used : UInt64} {one two : List (Nat × List Op)} (first : HelpersEmitted stubs used one)
    (second : HelpersEmitted stubs used two) {before : X86.Asm} (sized : before.rtLabels.size = Emit.rtLabelCount) :
    ∃ a b, emitBlocks one before = .ok () a ∧ emitBlocks two before = .ok () b ∧ a.code.data = b.code.data ∧ a.fixups = b.fixups ∧
      a.base = b.base ∧ a.rtLabels = b.rtLabels := by
  obtain ⟨real, a, e, ea, code, fixups, base, labels⟩ := first before sized
  obtain ⟨real', b, e', eb, code', fixups', base', labels'⟩ := second before sized
  cases e.symm.trans e'
  exact ⟨a, b, ea, eb, code.symm.trans code', fixups.symm.trans fixups', base.symm.trans base', labels.symm.trans labels'⟩

end Martel.Semantics
