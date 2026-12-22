import Martel.Semantics.Preserve.Steps

namespace Martel.Semantics

open Martel.Ir

variable {pl : Placement} {ct : Certificate pl}

def StuckSoon (p : Program) (s : State Virtual) (events : List Event) : Prop :=
  ∃ before why, Halts p (virtualFiles p) s before (.stuck why) ∧ before <+: events

theorem step_simulated {s : State Virtual} {t t' : State Located} {event : Option Event} (sim : Similar pl ct s t)
    (h : Step pl.program (locatedFiles pl) t event t') :
    (∃ s', Step pl.program (virtualFiles pl.program) s event s' ∧ Similar pl ct s' t') ∨ StuckSoon pl.program s event.toList := by
  cases h with
  | @silent c _ _ e =>
    have f := step_follows c sim
    rw [e] at f
    generalize hs : step pl.program (virtualFiles pl.program) c s = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .silent hs, List.nil_prefix⟩
    | next sim' => exact .inl ⟨_, .silent hs, sim'⟩
  | @event c c' _ w _ request reply e e' =>
    have f := step_follows c sim
    rw [e] at f
    generalize hs : step pl.program (virtualFiles pl.program) c s = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .silent hs, List.nil_prefix⟩
    | @wait _ v _ waiting =>
      have memory : v.memory = w.memory := by cases waiting; rfl
      have g := resume_follows c' reply waiting
      rw [e'] at g
      generalize hr : resume pl.program (virtualFiles pl.program) c' v request reply = r at g
      rw [← memory]
      cases g with
      | stuck => exact .inr ⟨_, _, .event hs hr, List.prefix_rfl⟩
      | next sim' => exact .inl ⟨_, .event hs hr, sim'⟩

theorem halt_simulated {s : State Virtual} {t : State Located} {last : List Event} {outcome : Outcome} (sim : Similar pl ct s t)
    (h : Halts pl.program (locatedFiles pl) t last outcome) :
    Halts pl.program (virtualFiles pl.program) s last outcome ∨ StuckSoon pl.program s last := by
  cases h with
  | @silent c _ _ e =>
    have f := step_follows c sim
    rw [e] at f
    generalize hs : step pl.program (virtualFiles pl.program) c s = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .silent hs, List.nil_prefix⟩
    | halt => exact .inl (.silent hs)
  | @event c c' _ w request reply _ e e' =>
    have f := step_follows c sim
    rw [e] at f
    generalize hs : step pl.program (virtualFiles pl.program) c s = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .silent hs, List.nil_prefix⟩
    | @wait _ v _ waiting =>
      have memory : v.memory = w.memory := by cases waiting; rfl
      have g := resume_follows c' reply waiting
      rw [e'] at g
      generalize hr : resume pl.program (virtualFiles pl.program) c' v request reply = r at g
      rw [← memory]
      cases g with
      | stuck => exact .inr ⟨_, _, .event hs hr, List.prefix_rfl⟩
      | halt => exact .inl (.event hs hr)

theorem Steps.snoc {R : Type} {p : Program} {files : RegFiles R} {s t u : State R} {events : List Event} {event : Option Event}
    (h : Steps p files s events t) (last : Step p files t event u) : Steps p files s (events ++ event.toList) u := by
  induction h with
  | refl => simpa using Steps.cons last .refl
  | cons first _ ih => rw [List.append_assoc]; exact .cons first (ih last)

theorem steps_simulated {t t' : State Located} {events : List Event} (h : Steps pl.program (locatedFiles pl) t events t') :
    ∀ {s : State Virtual}, Similar pl ct s t →
      (∃ s', Steps pl.program (virtualFiles pl.program) s events s' ∧ Similar pl ct s' t') ∨
        ∃ first s' rest, Steps pl.program (virtualFiles pl.program) s first s' ∧ StuckSoon pl.program s' rest ∧ first ++ rest <+: events := by
  induction h with
  | refl => exact fun sim => .inl ⟨_, .refl, sim⟩
  | @cons _ event _ events _ first _ ih =>
    intro s sim
    rcases step_simulated sim first with ⟨s', go, sim'⟩ | bad
    · rcases ih sim' with ⟨s'', more, sim''⟩ | ⟨es, s'', rest, more, bad, before⟩
      · exact .inl ⟨s'', .cons go more, sim''⟩
      · exact .inr ⟨_, s'', rest, .cons go more, bad, by
          rw [List.append_assoc]
          exact (List.prefix_append_right_inj _).mpr before⟩
    · exact .inr ⟨[], s, _, .refl, bad, List.prefix_append _ _⟩

theorem stuck_within {l : Launch} {c : Choice} {s s' : State Virtual} {first rest : List Event} {b : Behaviour} {p : Program}
    (start : launch p (virtualFiles p) c l = .next s) (go : Steps p (virtualFiles p) s first s') (bad : StuckSoon p s' rest)
    (before : ∀ es, es <+: first ++ rest → first <+: es → b.StartsWith es) : GetsStuckWithin p l b := by
  obtain ⟨last, why, halts, pre⟩ := bad
  exact ⟨first ++ last, why, .stops start go halts, before _ ((List.prefix_append_right_inj _).mpr pre) (List.prefix_append _ _)⟩

theorem runs_simulated {s : State Virtual} {ts : Nat → State Located} {events : Nat → Option Event} (sim : Similar pl ct s (ts 0))
    (steps : ∀ n, Step pl.program (locatedFiles pl) (ts n) (events n) (ts (n + 1))) :
    (∃ ss : Nat → State Virtual, ss 0 = s ∧ ∀ n, Step pl.program (virtualFiles pl.program) (ss n) (events n) (ss (n + 1))) ∨
      ∃ n s', Steps pl.program (virtualFiles pl.program) s (eventsBefore events n) s' ∧ StuckSoon pl.program s' (events n).toList := by
  by_cases bad : ∃ n s', Steps pl.program (virtualFiles pl.program) s (eventsBefore events n) s' ∧ StuckSoon pl.program s' (events n).toList
  · exact .inr bad
  · refine .inl ?_
    let Good (n : Nat) := { s' // Steps pl.program (virtualFiles pl.program) s (eventsBefore events n) s' ∧ Similar pl ct s' (ts n) }
    have more (n : Nat) (g : Good n) : ∃ g' : Good (n + 1), Step pl.program (virtualFiles pl.program) g.val (events n) g'.val := by
      rcases step_simulated g.property.2 (steps n) with ⟨s', go, sim'⟩ | stuck
      · exact ⟨⟨s', g.property.1.snoc go, sim'⟩, go⟩
      · exact absurd ⟨n, g.val, g.property.1, stuck⟩ bad
    let all (n : Nat) : Good n := Nat.rec ⟨s, .refl, sim⟩ (fun n g => Classical.choose (more n g)) n
    exact ⟨fun n => (all n).val, rfl, fun n => Classical.choose_spec (more n (all n))⟩

theorem prefix_toList {event : Option Event} {es : List Event} (h : es <+: event.toList) : es = [] ∨ es = event.toList := by
  obtain ⟨rest, e⟩ := h
  cases es with
  | nil => exact .inl rfl
  | cons x xs => cases event <;> simp_all

theorem certified_of {f : FnId} (h : checkAllocation pl.program.rc (pl.program.func f) (pl.alloc f) = true) :
    ∃ c : Array Owners × (Nat → Owners), Certified pl f c.1 c.2 := by
  simp only [checkAllocation, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨narrow, located⟩, _⟩, _⟩, clean⟩ := h
  have entry : Clean (paramsDisjoint (pl.cells f) (pl.program.func f).params.toList
      (ownersAtEntry (pl.ctx f) (solveOwners (pl.ctx f) (pl.program.func f).insts (pl.alloc f).maxLbl)
        (pl.program.func f).insts (pl.program.func f).insts.size (pl.ctx f).empty)) := clean
  generalize solveOwners (pl.ctx f) (pl.program.func f).insts (pl.alloc f).maxLbl = cert at entry
  have start := entry
  rw [paramsDisjoint_fold] at start
  have start := (foldClaim_clean (positive located) _ start).1
  rcases ownersAtEntry_chain (pl.ctx f) cert
    (pl.program.func f).insts (pl.program.func f).insts.size (pl.ctx f).empty with none | ⟨own, _, first, chain⟩
  · rw [none] at start
    exact absurd (clean_iff.mp start).1 (Nat.lt_irrefl 0)
  · refine ⟨(cert, own), narrow, located, by dsimp only; rw [first]; exact entry, fun i hi => ?_, fun i hi id label => (chain i hi).2 id ?_⟩
    · have := (chain i hi).1
      rwa [arrGetD, dite_eq_left hi] at this
    · rw [arrGetD, dite_eq_left hi]
      exact label

theorem certificate {p : Program} {allocations : Allocations} (h : checkProgram p allocations = true) :
    Nonempty (Certificate ⟨p, allocations⟩) := by
  simp only [checkProgram, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have each (f : FnId) : ∃ c : Array Owners × (Nat → Owners), f.toNat < p.funcs.size → Certified ⟨p, allocations⟩ f c.1 c.2 := by
    by_cases lt : f.toNat < p.funcs.size
    · obtain ⟨c, good⟩ := certified_of (pl := ⟨p, allocations⟩) (h.2 f.toNat lt)
      exact ⟨c, fun _ => good⟩
    · exact ⟨(#[], fun _ => #[]), fun h => absurd h lt⟩
  exact ⟨⟨h.1.2, fun f => (Classical.choose (each f)).1, fun f => (Classical.choose (each f)).2, fun f => Classical.choose_spec (each f)⟩⟩

theorem allocation_preserves_behaviour : AllocationPreservesBehaviour := by
  intro p allocations checked l b runs
  obtain ⟨ct⟩ := certificate checked
  cases runs with
  | @fails c _ e =>
    have f := launch_follows (ct := ct) c l
    rw [e] at f
    generalize hs : launch p (virtualFiles p) c l = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .fails hs, [], rfl⟩
    | halt => exact .inl (.fails hs)
  | @stops c _ t events last outcome e steps halts =>
    have f := launch_follows (ct := ct) c l
    rw [e] at f
    generalize hs : launch p (virtualFiles p) c l = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .fails hs, _, rfl⟩
    | next sim =>
      rcases steps_simulated steps sim with ⟨s', go, sim'⟩ | ⟨first, s', rest, go, bad, before⟩
      · rcases halt_simulated sim' halts with done | bad
        · exact .inl (.stops hs go done)
        · exact .inr (stuck_within hs go bad fun es pre _ => let ⟨more, e⟩ := pre; ⟨more, e.symm⟩)
      · refine .inr (stuck_within hs go bad fun es pre _ => ?_)
        obtain ⟨more, e⟩ := (pre.trans before).trans (List.prefix_append events last)
        exact ⟨more, e.symm⟩
  | @runs c ts events e steps =>
    have f := launch_follows (ct := ct) c l
    rw [e] at f
    generalize hs : launch p (virtualFiles p) c l = r at f
    cases f with
    | stuck => exact .inr ⟨[], _, .fails hs, 0, rfl⟩
    | next sim =>
      rcases runs_simulated sim steps with ⟨ss, zero, go⟩ | ⟨n, s', go, bad⟩
      · exact .inl (.runs ss events (by rw [zero]; exact hs) go)
      · refine .inr (stuck_within hs go bad fun es pre post => ?_)
        obtain ⟨tail, rfl⟩ := post
        rcases prefix_toList ((List.prefix_append_right_inj _).mp pre) with rfl | rfl
        · exact ⟨n, (List.append_nil _).symm⟩
        · exact ⟨n + 1, rfl⟩

end Martel.Semantics
