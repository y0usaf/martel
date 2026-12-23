import Martel.Semantics.Calls.Systems

namespace Martel.Semantics

theorem SameEvents.append : ∀ {a b c d : List Event}, SameEvents a b → SameEvents c d → SameEvents (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, h, k => ⟨h.1, SameEvents.append h.2 k⟩

theorem eventsBefore_prefix (events : Nat → Option Event) (n : Nat) : ∀ k, ∃ d, eventsBefore events (n + k) = eventsBefore events n ++ d
  | 0 => ⟨[], by simp⟩
  | k + 1 => by
    obtain ⟨d, e⟩ := eventsBefore_prefix events n k
    exact ⟨d ++ (events (n + k)).toList, by rw [← Nat.add_assoc, eventsBefore, e, List.append_assoc]⟩

theorem shown_part (events : Nat → Option Event) : ∀ (k : Nat) (a d : List Event), SameEvents (a ++ d) (eventsBefore events k) →
    ∃ j, SameEvents a (eventsBefore events j)
  | 0, a, d, h => by
    cases a with
    | nil => exact ⟨0, trivial⟩
    | cons => exact h.elim
  | k + 1, a, d, h => by
    rw [eventsBefore] at h
    cases e : events k with
    | none => rw [e] at h; exact shown_part events k a d (by simpa using h)
    | some x =>
      rw [e] at h
      rcases List.eq_nil_or_concat d with rfl | ⟨d, y, rfl⟩
      · exact ⟨k + 1, by rw [eventsBefore, e]; simpa using h⟩
      · refine shown_part events k a d ?_
        rw [List.concat_eq_append, ← List.append_assoc] at h
        have cut : ∀ (p q : List Event) (x y : Event), SameEvents (p ++ [y]) (q ++ [x]) → SameEvents p q := by
          intro p
          induction p with
          | nil =>
            intro q x y h
            cases q with
            | nil => trivial
            | cons _ q => cases q <;> exact h.2.elim
          | cons a p ih =>
            intro q x y h
            cases q with
            | nil => cases p <;> exact h.2.elim
            | cons b q => exact ⟨h.1, ih q x y h.2⟩
        exact cut _ _ x y h

namespace System

variable {S T : Type}

inductive Goes (A : System S) : S → S → Prop where
  | refl {s} : Goes A s s
  | step {s t u} : (∀ c, A.step c s = .next t) → Goes A t u → Goes A s u

theorem Goes.trans {A : System S} {s t u : S} (h : A.Goes s t) (k : A.Goes t u) : A.Goes s u := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

def GoesOn (A : System S) (s u : S) : Prop := ∃ t, (∀ c, A.step c s = .next t) ∧ A.Goes t u

theorem GoesOn.then {A : System S} {s t u : S} (h : A.GoesOn s t) (k : A.Goes t u) : A.GoesOn s u :=
  ⟨h.choose, h.choose_spec.1, h.choose_spec.2.trans k⟩

def StopsWith (A : System S) (s : S) (outcome : Outcome) : Prop := ∃ t, A.Goes s t ∧ ∀ c, A.step c t = .halt outcome

theorem Goes.stops {A : System S} {s t : S} {o : Outcome} (h : A.Goes s t) (k : A.StopsWith t o) : A.StopsWith s o :=
  ⟨k.choose, h.trans k.choose_spec.1, k.choose_spec.2⟩

inductive Quiet (B : System T) (ok : Choice → Prop) : Nat → T → T → Prop where
  | refl {v} : Quiet B ok 0 v v
  | step {n v w u c} : ok c → B.step c v = .next w → Quiet B ok n w u → Quiet B ok (n + 1) v u

theorem Quiet.trans {B : System T} {ok : Choice → Prop} {n k : Nat} {u v w : T} (h : B.Quiet ok n u v) (h' : B.Quiet ok k v w) : B.Quiet ok (n + k) u w := by
  induction h with
  | refl => rwa [Nat.zero_add]
  | step c e _ ih => rw [Nat.add_right_comm]; exact .step c e (ih h')

def Undefined (B : System T) (ok : Choice → Prop) (v : T) : Prop := ∃ n w c why, B.Quiet ok n v w ∧ ok c ∧ B.step c w = .halt (.stuck why)

theorem Quiet.undefined {B : System T} {ok : Choice → Prop} {n : Nat} {v w : T} (h : B.Quiet ok n v w) (k : B.Undefined ok w) : B.Undefined ok v := by
  obtain ⟨n', x, c, why, q, rest⟩ := k
  exact ⟨n + n', x, c, why, h.trans q, rest⟩

inductive Resumed (B : System T) (ok : Choice → Prop) (I : T → S → Prop) (v : T) (request : Request) (reply : Reply) : Reached S → Prop where
  | next {c v' t} : ok c → B.resume c v request reply = .next v' → I v' t → Resumed B ok I v request reply (.next t)
  | halt {c o o'} : ok c → B.resume c v request reply = .halt o' → SameOutcome o o' → Resumed B ok I v request reply (.halt o)
  | stuck {c why r} : ok c → B.resume c v request reply = .halt (.stuck why) → Resumed B ok I v request reply r
  | impossible : Resumed B ok I v request reply .impossible

inductive Free (A : System S) (B : System T) (ok : Choice → Prop) (I : T → S → Prop) (v : T) : Reached S → Prop where
  | next {c v' t} : ok c → B.step c v = .next v' → I v' t → Free A B ok I v (.next t)
  | halt {c o o'} : ok c → B.step c v = .halt o' → SameOutcome o o' → Free A B ok I v (.halt o)
  | wait {c v' request w} : ok c → B.step c v = .wait request v' → (∀ x n, (A.memory w).load x n = (B.memory v').load x n) →
      (∀ c' reply, Resumed B ok I v' request reply (A.resume c' w request reply)) → Free A B ok I v (.wait request w)

inductive Progress (A : System S) (B : System T) (ok : Choice → Prop) (I : T → S → Prop) (v : T) (s : S) : Prop where
  | undefined : B.Undefined ok v → Progress A B ok I v s
  | forced {n v' t} : A.GoesOn s t → B.Quiet ok (n + 1) v v' → I v' t → Progress A B ok I v s
  | stops {n v' c o o'} : A.StopsWith s o → B.Quiet ok n v v' → ok c → B.step c v' = .halt o' → SameOutcome o o' → Progress A B ok I v s
  | free : (∀ c, Free A B ok I v (A.step c s)) → Progress A B ok I v s

inductive Starts (A : System S) (B : System T) (ok : Choice → Prop) (I : T → S → Prop) (s : S) : Prop where
  | next {c v t} : ok c → B.start c = .next v → A.Goes s t → I v t → Starts A B ok I s
  | halt {c o o'} : ok c → B.start c = .halt o' → A.StopsWith s o → SameOutcome o o' → Starts A B ok I s
  | stuck {c why} : ok c → B.start c = .halt (.stuck why) → Starts A B ok I s

variable {A : System S} {B : System T} {ok : Choice → Prop} {I : T → S → Prop}

def Ends (B : System T) (ok : Choice → Prop) (v : T) (events : List Event) (outcome : Outcome) : Prop :=
  ∃ w before last, B.Steps ok v before w ∧ B.Halts ok w last outcome ∧ events = before ++ last

theorem Ends.cons {v w : T} {event : Option Event} {events : List Event} {o : Outcome} (h : B.Step ok v event w) (k : B.Ends ok w events o) :
    B.Ends ok v (event.toList ++ events) o := by
  obtain ⟨u, before, last, go, halt, rfl⟩ := k
  exact ⟨u, _, last, .cons h go, halt, (List.append_assoc ..).symm⟩

theorem Quiet.ends {n : Nat} {v w : T} {events : List Event} {o : Outcome} (h : B.Quiet ok n v w) (k : B.Ends ok w events o) : B.Ends ok v events o := by
  induction h with
  | refl => exact k
  | step c e _ ih => exact Ends.cons (event := none) (.silent c e) (ih k)

theorem ends_halt {v : T} {c : Choice} {o : Outcome} (h : ok c) (e : B.step c v = .halt o) : B.Ends ok v [] o := ⟨v, [], [], .refl, .silent h e, rfl⟩

theorem steps_ends {v w : T} {before events : List Event} {o : Outcome} (h : B.Steps ok v before w) (k : B.Ends ok w events o) :
    B.Ends ok v (before ++ events) o := by
  obtain ⟨u, more, last, go, halt, rfl⟩ := k
  induction h with
  | refl => exact ⟨u, more, last, go, halt, rfl⟩
  | cons first _ ih => rw [List.append_assoc]; exact Ends.cons first (ih go)

inductive RunsTo (A : System S) : Nat → S → List Event → Outcome → Prop where
  | halt {s events o} : A.Halts (fun _ => True) s events o → RunsTo A 0 s events o
  | step {n s event t events o} : A.Step (fun _ => True) s event t → RunsTo A n t events o → RunsTo A (n + 1) s (event.toList ++ events) o

theorem runsTo_of {s t : S} {events last : List Event} {o : Outcome} (h : A.Steps (fun _ => True) s events t) (k : A.Halts (fun _ => True) t last o) :
    ∃ n, A.RunsTo n s (events ++ last) o := by
  induction h with
  | refl => exact ⟨0, .halt k⟩
  | cons first _ ih =>
    obtain ⟨n, r⟩ := ih k
    exact ⟨n + 1, by rw [List.append_assoc]; exact .step first r⟩

theorem forced_step {s t u : S} {event : Option Event} (h : ∀ c, A.step c s = .next t) (k : A.Step (fun _ => True) s event u) : event = none ∧ u = t := by
  cases k with
  | silent _ e => rw [h] at e; cases e; exact ⟨rfl, rfl⟩
  | event _ _ e _ => rw [h] at e; cases e

theorem RunsTo.after {n : Nat} {s t : S} {events : List Event} {o : Outcome} (r : A.RunsTo n s events o) (h : ∀ c, A.step c s = .next t) :
    ∃ k, k < n ∧ A.RunsTo k t events o := by
  cases r with
  | halt k => cases k with
    | silent _ e => rw [h] at e; cases e
    | event _ _ e _ => rw [h] at e; cases e
  | step first rest =>
    obtain ⟨rfl, rfl⟩ := forced_step h first
    exact ⟨_, Nat.lt_succ_self _, rest⟩

theorem RunsTo.along {n : Nat} {s t : S} {events : List Event} {o : Outcome} (r : A.RunsTo n s events o) (h : A.Goes s t) :
    ∃ k, k ≤ n ∧ A.RunsTo k t events o := by
  induction h generalizing n with
  | refl => exact ⟨n, Nat.le_refl _, r⟩
  | step e _ ih =>
    obtain ⟨k, lt, r⟩ := r.after e
    obtain ⟨j, le, r⟩ := ih r
    exact ⟨j, by omega, r⟩

theorem RunsTo.stopped {n : Nat} {s : S} {events : List Event} {o o' : Outcome} (r : A.RunsTo n s events o) (h : A.StopsWith s o') : events = [] ∧ o = o' := by
  obtain ⟨t, go, halt⟩ := h
  obtain ⟨_, _, r⟩ := r.along go
  cases r with
  | halt k => cases k with
    | silent _ e => rw [halt] at e; cases e; exact ⟨rfl, rfl⟩
    | event _ _ e _ => rw [halt] at e; cases e
  | step first _ => cases first with
    | silent _ e => rw [halt] at e; cases e
    | event _ _ e _ => rw [halt] at e; cases e

def Explained (B : System T) (ok : Choice → Prop) (v : T) (events : List Event) (o : Outcome) : Prop :=
  (∃ shown o', B.Ends ok v shown o' ∧ SameEvents events shown ∧ SameOutcome o o') ∨
    ∃ shown why part rest, B.Ends ok v shown (.stuck why) ∧ events = part ++ rest ∧ SameEvents part shown

theorem Undefined.ends {v : T} (h : B.Undefined ok v) : ∃ why, B.Ends ok v [] (.stuck why) := by
  obtain ⟨n, w, c, why, q, fair, e⟩ := h
  exact ⟨why, q.ends (ends_halt fair e)⟩

theorem Explained.cons {v w : T} {a : Option Event} {b : Option Event} {events : List Event} {o : Outcome} (h : B.Step ok v b w)
    (same : SameEvents a.toList b.toList) (k : B.Explained ok w events o) : B.Explained ok v (a.toList ++ events) o := by
  rcases k with ⟨shown, o', ends, e, so⟩ | ⟨shown, why, part, rest, ends, rfl, e⟩
  · exact .inl ⟨_, o', .cons h ends, same.append e, so⟩
  · exact .inr ⟨_, why, a.toList ++ part, rest, .cons h ends, (List.append_assoc ..).symm, same.append e⟩

theorem Quiet.explained {n : Nat} {v w : T} {events : List Event} {o : Outcome} (h : B.Quiet ok n v w) (k : B.Explained ok w events o) :
    B.Explained ok v events o := by
  rcases k with ⟨shown, o', ends, rest⟩ | ⟨shown, why, part, rest, ends, more⟩
  · exact .inl ⟨shown, o', h.ends ends, rest⟩
  · exact .inr ⟨shown, why, part, rest, h.ends ends, more⟩

theorem finite_explained (progress : ∀ v s, I v s → Progress A B ok I v s) (n : Nat) : ∀ {v s events o}, I v s → A.RunsTo n s events o →
    B.Explained ok v events o := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro v s events o inv r
    cases progress v s inv with
    | undefined u =>
      obtain ⟨why, ends⟩ := u.ends
      exact .inr ⟨[], why, [], events, ends, rfl, trivial⟩
    | forced go q inv' =>
      obtain ⟨_, first, more⟩ := go
      obtain ⟨k, lt, r⟩ := r.after first
      obtain ⟨j, le, r⟩ := r.along more
      exact q.explained (ih j (by omega) inv' r)
    | stops halt q fair e same =>
      obtain ⟨rfl, rfl⟩ := r.stopped halt
      exact .inl ⟨[], _, q.ends (ends_halt fair e), trivial, same⟩
    | free all =>
      have event (c : Choice) {request : Request} {w : S} (e : A.step c s = .wait request w) : ∃ cb v', ok cb ∧ B.step cb v = .wait request v' ∧
          (∀ x n, (A.memory w).load x n = (B.memory v').load x n) ∧ ∀ c' reply, Resumed B ok I v' request reply (A.resume c' w request reply) := by
        have f := all c
        rw [e] at f
        cases f with
        | wait fair e' mem res => exact ⟨_, _, fair, e', mem, res⟩
      cases r with
      | halt k => cases k with
        | @silent c _ _ _ e =>
          have f := all c
          rw [e] at f
          cases f with
          | halt fair e' same => exact .inl ⟨[], _, ends_halt fair e', trivial, same⟩
        | @event c c' _ w request reply _ _ _ e e' =>
          obtain ⟨cb, v', fair, eb, mem, res⟩ := event c e
          have r := res c' reply
          rw [e'] at r
          have same : SameEvents [⟨A.memory w, request, reply⟩] [⟨B.memory v', request, reply⟩] := ⟨⟨rfl, rfl, mem⟩, trivial⟩
          cases r with
          | halt fair' eb' so => exact .inl ⟨_, _, ⟨v, [], _, .refl, .event fair fair' eb eb', rfl⟩, same, so⟩
          | stuck fair' eb' => exact .inr ⟨_, _, _, [], ⟨v, [], _, .refl, .event fair fair' eb eb', rfl⟩, (List.append_nil _).symm, same⟩
      | step first rest => cases first with
        | @silent c _ _ _ e =>
          have f := all c
          rw [e] at f
          cases f with
          | next fair e' inv' => exact Explained.cons (a := none) (b := none) (.silent fair e') trivial (ih _ (Nat.lt_succ_self _) inv' rest)
        | @event c c' _ w _ request reply _ _ e e' =>
          obtain ⟨cb, v', fair, eb, mem, res⟩ := event c e
          have r := res c' reply
          rw [e'] at r
          have same : SameEvents [⟨A.memory w, request, reply⟩] [⟨B.memory v', request, reply⟩] := ⟨⟨rfl, rfl, mem⟩, trivial⟩
          cases r with
          | next fair' eb' inv' =>
            exact Explained.cons (a := some _) (b := some _) (.event fair fair' eb eb') same (ih _ (Nat.lt_succ_self _) inv' rest)
          | stuck fair' eb' => exact .inr ⟨_, _, _, _, ⟨v, [], _, .refl, .event fair fair' eb eb', rfl⟩, rfl, same⟩

theorem halted_step {t u : S} {event : Option Event} {o : Outcome} (halt : ∀ c, A.step c t = .halt o) (h : A.Step (fun _ => True) t event u) : False := by
  cases h with
  | silent _ e => rw [halt] at e; cases e
  | event _ _ e _ => rw [halt] at e; cases e

theorem Steps.snoc {v w u : T} {events : List Event} {event : Option Event} (h : B.Steps ok v events w) (last : B.Step ok w event u) :
    B.Steps ok v (events ++ event.toList) u := by
  induction h with
  | refl => simpa using Steps.cons last .refl
  | cons first _ ih => rw [List.append_assoc]; exact .cons first (ih last)

section
variable {st : Nat → S} {events : Nat → Option Event} (run : ∀ n, A.Step (fun _ => True) (st n) (events n) (st (n + 1)))
include run

theorem along_run {s t : S} (h : A.Goes s t) : ∀ k, st k = s → ∃ j, k ≤ j ∧ st j = t ∧ eventsBefore events j = eventsBefore events k := by
  induction h with
  | refl => exact fun k e => ⟨k, Nat.le_refl _, e, rfl⟩
  | step first _ ih =>
    intro k e
    obtain ⟨none', next⟩ := forced_step (e ▸ first) (run k)
    obtain ⟨j, le, e', same⟩ := ih (k + 1) next
    exact ⟨j, by omega, e', by rw [same, eventsBefore, none']; simp⟩

theorem never_stops {k : Nat} {o : Outcome} (h : A.StopsWith (st k) o) : False := by
  obtain ⟨t, go, halt⟩ := h
  obtain ⟨j, _, e, _⟩ := along_run run go k rfl
  subst e
  exact halted_step halt (run j)

def At (B : System T) (ok : Choice → Prop) (I : T → S → Prop) (st : Nat → S) (x : T × Nat × Nat) : Prop := ∃ w, B.Quiet ok x.2.2 x.1 w ∧ I w (st x.2.1)

def Next (B : System T) (ok : Choice → Prop) (events : Nat → Option Event) (x y : T × Nat × Nat) : Prop :=
  ∃ e d, B.Step ok x.1 e y.1 ∧ eventsBefore events y.2.1 = eventsBefore events x.2.1 ++ d ∧ SameEvents d e.toList ∧
    (x.2.1 < y.2.1 ∨ x.2.1 = y.2.1 ∧ y.2.2 < x.2.2)

theorem advance (progress : ∀ v s, I v s → Progress A B ok I v s) {x : T × Nat × Nat} (h : At B ok I st x) :
    (∃ shown why d k, B.Ends ok x.1 shown (.stuck why) ∧ eventsBefore events k = eventsBefore events x.2.1 ++ d ∧ SameEvents d shown) ∨
      ∃ y, Next B ok events x y ∧ At B ok I st y := by
  obtain ⟨v, k, n⟩ := x
  obtain ⟨w, q, inv⟩ := h
  dsimp only at q inv ⊢
  cases q with
  | @step n _ u _ _ fair e rest => exact .inr ⟨(u, k, n), ⟨none, [], .silent fair e, (List.append_nil _).symm, trivial, .inr ⟨rfl, Nat.lt_succ_self _⟩⟩, _, rest, inv⟩
  | refl =>
    cases progress _ _ inv with
    | undefined u =>
      obtain ⟨why, ends⟩ := u.ends
      exact .inl ⟨[], why, [], k, ends, (List.append_nil _).symm, trivial⟩
    | @forced n _ _ go q inv' =>
      obtain ⟨t, first, more⟩ := go
      obtain ⟨none', next⟩ := forced_step first (run k)
      obtain ⟨j, le, e, same⟩ := along_run run more (k + 1) next
      cases q with
      | @step n _ u _ _ fair eb rest =>
        refine .inr ⟨(u, j, n), ⟨none, [], .silent fair eb, ?_, trivial, .inl (by show k < j; omega)⟩, _, rest, by rw [e]; exact inv'⟩
        show eventsBefore events j = _
        rw [same, eventsBefore, none']
        rfl
    | stops halt => exact (never_stops run halt).elim
    | free all =>
      have here := run k
      generalize he : events k = e at here
      generalize hs : st (k + 1) = s' at here
      cases here with
      | @silent c _ _ _ ea =>
        have f := all c
        rw [ea] at f
        cases f with
        | next fair eb inv' =>
          exact .inr ⟨(_, k + 1, 0), ⟨none, [], .silent fair eb, by show eventsBefore events (k + 1) = _; rw [eventsBefore, he]; rfl, trivial,
            .inl (Nat.lt_succ_self _)⟩, _, .refl, by show I _ (st (k + 1)); rw [hs]; exact inv'⟩
      | @event c c' _ w _ request reply _ _ ea ea' =>
        have f := all c
        rw [ea] at f
        cases f with
        | @wait _ v' _ _ fair eb mem res =>
          have r := res c' reply
          rw [ea'] at r
          have same : SameEvents [⟨A.memory w, request, reply⟩] [⟨B.memory v', request, reply⟩] := ⟨⟨rfl, rfl, mem⟩, trivial⟩
          have grew : eventsBefore events (k + 1) = eventsBefore events k ++ [⟨A.memory w, request, reply⟩] := by rw [eventsBefore, he]; rfl
          cases r with
          | next fair' eb' inv' =>
            exact .inr ⟨(_, k + 1, 0), ⟨some _, _, .event fair fair' eb eb', grew, same, .inl (Nat.lt_succ_self _)⟩, _, .refl,
              by show I _ (st (k + 1)); rw [hs]; exact inv'⟩
          | stuck fair' eb' => exact .inl ⟨_, _, _, k + 1, ⟨_, [], _, .refl, .event fair fair' eb eb', rfl⟩, grew, same⟩

theorem infinite_explained (progress : ∀ v s, I v s → Progress A B ok I v s) {v : T} (inv : I v (st 0)) :
    (∃ vs : Nat → T, ∃ shown, vs 0 = v ∧ (∀ n, B.Step ok (vs n) (shown n) (vs (n + 1))) ∧ (Behaviour.runs events).Shows (.runs shown)) ∨
      ∃ shown why k, B.Ends ok v shown (.stuck why) ∧ SameEvents (eventsBefore events k) shown := by
  let Reach (x : T × Nat × Nat) : Prop := ∃ shown, B.Steps ok v shown x.1 ∧ SameEvents (eventsBefore events x.2.1) shown
  by_cases bad : ∃ shown why k, B.Ends ok v shown (.stuck why) ∧ SameEvents (eventsBefore events k) shown
  · exact .inr bad
  have go : ∀ x : { x : T × Nat × Nat // At B ok I st x ∧ Reach x }, ∃ y : { x : T × Nat × Nat // At B ok I st x ∧ Reach x }, Next B ok events x.1 y.1 := by
    rintro ⟨x, here, shown, steps, same⟩
    rcases advance run progress here with ⟨more, why, d, k, ends, e, same'⟩ | ⟨y, next, there⟩
    · exact (bad ⟨_, why, k, steps_ends steps ends, e ▸ same.append same'⟩).elim
    · refine ⟨⟨y, there, ?_⟩, next⟩
      obtain ⟨e, d, one, ev, sd, _⟩ := next
      exact ⟨shown ++ e.toList, steps.snoc one, ev ▸ same.append sd⟩
  have ⟨f, hf⟩ := Classical.axiomOfChoice go
  let seq : Nat → { x : T × Nat × Nat // At B ok I st x ∧ Reach x } := fun n => Nat.rec ⟨(v, 0, 0), ⟨v, .refl, inv⟩, [], .refl, trivial⟩ (fun _ x => f x) n
  have step (n : Nat) : Next B ok events (seq n).1 (seq (n + 1)).1 := hf (seq n)
  have ⟨shown, hs⟩ := Classical.axiomOfChoice step
  have matched (n : Nat) : SameEvents (eventsBefore events (seq n).1.2.1) (eventsBefore shown n) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      obtain ⟨d, _, e, sd, _⟩ := hs n
      rw [e, eventsBefore]
      exact ih.append sd
  have grows (m : Nat) : ∀ n, (seq n).1.2.2 ≤ m → ∃ j, (seq n).1.2.1 < (seq j).1.2.1 := by
    induction m with
    | zero =>
      intro n le
      obtain ⟨_, _, _, _, lt⟩ := hs n
      exact ⟨n + 1, by omega⟩
    | succ m ih =>
      intro n le
      obtain ⟨_, _, _, _, lt | ⟨same, less⟩⟩ := hs n
      · exact ⟨n + 1, lt⟩
      · obtain ⟨j, lt⟩ := ih (n + 1) (by omega)
        exact ⟨j, by omega⟩
  have far (k : Nat) : ∃ n, k ≤ (seq n).1.2.1 := by
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨n, le⟩ := ih
      obtain ⟨j, lt⟩ := grows _ n (Nat.le_refl _)
      exact ⟨j, by omega⟩
  refine .inl ⟨fun n => (seq n).1.1, shown, rfl, fun n => (hs n).choose_spec.1, fun n => ?_, fun k => ⟨_, matched k⟩⟩
  obtain ⟨j, le⟩ := far n
  obtain ⟨d, e⟩ := eventsBefore_prefix events n ((seq j).1.2.1 - n)
  rw [Nat.add_sub_cancel' le] at e
  exact shown_part shown j _ d (e ▸ matched j)

end

theorem preserved (progress : ∀ v s, I v s → Progress A B ok I v s) (starts : ∀ c, ∃ s, A.start c = .next s ∧ Starts A B ok I s) :
    ∀ b, A.Behaves (fun _ => True) b → (∃ b', B.Behaves ok b' ∧ b.Shows b') ∨
      ∃ before why, B.Behaves ok (.stops before (.stuck why)) ∧ b.Reaches before := by
  intro b h
  have behaves {c : Choice} {v : T} {shown : List Event} {o : Outcome} (fair : ok c) (start : B.start c = .next v) (ends : B.Ends ok v shown o) :
      B.Behaves ok (.stops shown o) := by
    obtain ⟨w, before, last, go, halt, rfl⟩ := ends
    exact .stops fair start go halt
  cases h with
  | @fails c _ _ e =>
    obtain ⟨s, e', _⟩ := starts c
    rw [e] at e'
    cases e'
  | @stops c _ _ _ _ _ _ e go halt =>
    obtain ⟨s, e', st⟩ := starts c
    rw [e] at e'
    cases e'
    obtain ⟨n, r⟩ := runsTo_of go halt
    cases st with
    | next fair eb go inv =>
      obtain ⟨k, _, r⟩ := r.along go
      rcases finite_explained progress k inv r with ⟨shown, o', ends, same, so⟩ | ⟨shown, why, part, rest, ends, e, same⟩
      · exact .inl ⟨_, behaves fair eb ends, same, so⟩
      · exact .inr ⟨shown, why, behaves fair eb ends, part, ⟨rest, e⟩, same⟩
    | halt fair eb stop so =>
      obtain ⟨e, rfl⟩ := r.stopped stop
      rw [e]
      exact .inl ⟨_, .fails fair eb, trivial, so⟩
    | stuck fair eb => exact .inr ⟨[], _, .fails fair eb, [], ⟨_, rfl⟩, trivial⟩
  | @runs c st events _ e run =>
    obtain ⟨s, e', start⟩ := starts c
    rw [e] at e'
    cases e'
    cases start with
    | next fair eb go inv =>
      obtain ⟨j, _, here, same⟩ := along_run run go 0 rfl
      have shift (n : Nat) : eventsBefore (fun k => events (j + k)) n = eventsBefore events (j + n) := by
        induction n with
        | zero => exact same.symm
        | succ n ih => rw [eventsBefore, ih]; rfl
      rcases infinite_explained (st := fun k => st (j + k)) (events := fun k => events (j + k)) (fun n => run (j + n)) progress (here ▸ inv) with
        ⟨vs, shown, first, steps, sh⟩ | ⟨shown, why, k, ends, sh⟩
      · refine .inl ⟨.runs shown, .runs vs shown fair (first ▸ eb) steps, fun n => ?_, fun k => ?_⟩
        · obtain ⟨d, e⟩ := eventsBefore_prefix events n j
          obtain ⟨k, h⟩ := sh.1 n
          rw [shift, Nat.add_comm, e] at h
          exact shown_part shown k _ d h
        · obtain ⟨n, h⟩ := sh.2 k
          exact ⟨j + n, shift n ▸ h⟩
      · exact .inr ⟨shown, why, behaves fair eb ends, _, ⟨j + k, rfl⟩, shift k ▸ sh⟩
    | halt fair eb stop so => exact (never_stops run (k := 0) stop).elim
    | stuck fair eb => exact .inr ⟨[], _, .fails fair eb, [], ⟨0, rfl⟩, trivial⟩

end System

end Martel.Semantics
