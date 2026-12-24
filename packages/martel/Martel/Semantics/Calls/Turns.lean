import Martel.Semantics.Calls.Simulate
import Martel.Semantics.Calls.Machine

namespace Martel.Semantics

open Martel.Ir

structure Turn where
  now : Choice
  later : Choice
  reply : Reply

theorem eventsBefore_shift (f : Nat → Option Event) : ∀ n, eventsBefore f (n + 1) = (f 0).toList ++ eventsBefore (fun i => f (i + 1)) n
  | 0 => by simp [eventsBefore]
  | n + 1 => by rw [eventsBefore, eventsBefore_shift f n, List.append_assoc]; rfl

def Behaviour.Answers (b : Behaviour) (answer : Nat → Reply) : Prop :=
  ∀ before, b.StartsWith before → ∀ (i : Nat) (e : Event), before[i]? = some e → e.reply = answer i

structure Placed (a b : Choice) : Prop where
  stack : a.stack = b.stack
  stale : a.stale = b.stale

theorem toList_one {α : Type} : ∀ {x y : Option α}, x.toList = y.toList → x = y
  | none, none, _ => rfl
  | some _, some _, h => congrArg some (List.cons.inj h).1

namespace System

variable {S : Type} (sys : System S)

def act (t : Turn) (s : S) : Option Event × Reached S :=
  match sys.step t.now s with
  | .wait request w => (some ⟨sys.memory w, request, t.reply⟩, sys.resume t.later w request t.reply)
  | reached => (none, reached)

def move (t : Turn) : Reached S → Option Event × Reached S
  | .next s => sys.act t s
  | reached => (none, reached)

def after (turns : Nat → Turn) (r : Reached S) : Nat → Reached S
  | 0 => r
  | n + 1 => (sys.move (turns n) (after turns r n)).2

def seen (turns : Nat → Turn) (r : Reached S) (n : Nat) : Option Event := (sys.move (turns n) (sys.after turns r n)).1

def Follows (first : Choice) (turns : Nat → Turn) : Behaviour → Prop
  | .stops events outcome => ∃ n, sys.after turns (sys.start first) n = .halt outcome ∧ events = eventsBefore (sys.seen turns (sys.start first)) n
  | .runs events => (∀ n, ∃ s, sys.after turns (sys.start first) n = .next s) ∧ events = sys.seen turns (sys.start first)

variable {sys} {ok : Choice → Prop}

def Turn.Ok (ok : Choice → Prop) (t : Turn) : Prop := ok t.now ∧ ok t.later

theorem act_step {t : Turn} {s u : S} {event : Option Event} (fair : Turn.Ok ok t) (h : sys.act t s = (event, .next u)) :
    sys.Step ok s event u := by
  unfold act at h
  split at h
  next request w e =>
    injection h with a b
    subst a
    exact .event fair.1 fair.2 e b
  next =>
    injection h with a b
    subst a
    exact .silent fair.1 b

theorem act_halts {t : Turn} {s : S} {event : Option Event} {outcome : Outcome} (fair : Turn.Ok ok t) (h : sys.act t s = (event, .halt outcome)) :
    sys.Halts ok s event.toList outcome := by
  unfold act at h
  split at h
  next request w e =>
    injection h with a b
    subst a
    exact .event fair.1 fair.2 e b
  next =>
    injection h with a b
    subst a
    exact .silent fair.1 b

theorem Step.act {s u : S} {event : Option Event} (h : sys.Step ok s event u) : ∃ t, Turn.Ok ok t ∧ sys.act t s = (event, .next u) := by
  cases h with
  | @silent c _ _ fair e => exact ⟨⟨c, c, .gone⟩, ⟨fair, fair⟩, by simp only [System.act, e]⟩
  | @event c c' _ _ _ _ reply fair fair' e e' => exact ⟨⟨c, c', reply⟩, ⟨fair, fair'⟩, by simp only [System.act, e, e']⟩

theorem Halts.act {s : S} {last : List Event} {outcome : Outcome} (h : sys.Halts ok s last outcome) :
    ∃ t event, Turn.Ok ok t ∧ sys.act t s = (event, .halt outcome) ∧ last = event.toList := by
  cases h with
  | @silent c _ _ fair e => exact ⟨⟨c, c, .gone⟩, none, ⟨fair, fair⟩, by simp only [System.act, e], rfl⟩
  | @event c c' _ _ _ reply _ fair fair' e e' => exact ⟨⟨c, c', reply⟩, _, ⟨fair, fair'⟩, by simp only [System.act, e, e']; rfl, rfl⟩

theorem after_shift (turns : Nat → Turn) (r : Reached S) : ∀ n,
    sys.after turns r (n + 1) = sys.after (fun i => turns (i + 1)) (sys.move (turns 0) r).2 n
  | 0 => rfl
  | n + 1 => by rw [after, after_shift turns r n]; rfl

theorem seen_shift (turns : Nat → Turn) (r : Reached S) (n : Nat) :
    sys.seen turns r (n + 1) = sys.seen (fun i => turns (i + 1)) (sys.move (turns 0) r).2 n := by
  rw [seen, after_shift]; rfl

theorem events_shift (turns : Nat → Turn) (r : Reached S) (n : Nat) : eventsBefore (sys.seen turns r) (n + 1) =
    (sys.move (turns 0) r).1.toList ++ eventsBefore (sys.seen (fun i => turns (i + 1)) (sys.move (turns 0) r).2) n := by
  rw [eventsBefore_shift, show (fun i => sys.seen turns r (i + 1)) = _ from funext (seen_shift turns r)]; rfl

theorem halted {turns : Nat → Turn} {r : Reached S} {outcome : Outcome} {n : Nat} (h : sys.after turns r n = .halt outcome) : ∀ k,
    sys.after turns r (n + k) = .halt outcome ∧ eventsBefore (sys.seen turns r) (n + k) = eventsBefore (sys.seen turns r) n
  | 0 => ⟨h, rfl⟩
  | k + 1 => by
    obtain ⟨still, same⟩ := halted h k
    exact ⟨by rw [← Nat.add_assoc, after, still]; rfl, by rw [← Nat.add_assoc, eventsBefore, same, seen, still]; simp [move]⟩

theorem follows_one {first : Choice} {turns : Nat → Turn} {a b : Behaviour} (ha : sys.Follows first turns a) (hb : sys.Follows first turns b) : a = b := by
  have stops : ∀ {n m : Nat} {x y : Outcome}, n ≤ m → sys.after turns (sys.start first) n = .halt x → sys.after turns (sys.start first) m = .halt y →
      x = y ∧ eventsBefore (sys.seen turns (sys.start first)) m = eventsBefore (sys.seen turns (sys.start first)) n := by
    intro n m x y le hx hy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨still, same⟩ := halted hx k
    exact ⟨Reached.halt.inj (still.symm.trans hy), same⟩
  cases a <;> cases b
  · obtain ⟨n, hx, rfl⟩ := ha
    obtain ⟨m, hy, rfl⟩ := hb
    rcases Nat.le_total n m with le | le
    · obtain ⟨rfl, same⟩ := stops le hx hy
      rw [same]
    · obtain ⟨rfl, same⟩ := stops le hy hx
      rw [same]
  · obtain ⟨n, hx, _⟩ := ha
    obtain ⟨s, e⟩ := hb.1 n
    exact nomatch hx.symm.trans e
  · obtain ⟨n, hx, _⟩ := hb
    obtain ⟨s, e⟩ := ha.1 n
    exact nomatch hx.symm.trans e
  · rw [ha.2, hb.2]

def Replies (events : List Event) (answer : Nat → Reply) : Prop := ∀ (i : Nat) (e : Event), events[i]? = some e → e.reply = answer i

theorem Replies.front {a b : List Event} {answer : Nat → Reply} (h : Replies (a ++ b) answer) : Replies a answer := fun i e at_ =>
  h i e (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1, at_])

theorem same_turns {ts us : Nat → Turn} {r r' : Reached S} {answer : Nat → Reply} (start : r = r')
    (each : ∀ n (s : S) (before : List Event), Replies (before ++ (sys.act (ts n) s).1.toList) answer →
      Replies (before ++ (sys.act (us n) s).1.toList) answer → sys.act (ts n) s = sys.act (us n) s) : ∀ n,
    Replies (eventsBefore (sys.seen ts r) n) answer → Replies (eventsBefore (sys.seen us r') n) answer →
    sys.after ts r n = sys.after us r' n ∧ eventsBefore (sys.seen ts r) n = eventsBefore (sys.seen us r') n
  | 0, _, _ => ⟨start, rfl⟩
  | n + 1, ht, hu => by
    rw [eventsBefore] at ht hu
    obtain ⟨states, events⟩ := same_turns start each n ht.front hu.front
    rw [seen] at ht hu
    rw [← states, ← events] at hu
    simp only [after, eventsBefore, seen]
    rw [← states, ← events]
    cases e : sys.after ts r n with
    | next s =>
      rw [e] at ht hu
      have same := each n s _ ht hu
      exact ⟨congrArg Prod.snd same, congrArg (fun x => _ ++ Option.toList x.1) same⟩
    | wait _ _ => exact ⟨rfl, rfl⟩
    | halt _ => exact ⟨rfl, rfl⟩
    | impossible => exact ⟨rfl, rfl⟩

theorem Follows.answers {first : Choice} {turns : Nat → Turn} {m : Behaviour} {answer : Nat → Reply}
    (h : sys.Follows first turns m) (a : m.Answers answer) (n : Nat) :
    Replies (eventsBefore (sys.seen turns (sys.start first)) n) answer := by
  intro i e at_
  cases m with
  | runs events => exact a _ ⟨n, by rw [h.2]⟩ i e at_
  | stops events outcome =>
    obtain ⟨m, ends, rfl⟩ := h
    refine a _ ⟨[], (List.append_nil _).symm⟩ i e ?_
    rcases Nat.le_total n m with le | le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      obtain ⟨d, more⟩ := eventsBefore_prefix (sys.seen turns (sys.start first)) n k
      rw [more, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1, at_]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [← (halted ends k).2, at_]

def ahead (t : Turn) (turns : Nat → Turn) : Nat → Turn
  | 0 => t
  | n + 1 => turns n

theorem ahead_ok {t : Turn} {turns : Nat → Turn} (h : Turn.Ok ok t) (k : ∀ n, Turn.Ok ok (turns n)) : ∀ n, Turn.Ok ok (ahead t turns n)
  | 0 => h
  | n + 1 => k n

theorem ends_turns {s t : S} {events last : List Event} {outcome : Outcome} (steps : sys.Steps ok s events t) (halts : sys.Halts ok t last outcome) :
    ∃ turns n, (∀ i, Turn.Ok ok (turns i)) ∧ sys.after turns (.next s) n = .halt outcome ∧
      events ++ last = eventsBefore (sys.seen turns (.next s)) n := by
  induction steps with
  | refl =>
    obtain ⟨t, event, fair, e, rfl⟩ := halts.act
    exact ⟨fun _ => t, 1, fun _ => fair, congrArg Prod.snd e, by
      show event.toList = [] ++ (sys.act t _).1.toList
      rw [e]; rfl⟩
  | @cons s event u _ _ first _ ih =>
    obtain ⟨turns, n, fair, ends, same⟩ := ih halts
    obtain ⟨t, fair', e⟩ := first.act
    refine ⟨ahead t turns, n + 1, ahead_ok fair' fair, ?_, ?_⟩
    · rw [after_shift]
      show sys.after turns (sys.act t s).2 n = _
      rw [e]; exact ends
    · rw [events_shift, List.append_assoc, same]
      show _ = (sys.act t s).1.toList ++ eventsBefore (sys.seen turns (sys.act t s).2) n
      rw [e]

theorem turns_end {outcome : Outcome} : ∀ (n : Nat) (turns : Nat → Turn) (s : S), (∀ i, Turn.Ok ok (turns i)) →
    sys.after turns (.next s) n = .halt outcome →
    ∃ events t last, sys.Steps ok s events t ∧ sys.Halts ok t last outcome ∧ eventsBefore (sys.seen turns (.next s)) n = events ++ last
  | 0, _, _, _, h => nomatch h
  | n + 1, turns, s, fair, h => by
    rw [after_shift] at h
    rw [events_shift]
    change sys.after _ (sys.act (turns 0) s).2 n = _ at h
    show ∃ events t last, _ ∧ _ ∧ (sys.act (turns 0) s).1.toList ++ eventsBefore (sys.seen _ (sys.act (turns 0) s).2) n = _
    cases e : sys.act (turns 0) s with
    | mk event r =>
      rw [e] at h
      cases r with
      | next u =>
        obtain ⟨events, t, last, steps, halts, same⟩ := turns_end n _ u (fun i => fair (i + 1)) h
        exact ⟨_, t, last, .cons (act_step (fair 0) e) steps, halts, by rw [same, List.append_assoc]⟩
      | halt x =>
        obtain ⟨still, same⟩ := halted (n := 0) (r := .halt x) (turns := fun i => turns (i + 1)) (sys := sys) rfl n
        rw [Nat.zero_add] at still same
        cases still.symm.trans h
        exact ⟨[], s, _, .refl, act_halts (fair 0) e, by dsimp only; rw [same]; simp [eventsBefore]⟩
      | wait request w =>
        have stays : ∀ k, sys.after (fun i => turns (i + 1)) (.wait request w) k = .wait request w := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [after, ih]; rfl
        exact nomatch (stays n).symm.trans h
      | impossible =>
        have stays : ∀ k, sys.after (fun i => turns (i + 1)) .impossible k = .impossible := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [after, ih]; rfl
        exact nomatch (stays n).symm.trans h

theorem behaves_iff_follows {b : Behaviour} :
    sys.Behaves ok b ↔ ∃ first turns, ok first ∧ (∀ n, Turn.Ok ok (turns n)) ∧ sys.Follows first turns b := by
  constructor
  · intro h
    cases h with
    | @fails c outcome fair e => exact ⟨c, fun _ => ⟨c, c, .gone⟩, fair, fun _ => ⟨fair, fair⟩, 0, e, rfl⟩
    | @stops c s t events last outcome fair e steps halts =>
      obtain ⟨turns, n, fair', ends, same⟩ := ends_turns steps halts
      exact ⟨c, turns, fair, fair', n, by rw [e]; exact ends, by rw [e]; exact same⟩
    | @runs c s events fair e steps =>
      let turns n := ((steps n).act).choose
      have acts n : sys.act (turns n) (s n) = (events n, .next (s (n + 1))) := (steps n).act.choose_spec.2
      have reached : ∀ n, sys.after turns (sys.start c) n = .next (s n) := fun n => by
        induction n with
        | zero => exact e
        | succ n ih => rw [after, ih]; exact congrArg Prod.snd (acts n)
      exact ⟨c, turns, fair, fun n => (steps n).act.choose_spec.1, fun n => ⟨_, reached n⟩, funext fun n => by
        rw [seen, reached n]; exact (congrArg Prod.fst (acts n)).symm⟩
  · rintro ⟨first, turns, fair, fair', h⟩
    cases b with
    | stops events outcome =>
      obtain ⟨n, ends, rfl⟩ := h
      cases e : sys.start first with
      | next s =>
        rw [e] at ends
        obtain ⟨events, t, last, steps, halts, same⟩ := turns_end n turns s fair' ends
        rw [same]
        exact .stops fair e steps halts
      | halt x =>
        obtain ⟨still, same⟩ := halted (n := 0) (r := sys.start first) (turns := turns) e n
        rw [Nat.zero_add] at still same
        cases still.symm.trans ends
        rw [← e, same]
        exact .fails fair e
      | wait request w =>
        have stays : ∀ k, sys.after turns (sys.start first) k = .wait request w := fun k => by
          induction k with
          | zero => exact e
          | succ k ih => rw [after, ih]; rfl
        exact nomatch (stays n).symm.trans ends
      | impossible =>
        have stays : ∀ k, sys.after turns (sys.start first) k = .impossible := fun k => by
          induction k with
          | zero => exact e
          | succ k ih => rw [after, ih]; rfl
        exact nomatch (stays n).symm.trans ends
    | runs events =>
      obtain ⟨reached, rfl⟩ := h
      let s n := (reached n).choose
      have at_ n : sys.after turns (sys.start first) n = .next (s n) := (reached n).choose_spec
      refine .runs s _ fair (at_ 0) fun n => act_step (fair' n) ?_
      have h := at_ (n + 1)
      rw [after, at_ n] at h
      exact Prod.ext (by show _ = (sys.move _ _).1; rw [at_ n]; rfl) h

def Live (sys : System S) (ok : Choice → Prop) : Prop :=
  ∀ s, ∃ t, Turn.Ok ok t ∧ ((∃ event u, sys.act t s = (event, .next u)) ∨ ∃ event outcome, sys.act t s = (event, .halt outcome))

theorem Steps.trans {s t u : S} {a b : List Event} (h : sys.Steps ok s a t) (k : sys.Steps ok t b u) : sys.Steps ok s (a ++ b) u := by
  induction h with
  | refl => exact k
  | cons first _ ih => rw [List.append_assoc]; exact .cons first (ih k)

theorem Steps.then_runs {s t : S} {a : List Event} (h : sys.Steps ok s a t) : ∀ {st : Nat → S} {events : Nat → Option Event}, st 0 = t →
    (∀ n, sys.Step ok (st n) (events n) (st (n + 1))) →
    ∃ (st' : Nat → S) (events' : Nat → Option Event), st' 0 = s ∧ (∀ n, sys.Step ok (st' n) (events' n) (st' (n + 1))) ∧ ∃ n, eventsBefore events' n = a := by
  induction h with
  | refl => intro st events z steps; exact ⟨st, events, z, steps, 0, rfl⟩
  | @cons s event u _ _ first _ ih =>
    intro st events z steps
    obtain ⟨st', events', z', steps', n, same⟩ := ih z steps
    refine ⟨fun | 0 => s | n + 1 => st' n, fun | 0 => event | n + 1 => events' n, rfl, ?_, n + 1, ?_⟩
    · intro n
      cases n with
      | zero => show sys.Step ok s event (st' 0); rw [z']; exact first
      | succ n => exact steps' n
    · rw [eventsBefore_shift]
      exact congrArg _ same

theorem run_goes_on (live : sys.Live ok) {c : Choice} {s t : S} {events : List Event} (fair : ok c) (start : sys.start c = .next s)
    (steps : sys.Steps ok s events t) : ∃ b, sys.Behaves ok b ∧ b.StartsWith events := by
  by_cases ends : ∃ more u last outcome, sys.Steps ok t more u ∧ sys.Halts ok u last outcome
  · obtain ⟨more, u, last, outcome, rest, halts⟩ := ends
    exact ⟨_, .stops fair start (steps.trans rest) halts, more ++ last, List.append_assoc ..⟩
  · have onward : ∀ x : { x // ∃ more, sys.Steps ok t more x }, ∃ event, ∃ y : { x // ∃ more, sys.Steps ok t more x }, sys.Step ok x.1 event y.1 := by
      rintro ⟨x, more, there⟩
      obtain ⟨turn, ok', ⟨event, u, e⟩ | ⟨event, outcome, e⟩⟩ := live x
      · exact ⟨event, ⟨u, _, there.trans (.cons (act_step ok' e) .refl)⟩, act_step ok' e⟩
      · exact absurd ⟨more, x, _, outcome, there, act_halts ok' e⟩ ends
    let st : Nat → { x // ∃ more, sys.Steps ok t more x } := fun n => Nat.rec ⟨t, [], .refl⟩ (fun _ x => (onward x).choose_spec.choose) n
    obtain ⟨st', events', z, runs, n, same⟩ := steps.then_runs (st := fun n => (st n).1) (events := fun n => (onward (st n)).choose) rfl
      fun n => (onward (st n)).choose_spec.choose_spec
    exact ⟨_, .runs st' events' fair (z ▸ start) runs, n, same⟩

end System

structure ByPlacement {S : Type} (sys : System S) : Prop where
  start : ∀ {a b}, Placed a b → sys.start a = sys.start b
  step : ∀ {a b}, Placed a b → ∀ s, sys.step a s = sys.step b s
  resume : ∀ a b s request reply, sys.resume a s request reply = sys.resume b s request reply

theorem ByPlacement.one_turn {S : Type} {sys : System S} (by_ : ByPlacement sys) {t u : Turn} (h : Placed t.now u.now) {s : S}
    {before : List Event} {answer : Nat → Reply} (ht : System.Replies (before ++ (sys.act t s).1.toList) answer)
    (hu : System.Replies (before ++ (sys.act u s).1.toList) answer) : sys.act t s = sys.act u s := by
  unfold System.act at ht hu ⊢
  rw [← by_.step h] at hu ⊢
  split
  next request w e =>
    rw [e] at ht hu
    have replies : t.reply = u.reply := (ht before.length _ (by simp; rfl)).trans (hu before.length _ (by simp; rfl)).symm
    rw [replies, by_.resume t.later u.later]
  next => rfl

theorem ByPlacement.settles {S : Type} {sys : System S} (by_ : ByPlacement sys) {first second : Choice} {ts us : Nat → Turn}
    {answer : Nat → Reply} {m m' : Behaviour} (start : Placed first second) (each : ∀ n, Placed (ts n).now (us n).now)
    (hm : sys.Follows first ts m) (hm' : sys.Follows second us m') (am : m.Answers answer) (am' : m'.Answers answer) : m = m' := by
  have same n := System.same_turns (by_.start start) (fun n _ _ => by_.one_turn (each n)) n
    (System.Follows.answers hm am n) (System.Follows.answers hm' am' n)
  refine System.follows_one hm ?_
  cases m' with
  | stops events outcome =>
    obtain ⟨n, ends, rfl⟩ := hm'
    exact ⟨n, (same n).1.trans ends, (same n).2.symm⟩
  | runs events =>
    obtain ⟨goes, rfl⟩ := hm'
    refine ⟨fun n => (goes n).imp fun _ e => (same n).1.trans e, funext fun n => ?_⟩
    have more := (same (n + 1)).2
    rw [eventsBefore, eventsBefore, (same n).2] at more
    exact (toList_one (List.append_cancel_left more)).symm

end Martel.Semantics
