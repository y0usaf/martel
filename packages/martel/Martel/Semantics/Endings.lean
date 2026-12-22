import Martel.Semantics.Instr

namespace Martel.Semantics

open Martel.Ir

section
variable {R : Type} (p : Program) (files : RegFiles R)

def EndsIn (allowed : Outcome → Prop) : Nat → Result R → Prop
  | _, .halt outcome => allowed outcome
  | _, .impossible => True
  | _, .wait .. => False
  | 0, .next _ => False
  | n + 1, .next s => ∀ c, EndsIn allowed n (step p files c s)

def follow (c : Choice) : Nat → Result R → Option Outcome
  | _, .halt outcome => some outcome
  | n + 1, .next s => follow c n (step p files c s)
  | _, _ => none

variable {p files}

theorem steps_endsIn {allowed : Outcome → Prop} {s t : State R} {events last : List Event} {outcome : Outcome}
    (steps : Steps p files s events t) (halts : Halts p files t last outcome) :
    ∀ n, EndsIn p files allowed n (.next s) → events ++ last = [] ∧ allowed outcome := by
  induction steps with
  | refl =>
    intro n h
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases halts with
      | @silent c _ _ e =>
        have h := h c
        rw [e] at h
        cases n <;> exact ⟨rfl, h⟩
      | @event c _ _ _ _ _ _ e _ =>
        have h := h c
        rw [e] at h
        cases n <;> exact h.elim
  | cons first _ ih =>
    intro n h
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases first with
      | @silent c _ _ e =>
        have h := h c
        rw [e] at h
        exact ih halts n h
      | @event c _ _ _ _ _ _ e _ =>
        have h := h c
        rw [e] at h
        cases n <;> exact h.elim

theorem runs_not_endsIn {allowed : Outcome → Prop} (n : Nat) : ∀ (s : Nat → State R) (events : Nat → Option Event),
    (∀ i, Step p files (s i) (events i) (s (i + 1))) → ¬ EndsIn p files allowed n (.next (s 0)) := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih =>
    intro s events steps h
    have first := steps 0
    generalize events 0 = event at first
    cases first with
    | @silent c _ _ e =>
      have h := h c
      rw [e] at h
      exact ih (fun i => s (i + 1)) (fun i => events (i + 1)) (fun i => steps (i + 1)) h
    | @event c _ _ _ _ _ _ e _ =>
      have h := h c
      rw [e] at h
      cases n <;> exact h.elim

theorem behaves_endsIn {allowed : Outcome → Prop} {l : Launch} {n : Nat}
    (ends : ∀ c, EndsIn p files allowed n (launch p files c l)) {b : Behaviour} (h : Behaves p files l b) :
    ∃ outcome, b = .stops [] outcome ∧ allowed outcome := by
  cases h with
  | @fails c outcome e =>
    have h := ends c
    rw [e] at h
    cases n <;> exact ⟨outcome, rfl, h⟩
  | @stops c _ _ _ _ outcome e steps halts =>
    have h := ends c
    rw [e] at h
    have ⟨silent, ok⟩ := steps_endsIn steps halts n h
    exact ⟨outcome, by rw [silent], ok⟩
  | @runs c s events e steps =>
    have h := ends c
    rw [e] at h
    exact (runs_not_endsIn n s events steps h).elim

theorem follow_halts {c : Choice} {outcome : Outcome} : ∀ (n : Nat) (s : State R),
    follow p files c n (.next s) = some outcome → ∃ t, Steps p files s [] t ∧ Halts p files t [] outcome := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    have h : follow p files c n (step p files c s) = some outcome := h
    cases e : step p files c s with
    | next t =>
      rw [e] at h
      have ⟨u, steps, halts⟩ := ih t h
      exact ⟨u, .cons (.silent e) steps, halts⟩
    | halt last =>
      rw [e] at h
      have same : last = outcome := by cases n <;> exact Option.some.inj h
      exact ⟨s, .refl, .silent (same ▸ e)⟩
    | wait _ _ => rw [e] at h; cases n <;> cases h
    | impossible => rw [e] at h; cases n <;> cases h

theorem follow_behaves {c : Choice} {l : Launch} {outcome : Outcome} (n : Nat)
    (h : follow p files c n (launch p files c l) = some outcome) : Behaves p files l (.stops [] outcome) := by
  cases e : launch p files c l with
  | next s =>
    rw [e] at h
    have ⟨_, steps, halts⟩ := follow_halts n s h
    exact .stops (events := []) (last := []) e steps halts
  | halt last =>
    rw [e] at h
    have same : last = outcome := by cases n <;> exact Option.some.inj h
    exact .fails (same ▸ e)
  | wait _ _ => rw [e] at h; cases n <;> cases h
  | impossible => rw [e] at h; cases n <;> cases h

theorem endsIn_enterFrame {allowed : Outcome → Prop} {n : Nat} {c : Choice} {m : Memory} {callee : FnId} {top : Nat}
    {callers : List (Frame R)} {regs : R} (small : p.stackSize callee = 0) (known : callee.toNat < p.funcs.size)
    (full : allowed (.exhausted .stack))
    (h : ∀ base, EndsIn p files allowed n (.next ⟨m, ⟨⟨callee, 0, base, top, regs⟩, callers⟩⟩)) :
    EndsIn p files allowed n (enterFrame p c m callee top callers (.ok regs)) := by
  unfold enterFrame
  rw [ite_eq_left known, small]
  cases c.stack top callee with
  | none => cases n <;> exact full
  | some base =>
    dsimp only
    split
    · exact h base
    · cases n <;> trivial

end

end Martel.Semantics
