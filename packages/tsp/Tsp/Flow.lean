namespace Tsp

structure Flow where
  credits : Nat
  sent : Nat
  acked : Nat
  ok : acked ≤ sent ∧ sent ≤ acked + credits

namespace Flow

def start (credits : Nat) : Flow := ⟨credits, 0, 0, by omega⟩

def resume (credits after : Nat) : Flow := ⟨credits, after, after, by omega⟩

def inFlight (f : Flow) : Nat := f.sent - f.acked

def take (f : Flow) : Option (Nat × Flow) :=
  if h : f.sent < f.acked + f.credits then
    some (f.sent + 1, { f with sent := f.sent + 1, ok := by have := f.ok; omega })
  else none

def ack (f : Flow) (s : Nat) : Flow :=
  { f with acked := max f.acked (min s f.sent), ok := by have := f.ok; omega }

theorem resume_is_idle (credits after : Nat) :
    (resume credits after).inFlight = 0 ∧ (resume credits after).sent = after ∧ (resume credits after).credits = credits :=
  ⟨Nat.sub_self after, rfl, rfl⟩

theorem never_over (f : Flow) : f.inFlight ≤ f.credits := by
  have := f.ok
  unfold inFlight
  omega

theorem take_needs_credit {f g : Flow} {n : Nat} (h : f.take = some (n, g)) :
    f.inFlight < f.credits ∧ g.sent = f.sent + 1 ∧ g.credits = f.credits := by
  unfold take at h
  split at h
  · rename_i free
    cases h
    refine ⟨?_, rfl, rfl⟩
    unfold inFlight
    have := f.ok
    omega
  · cases h

end Flow

end Tsp
