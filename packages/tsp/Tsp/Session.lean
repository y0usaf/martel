import Tsp.Wire
import Tsp.Flow
import Tsp.Node

namespace Tsp

structure Session where
  surface : String
  flow : Flow
  shown : Tree
  focus : Option String := none
  past : Nat × Nat := (0, 0)

namespace Session

def start (surface : String) (credits : Nat) : Session :=
  { surface, flow := .start credits, shown := .mk surface "col" [] [] }

def changes (s : Session) (view : View) : List Json :=
  let next := view.tree s.surface
  let kept := view.past.epoch == s.past.1
  let since := if kept then s.past.2 - view.past.first else 0
  let fresh := (view.past.trees.extract since view.past.trees.size).toList
  let start := if kept || s.shown.children.all (·.id != "main") then #[] else #[Tree.op "del" "main" []]
  let shown := if kept then s.shown else s.shown.without "main"
  (Tree.diff start (if fresh.isEmpty then next else next.grow "main" fresh) shown).toList ++
    fresh.map (fun t => Tree.op "settle" t.id []) ++
    if view.focus == s.focus then [] else [.arr [.str "focus", enc view.focus]]

def flush (s : Session) (view : View) : Session × Option Json :=
  match s.changes view with
  | [] => (s, none)
  | ops =>
    match s.flow.take with
    | none => (s, none)
    | some (n, flow) =>
      ({ s with flow, shown := view.tree s.surface, focus := view.focus
                past := (view.past.epoch, view.past.count) },
        some (.obj [("sf", .str s.surface), ("s", enc n), ("ops", .arr ops)]))

def ack (s : Session) (n : Nat) : Session := { s with flow := s.flow.ack n }

theorem frame_needs_credit (s : Session) (view : View) (h : (s.flush view).2.isSome) :
    s.flow.inFlight < s.flow.credits ∧ (s.flush view).1.flow.sent = s.flow.sent + 1 := by
  unfold flush at h ⊢
  split
  · rename_i heq
    simp [heq] at h
  · rename_i heq
    split
    · rename_i hn
      simp [hn] at h
    · rename_i ht
      have := Flow.take_needs_credit ht
      exact ⟨this.1, this.2.1⟩

theorem silent_keeps_flow (s : Session) (view : View) (h : (s.flush view).2 = none) :
    (s.flush view).1 = s := by
  unfold flush at h ⊢
  split
  · rfl
  · split
    · rfl
    · rename_i ht
      simp [ht] at h

end Session

end Tsp
