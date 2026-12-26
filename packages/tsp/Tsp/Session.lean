import Tsp.Wire
import Tsp.Flow
import Tsp.Node

namespace Tsp

structure Session where
  surface : String
  flow : Flow
  shown : Tree
  focus : Option String := none
  epoch : Nat := 0
  top : Option String := none
  stale : List String := []

def View.top (v : View) (epoch : Nat) (top : Option String) : Option String :=
  (v.past.older.head?.map (·.id)) <|> (if v.past.epoch == epoch then top else none) <|>
    if v.past.settled == 0 then none else ((v.tree "").region "main").head?.map (·.id)

namespace Session

def start (surface : String) (credits : Nat) : Session :=
  { surface, flow := .start credits, shown := .mk surface "col" [] [] }

def changes (s : Session) (view : View) : List Json :=
  let next := view.tree s.surface
  let same := view.past.epoch == s.epoch
  let start := if same || s.shown.children.all (·.id != "main") then #[] else #[Tree.op "del" "main" []]
  let live := next.region "main"
  let before := (if same then s.top else none) <|> (live.head?.map (·.id))
  s.stale.map (Tree.op "del" · []) ++ (Tree.diff start next (if same then s.shown else s.shown.without "main")).toList ++
    view.past.older.flatMap (fun t =>
      [Tree.op "add" t.id [.str "main", enc before, t.wire], Tree.op "settle" t.id []]) ++
    (live.take view.past.settled).map (fun t => Tree.op "settle" t.id []) ++
    if view.focus == s.focus then [] else [.arr [.str "focus", enc view.focus]]

def flush (s : Session) (view : View) : Session × Option Json :=
  match s.changes view with
  | [] => (s, none)
  | ops =>
    match s.flow.take with
    | none => (s, none)
    | some (n, flow) =>
      ({ s with flow, shown := (view.tree s.surface).under "main" (·.drop view.past.settled)
                focus := view.focus, epoch := view.past.epoch, top := view.top s.epoch s.top, stale := [] },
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
