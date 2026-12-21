import Tsp

namespace Tsp.Demo

structure Job where
  name : String
  load : Nat
  held : Bool := false

inductive Sheet where
  | none
  | remove (name : String)

structure State where
  jobs : List Job
  selected : String := "alpha"
  filter : Field := {}
  typing : Bool := false
  live : Bool := true
  beats : Nat := 0
  history : List Nat := []
  clock : Option Sys.Proc := none
  said : String := ""
  sheet : Sheet := .none
  problem : String := ""

def initial : State where
  jobs := [⟨"alpha", 18, false⟩, ⟨"bravo", 64, false⟩, ⟨"charlie", 91, false⟩, ⟨"delta", 40, true⟩]

def shown (s : State) : List Job := s.jobs.filter fun j => j.name.contains s.filter.text

def limits : Node.Thresholds := { warn := .ratio 60 100, bad := .ratio 85 100 }

def standing (j : Job) : Tone × String :=
  if j.held then (.muted, "held")
  else if j.load ≥ 85 then (.error, "near limit")
  else if j.load ≥ 60 then (.warning, "busy")
  else (.success, "ready")

def jobRow (j : Job) : Node.Row where
  id := j.name
  cells := [
    ("name", .mark j.name (dot := some (standing j).1)),
    ("load", .meter (.ratio j.load 100) (thresholds := limits)),
    ("percent", styled [.mono] s!"{j.load}%"),
    ("state", styled [.muted] (standing j).2),
    ("act", .button (if j.held then "Resume" else "Hold") "hold")]

def columns : List Node.Column := [
  { id := "name", head := "Job", grow := some 1 }, { id := "load", head := "Load", grow := some 2 },
  { id := "percent", align := some .end, mono := true }, { id := "state", head := "State" },
  { id := "act" }]

def average (s : State) : Nat :=
  (s.jobs.foldl (fun n j => n + j.load) 0) / max 1 s.jobs.length

def sheet : Sheet → List Node
  | .none => []
  | .remove name => [
    (Node.overlay [.text s!"{name} leaves the list. Nothing else changes."]
      (head := s!"Remove {name}?") (size := some .sm)
      (foot := some (.row [.button "Cancel" "cancel" (keys := ["esc"]) (variant := some .quiet),
        .button "Remove" "confirm" (keys := ["enter"]) (variant := some .danger)]
        (gap := some .sm) (justify := some .end)))).key "remove"]

def view (s : State) : View where
  main := [
    (Node.row [
      (Node.text (styled [.title] "Jobs" ++ styled [.muted] s!"  {s.jobs.length} running")).grow,
      .button (if s.live then "Pause" else "Resume") "live" (keys := ["p"])
        (icon := some (if s.live then .pause else .play)),
      .button "Ask" "ask" (keys := ["a"]) (variant := some .primary) (busy := s.clock.isSome)]
      (gap := some .sm) (align := some .center)).key "head",
    (Node.input s.filter (placeholder := some "Filter jobs") (icon := some .search) (keys := ["/"])
      (clear := !s.filter.text.isEmpty)).key "filter",
    (Node.table columns ((shown s).map jobRow) (selected := some s.selected) (selectable := true)
      (empty := some "No job matches")).key "jobs",
    (Node.card [
      Node.chart .bars (s.history.reverse.map fun (n : Nat) => { value := n }) (max := some 100)
        (size := some .sm) (summary := some s!"average load {average s}%")]
      (head := some "Load") (detail := some s!"{s.beats} updates") (icon := some .activity)).key "load"] ++
    (if s.said.isEmpty then [] else
      [((Node.card [.text (styled [.mono] s.said)] (head := some "Answer")
        (status := some .done)).tone .success).key "said"]) ++
    (if s.problem.isEmpty then [] else [((Node.card [.text s.problem] (head := some "Problem")).tone .error).key "problem"])
  dock := [
    (Node.row [.kbd ["up"], .kbd ["down"], .text (styled [.muted] "select"), .kbd ["h"],
      .text (styled [.muted] "hold"), .kbd ["delete"], .text (styled [.muted] "remove"), .kbd ["q"],
      .text (styled [.muted] "quit")] (gap := some .sm) (align := some .center)).key "keys"]
  layer := sheet s.sheet
  focus := if s.typing then some "main.filter" else none

def beat (s : State) : State :=
  let jobs := s.jobs.zipIdx.map fun (j, i) =>
    if j.held then j else { j with load := (j.load + 3 + 2 * i) % 100 }
  let s := { s with jobs, beats := s.beats + 1 }
  { s with history := (average s :: s.history).take 32 }

def move (s : State) (down : Bool) : State :=
  let names := (shown s).map (·.name)
  let at_ := (names.idxOf? s.selected).getD 0
  let to := if down then min (at_ + 1) (names.length - 1) else at_ - 1
  { s with selected := names.getD to s.selected }

def hold (s : State) (name : String) : State :=
  { s with jobs := s.jobs.map fun j => if j.name == name then { j with held := !j.held } else j }

def remove (s : State) (name : String) : State :=
  { s with jobs := s.jobs.filter (·.name != name), sheet := .none }

def ask (s : State) : IO State := do
  if s.clock.isSome then return s
  try
    let proc ← Sys.start "sh" #["-c", "sleep 1; printf 'hello from a child process'"]
    pure { s with clock := some proc, said := "" }
  catch e => pure { s with problem := toString e }

def confirm (s : State) : State := match s.sheet with
  | .remove name => remove s name
  | .none => s

def press (s : State) (k : Key) : IO (Option State) := do
  match s.sheet with
  | .remove _ => pure <| some <| match k.name with
    | "enter" => confirm s
    | "escape" => { s with sheet := .none }
    | _ => s
  | .none =>
    if s.typing then
      if k.name == "escape" || k.name == "enter" then return some { s with typing := false }
      return some { s with filter := (s.filter.key k).getD s.filter }
    match k.name with
    | "q" => pure none
    | "up" => pure (some (move s false))
    | "down" => pure (some (move s true))
    | "/" => pure (some { s with typing := true })
    | "h" => pure (some (hold s s.selected))
    | "p" => pure (some { s with live := !s.live })
    | "a" => some <$> ask s
    | "delete" | "backspace" => pure (some { s with sheet := .remove s.selected })
    | _ => pure (some s)

def act (s : State) (name : String) (item : String) : IO State := do
  match name with
  | "hold" => pure (hold s item)
  | "live" => pure { s with live := !s.live }
  | "ask" => ask s
  | "clear" => pure { s with filter := {} }
  | "cancel" => pure { s with sheet := .none }
  | "confirm" => pure (confirm s)
  | _ => pure s

def update (s : State) : Event → IO (Option State)
  | .tick => pure (some (beat s))
  | .key k => press s k
  | .action _ name _ item => some <$> act s name item
  | .select _ item => pure (some { s with selected := item, typing := false })
  | .focus _ => pure (some { s with typing := true })
  | .data _ bytes => pure (some { s with said := s.said ++ (String.fromUTF8? bytes).getD "" })
  | .closed _ => do
    if let some p := s.clock then let _ ← p.finish
    pure (some { s with clock := none })
  | .error message => pure (some { s with problem := message })
  | e => pure (some { s with filter := (s.filter.update "main.filter" e).getD s.filter })

def app : App State where
  name := "tsp-demo"
  title := "Jobs"
  view := view
  update := update
  tick s := if s.live then some 1000 else none
  fds s := (s.clock.map (·.fd)).toList

end Tsp.Demo

def main (args : List String) : IO UInt32 := do
  let start := Tsp.Demo.beat Tsp.Demo.initial
  let symbols := if args.contains "--ascii" then Tsp.Symbols.ascii else .unicode
  if args.contains "--plain" || (← Tsp.Demo.app.run (pure start)).isNone then
    IO.print ((Tsp.Demo.view start).plain symbols)
  return 0
