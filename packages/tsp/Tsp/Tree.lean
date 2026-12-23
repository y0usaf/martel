import Tsp.Json

namespace Tsp

inductive Tree where
  | mk (id kind : String) (props : List (String × Json)) (children : List Tree)
  deriving Inhabited

namespace Tree

def id : Tree → String
  | mk id _ _ _ => id

def kind : Tree → String
  | mk _ kind _ _ => kind

def props : Tree → List (String × Json)
  | mk _ _ props _ => props

def children : Tree → List Tree
  | mk _ _ _ children => children

mutual

def wire : Tree → Json
  | mk id kind props children =>
    let p := if props.isEmpty then [] else [("p", Json.obj props)]
    let c := if children.isEmpty then [] else [("c", Json.arr (wires children))]
    .obj ([("id", .str id), ("k", .str kind)] ++ p ++ c)

def wires : List Tree → List Json
  | [] => []
  | t :: rest => wire t :: wires rest

end

def textKinds : List String := ["text", "md", "input"]

def op (name id : String) (rest : List Json) : Json := .arr (.str name :: .str id :: rest)

def textOps (id : String) (before after : Option Json) : List Json :=
  if before == after then []
  else match before, after with
    | some (.str a), some (.str b) =>
      if a != "" && b.startsWith a then
        [op "text" id [.str "append", .str (b.drop a.length).toString]]
      else [op "text" id [.str "replace", .str b]]
    | _, some (.str b) => [op "text" id [.str "replace", .str b]]
    | _, _ => [op "set" id [.obj [("text", .null)]]]

def propOps (id kind : String) (old new : List (String × Json)) : List Json :=
  let own := fun (key : String) => textKinds.contains kind && key == "text"
  let changed := new.filter fun (k, v) => !own k && old.lookup k != some v
  let gone := old.filter fun (k, _) => !own k && (new.lookup k).isNone
  let sets := changed ++ gone.map fun (k, _) => (k, Json.null)
  (if sets.isEmpty then [] else [op "set" id [.obj sets]]) ++
    (if textKinds.contains kind then textOps id (old.lookup "text") (new.lookup "text") else [])

structure Placed where
  ops : Array Json
  next : Json
  low : Nat

abbrev Prior := Std.HashMap String (Nat × Tree)

def prior (children : List Tree) : Prior :=
  (children.zipIdx).foldl (fun m (t, i) => m.insert t.id (i, t)) {}

def deletions (old new : List Tree) : Array Json :=
  let kept : Std.HashMap String Unit := new.foldl (fun m t => m.insert t.id ()) {}
  old.foldl (fun ops t => if kept.contains t.id then ops else ops.push (op "del" t.id [])) #[]

mutual

def diff (ops : Array Json) (new old : Tree) : Array Json :=
  match new with
  | mk id kind props children =>
    let ops := ops ++ (propOps id kind old.props props).toArray ++ deletions old.children children
    (place id (prior old.children) { ops, next := .null, low := old.children.length } children).ops

def place (parent : String) (before : Prior) (start : Placed) : List Tree → Placed
  | [] => start
  | t :: rest =>
    let at_ := place parent before start rest
    let add := op "add" t.id [.str parent, at_.next, t.wire]
    match before[t.id]? with
    | none => { at_ with ops := at_.ops.push add, next := .str t.id }
    | some (i, old) =>
      if old.kind != t.kind then
        { at_ with ops := (at_.ops.push (op "del" t.id [])).push add, next := .str t.id }
      else if i < at_.low then
        { ops := diff at_.ops t old, next := .str t.id, low := i }
      else
        let ops := at_.ops.push (op "move" t.id [.str parent, at_.next])
        { at_ with ops := diff ops t old, next := .str t.id }

end

def under (region : String) (change : List Tree → List Tree) : Tree → Tree
  | mk id kind props children => mk id kind props (children.map fun
    | mk child kind props kids => mk child kind props (if child == region then change kids else kids))

def without (region : String) : Tree → Tree
  | mk id kind props children => mk id kind props (children.filter (·.id != region))

def region (name : String) (t : Tree) : List Tree :=
  ((t.children.find? (·.id == name)).map children).getD []

theorem region_without (name : String) (t : Tree) : (t.without name).region name = [] := by
  cases t with
  | mk id kind props kids =>
    have : (kids.filter (·.id != name)).find? (·.id == name) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have := (List.mem_filter.1 hx).2
      simpa using this
    simp [region, without, children, this]

theorem region_under (name : String) (change : List Tree → List Tree) (h : change [] = []) (t : Tree) :
    (t.under name change).region name = change (t.region name) := by
  cases t with
  | mk id kind props kids =>
    simp only [region, under, children]
    induction kids with
    | nil => simp [h]
    | cons kid rest ih =>
      cases kid with
      | mk child kind props kids =>
        by_cases e : child = name
        · simp [e, Tree.id, children]
        · simpa [e, Tree.id] using ih

theorem under_elsewhere (name other : String) (change : List Tree → List Tree) (h : other ≠ name) (t : Tree) :
    (t.under name change).region other = t.region other := by
  cases t with
  | mk id kind props kids =>
    simp only [region, under, children]
    induction kids with
    | nil => rfl
    | cons kid rest ih =>
      cases kid with
      | mk child kind props kids =>
        by_cases e : child = other
        · simp [e, h, Tree.id, children]
        · simpa [e, Tree.id] using ih

end Tree

end Tsp
