import Tsp.Node

namespace Tsp

inductive Symbols where
  | ascii
  | unicode
  deriving BEq, Inhabited

namespace Plain

def clean (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160) then ' ' else c)

def spanText : Json → String
  | .str s => clean s
  | j => clean (j.getStr "t")

def textOf : Json → String
  | .str s => clean s
  | .arr l => String.join (l.map spanText)
  | .num d => Json.renderDec d
  | _ => ""

def Props.text (p : Props) (key : String) : String := ((p.lookup key).map textOf).getD ""

def pad (s : String) (width : Nat) (right : Bool := false) : String :=
  let fill := String.ofList (List.replicate (width - s.length) ' ')
  if right then fill ++ s else s ++ fill

def words (l : List String) : String := "  ".intercalate (l.filter (!·.isEmpty))

def fraction (p : Props) (key : String) : Dec := ((p.lookup key).bind Json.dec?).getD 0

def bar (sym : Symbols) (width : Nat) (d : Dec) : String :=
  let full := min width (d.scaled width).toNat
  let (on, off) := match sym with
    | .ascii => ('#', '-')
    | .unicode => ('█', '░')
  "[" ++ String.ofList (List.replicate full on ++ List.replicate (width - full) off) ++ "]"

def levels : Symbols → List Char
  | .ascii => ['.', ':', '-', '=', '+', '*', '#', '@']
  | .unicode => ['▁', '▂', '▃', '▄', '▅', '▆', '▇', '█']

def spark (sym : Symbols) (values : List Dec) (top : Option Dec) : String :=
  let scale := values.foldl (fun s d => max s d.scale) (((top.map (·.scale))).getD 0)
  let amount := fun (d : Dec) => (d.scaled (10 ^ scale)).toNat
  let peak := max 1 ((top.map amount).getD (values.foldl (fun m d => max m (amount d)) 0))
  String.ofList (values.map fun d => (levels sym).getD (min 7 (amount d * 7 / peak)) ' ')

def cell (sym : Symbols) (j : Json) : String :=
  match j.get? "meter", j.get? "badge", j.get? "button", j.get? "spark" with
  | some m, _, _, _ =>
    let d := ((m.get? "value").bind Json.dec?).getD 0
    s!"{bar sym 10 d} {(d.scaled 100).toNat}%"
  | _, some b, _, _ => s!"({clean (b.getStr "text")})"
  | _, _, some _, _ => ""
  | _, _, _, some s =>
    spark sym ((((s.get? "values").bind Json.items?).getD []).filterMap Json.dec?) none
  | _, _, _, _ => match j.get? "text" with
    | some t => textOf t
    | none => textOf j

def table (sym : Symbols) (p : Props) : List String :=
  let cols := ((p.lookup "cols").bind Json.items?).getD []
  let rows := ((p.lookup "rows").bind Json.items?).getD []
  let body := rows.map fun r => cols.map fun c =>
    match r.get? "cells" with
    | some cells => ((cells.get? (c.getStr "id")).map (cell sym)).getD ""
    | none => ""
  let heads := cols.map fun c => ((c.get? "head").map textOf).getD ""
  let lines := if heads.all String.isEmpty then body else heads :: body
  let widths := (List.range cols.length).map fun i =>
    lines.foldl (fun w l => max w (l.getD i "").length) 0
  if rows.isEmpty then [Props.text p "empty"]
  else lines.map fun l =>
    let cells := (l.zip widths).zip cols
    (String.intercalate "  " (cells.map fun ((s, w), c) => pad s w (c.getStr "align" == "end"))).trimAsciiEnd.toString

def pairs (p : Props) : List String :=
  let items := (((p.lookup "items").bind Json.items?).getD []).map fun j =>
    ((((j.get? "k").orElse fun _ => j.get? "label").map textOf).getD "",
      (((j.get? "v").orElse fun _ => j.get? "value").map textOf).getD "")
  let w := items.foldl (fun w (k, _) => max w k.length) 0
  items.map fun (k, v) => s!"{pad k w}  {v}"

def heading (p : Props) : List String :=
  let s := words [Props.text p "head", Props.text p "meta",
    if (p.lookup "status").isSome then s!"({Props.text p "status"})" else ""]
  if s.isEmpty then [] else [s]

def leaf (sym : Symbols) (kind : String) (p : Props) : Option (List String) :=
  let t := Props.text p
  match kind with
  | "text" => some [if (p.lookup "spans").isSome then t "spans" else t "text"]
  | "md" => some ((((p.lookup "text").bind Json.str?).getD "").splitOn "\n" |>.map clean)
  | "rule" => some [words ["--", t "label", "--"]]
  | "spacer" => some [""]
  | "kv" | "stats" => some (pairs p)
  | "table" => some (table sym p)
  | "badge" => some [s!"({t "text"})"]
  | "kbd" => some [String.intercalate "+" ((((p.lookup "keys").bind Json.items?).getD []).map textOf)]
  | "icon" => some []
  | "image" => some [s!"[{t "alt"}]"]
  | "attachment" => some [s!"[{t "name"}]"]
  | "item" => some [words [t "label", t "detail", t "value"]]
  | "tabs" =>
    let active := t "active"
    some [words ((((p.lookup "items").bind Json.items?).getD []).map fun j =>
      let label := ((j.get? "label").map textOf).getD ""
      if j.getStr "id" == active then s!"[{label}]" else label)]
  | "button" => some [s!"[{t "text"}]"]
  | "input" =>
    let body := if (p.lookup "secret").isSome then "" else t "text"
    some [s!"> {if body.isEmpty then t "placeholder" else body}"]
  | "select" => some [words [t "label", t "value"]]
  | "switch" => some [s!"[{if p.lookup "on" == some (.bool true) then "x" else " "}] {t "label"}"]
  | "slider" => some [words [t "label", s!"{t "value"}/{t "max"}"]]
  | "progress" | "meter" =>
    let d := fraction p "value"
    some [words [s!"{bar sym 20 d} {(d.scaled 100).toNat}%", t "label", t "total"]]
  | "chart" =>
    let series := (((p.lookup "series").bind Json.items?).getD []).filterMap fun j =>
      (j.get? "value").bind Json.dec?
    let grid := (((p.lookup "cells").bind Json.items?).getD []).map fun r =>
      spark sym ((r.items?.getD []).map fun d => d.dec?.getD 0) (some 1)
    some ((if series.isEmpty then grid
      else [spark sym series ((p.lookup "max").bind Json.dec?)]) ++
      (if (t "summary").isEmpty then [] else [t "summary"]))
  | "spinner" => some [words [t "label", "..."]]
  | "elapsed" => some [s!"{(fraction p "age").floor.toNat / 1000}s"]
  | "toast" => some [words [t "text", t "sub"]]
  | _ => none

mutual

def lines (sym : Symbols) : Tree → List String
  | .mk _ kind p children =>
    if p.lookup "hidden" == some (.bool true) then []
    else match leaf sym kind p with
      | some l => l
      | none =>
        let below := blocks sym children
        match kind with
        | "row" | "buttons" =>
          if below.all (·.length ≤ 1) then
            let line := words (below.map (·.headD ""))
            if line.isEmpty then [] else [line]
          else below.flatten
        | "card" | "section" | "overlay" =>
          heading p ++ below.flatten.map fun l => if l.isEmpty then l else "  " ++ l
        | "list" => if children.isEmpty then [Props.text p "empty"] else below.flatten.map ("- " ++ ·)
        | "field" => (words [Props.text p "label", Props.text p "error", Props.text p "hint"]) :: below.flatten
        | "empty" => words [Props.text p "title", Props.text p "text"] :: below.flatten
        | _ => below.flatten

def blocks (sym : Symbols) : List Tree → List (List String)
  | [] => []
  | t :: rest => lines sym t :: blocks sym rest

end

end Plain

def View.plain (v : View) (sym : Symbols) : String :=
  String.join (((Plain.blocks sym ((v.tree "").under "main" (v.past.older ++ ·)).children).flatten).map (· ++ "\n"))

end Tsp
