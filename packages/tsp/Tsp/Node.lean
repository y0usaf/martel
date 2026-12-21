import Tsp.Words
import Tsp.Tree
import Tsp.Blob
import Tsp.Input

namespace Tsp

structure Span where
  text : String
  style : List Token := []
  href : Option String := none

instance : Enc Span where
  enc s := .obj ([("t", .str s.text)] ++
    (if s.style.isEmpty then [] else [("s", .str (" ".intercalate (s.style.map Token.word)))]) ++
    opt "href" s.href)

structure Text where
  spans : List Span

instance : Coe String Text := ⟨fun s => ⟨[{ text := s }]⟩⟩
instance : Append Text := ⟨fun a b => ⟨a.spans ++ b.spans⟩⟩

def styled (style : List Token) (text : String) : Text := ⟨[{ text, style }]⟩

def linked (href text : String) : Text := ⟨[{ text, href := some href }]⟩

instance : Enc Text where
  enc t := match t.spans with
    | [] => .str ""
    | [{ text, style := [], href := none }] => .str text
    | spans => enc spans

inductive Node where
  | private mk (kind : String) (key : Option String) (props : Props)
      (refs : List (String × String)) (children : List Node)

namespace Node

private def make (kind : String) (props : Props) (children : List Node := []) : Node :=
  .mk kind none props [] children

private def add (more : Props) : Node → Node
  | mk kind key props refs children => mk kind key (props ++ more) refs children

private def refer (prop : String) (child : Option String) : Node → Node
  | mk kind key props refs children =>
    mk kind key props (refs ++ (child.map fun c => (prop, c)).toList) children

private def act (gesture : String) (value : Json) : Node → Node
  | mk kind key props refs children =>
    let old := match props.lookup "actions" with
      | some (.obj l) => l
      | _ => []
    mk kind key (props.filter (·.1 != "actions") ++ [("actions", .obj (old ++ [(gesture, value)]))])
      refs children

def key (k : String) : Node → Node
  | mk kind _ props refs children => mk kind (some k) props refs children

private def slot (name : String) (child : Option Node) (n : Node) : Node :=
  match child with
  | none => n
  | some c => match n with
    | mk kind key props refs children =>
      mk kind key props (refs ++ [(name, name)]) (children ++ [c.key name])

def tone (t : Tone) (n : Node) : Node := n.add [("tone", enc t)]
def tooltip (s : String) (n : Node) : Node := n.add [("title", .str s)]
def aria (s : String) (n : Node) : Node := n.add [("aria", .str s)]
def grow (share : Dec := 1) (n : Node) : Node := n.add [("grow", enc share)]
def hidden (n : Node) : Node := n.add [("hidden", .bool true)]
def maxLines (lines : Nat) (n : Node) : Node :=
  n.add [("max", .obj [("h", .str s!"{lines}lines")])]
def click (action : String) (n : Node) : Node := n.act "click" (.str action)
def doubleClick (action : String) (n : Node) : Node := n.act "dblclick" (.str action)
def menu (actions : List String) (n : Node) : Node := n.act "menu" (enc actions)
def draggable (action : String) (n : Node) : Node := n.add [("drag", .str action)]

def col (children : List Node) (gap : Option Gap := none) (align : Option Align := none)
    (justify : Option Justify := none) : Node :=
  make "col" (opt "gap" gap ++ opt "align" align ++ opt "justify" justify) children

def row (children : List Node) (gap : Option Gap := none) (align : Option Align := none)
    (justify : Option Justify := none) (wrap : Bool := false) : Node :=
  make "row" (opt "gap" gap ++ opt "align" align ++ opt "justify" justify ++ flag "wrap" wrap) children

private def folding (collapsed : Option Bool) : Props :=
  if collapsed.isSome then ("collapsible", .bool true) :: opt "collapsed" collapsed else []

def card (children : List Node) (head : Option Text := none) (icon : Option Icon := none)
    (detail : Option Text := none) (ending : Option Node := none) (status : Option Status := none)
    (collapsed : Option Bool := none) (selected : Bool := false) : Node :=
  (make "card" (opt "head" head ++ opt "icon" icon ++ opt "meta" detail ++ opt "status" status ++
    folding collapsed ++ flag "selected" selected) children).slot "end" ending

def section_ (children : List Node) (head : Option Text := none)
    (collapsed : Option Bool := none) : Node :=
  make "section" (opt "head" head ++ folding collapsed) children

def scroll (children : List Node) (gap : Option Gap := none) (stickToEnd : Bool := false) : Node :=
  make "scroll" (opt "gap" gap ++ (if stickToEnd then [("stick", .str "end")] else [])) children

def split (children : List Node) (column : Bool := false) (shares : List Dec := []) : Node :=
  make "split" ((if column then [("dir", .str "col")] else []) ++ some1 "sizes" shares) children

def rule (label : Option Text := none) : Node := make "rule" (opt "label" label)

def spacer (size : Option Gap := none) : Node := make "spacer" (opt "size" size)

def text (t : Text) (truncate : Option Truncate := none) (lines : Option Nat := none) : Node :=
  let body : Props := match enc t with
    | .str s => [("text", .str s)]
    | spans => [("spans", spans)]
  make "text" (body ++ opt "truncate" truncate ++ opt "lines" lines)

def md (source : String) : Node := make "md" [("text", .str source)]

def kv (items : List (Text × Text)) : Node :=
  make "kv" [("items", .arr (items.map fun (k, v) => .obj [("k", enc k), ("v", enc v)]))]

structure Stat where
  label : Text
  value : Text
  sub : Option Text := none
  tone : Option Tone := none

instance : Enc Stat where
  enc s := .obj ([("label", enc s.label), ("value", enc s.value)] ++ opt "sub" s.sub ++ opt "tone" s.tone)

def stats (items : List Stat) : Node := make "stats" [("items", enc items)]

structure Thresholds where
  warn : Dec
  bad : Dec

instance : Enc Thresholds where
  enc t := .obj [("warn", enc t.warn), ("bad", enc t.bad)]

inductive Cell where
  | text (t : Text)
  | mark (t : Text) (dot : Option Tone := none) (icon : Option Icon := none)
  | meter (value : Dec) (thresholds : Option Thresholds := none) (tone : Option Tone := none)
  | badge (text : String) (tone : Option Tone := none)
  | button (text action : String) (icon : Option Icon := none)
      (variant : Option ButtonVariant := none) (disabled : Bool := false)
  | spark (values : List Dec) (tone : Option Tone := none)

instance : Coe String Cell := ⟨fun s => .text s⟩
instance : Coe Text Cell := ⟨.text⟩

instance : Enc Cell where
  enc
    | .text t => enc t
    | .mark t dot icon => .obj ([("text", enc t)] ++ opt "icon" icon ++ opt "dot" dot)
    | .meter value thresholds tone =>
      .obj [("meter", .obj ([("value", enc value)] ++ opt "thresholds" thresholds ++ opt "tone" tone))]
    | .badge text tone => .obj [("badge", .obj ([("text", .str text)] ++ opt "tone" tone))]
    | .button text action icon variant disabled =>
      .obj [("button", .obj ([("text", .str text), ("act", .str action)] ++ opt "icon" icon ++
        opt "variant" variant ++ flag "disabled" disabled))]
    | .spark values tone => .obj [("spark", .obj ([("values", enc values)] ++ opt "tone" tone))]

structure Column where
  id : String
  head : Option Text := none
  align : Option Align := none
  truncate : Option Truncate := none
  grow : Option Dec := none
  mono : Bool := false
  sortable : Bool := false

instance : Enc Column where
  enc c := .obj ([("id", .str c.id)] ++ opt "head" c.head ++ opt "align" c.align ++
    opt "truncate" c.truncate ++ opt "grow" c.grow ++ flag "mono" c.mono ++ flag "sortable" c.sortable)

structure Row where
  id : String
  cells : List (String × Cell)
  disabled : Bool := false
  menu : List String := []

instance : Enc Row where
  enc r := .obj ([("id", .str r.id), ("cells", .obj (r.cells.map fun (k, c) => (k, enc c)))] ++
    flag "disabled" r.disabled ++ some1 "menu" r.menu)

def table (cols : List Column) (rows : List Row) (selected : Option String := none)
    (selectable : Bool := false) (empty : Option Text := none)
    (sort : Option (String × Bool) := none) : Node :=
  make "table" ([("cols", enc cols), ("rows", enc rows)] ++ flag "selectable" selectable ++
    opt "selected" selected ++ opt "empty" empty ++
    opt "sort" (sort.map fun (col, up) =>
      Json.obj [("col", .str col), ("dir", .str (if up then "asc" else "desc"))]))

def badge (text : String) : Node := make "badge" [("text", .str text)]

def kbd (keys : List String) : Node := make "kbd" [("keys", enc keys)]

def icon (name : Icon) : Node := make "icon" [("name", enc name)]

def image (blob : Blob) (alt : String) (width height : Option Nat := none) : Node :=
  make "image" ([("blob", .str blob.id), ("alt", .str alt)] ++ opt "w" width ++ opt "h" height)

def item (label : Text) (detail value : Option Text := none) (icon : Option Icon := none)
    (hint : List String := []) (disabled : Bool := false) : Node :=
  make "item" ([("label", enc label)] ++ opt "detail" detail ++ opt "value" value ++ opt "icon" icon ++
    some1 "hint" hint ++ flag "disabled" disabled)

def list (items : List Node) (selected : Option String := none) (filter : String := "")
    (empty : Option Text := none) (lines : Option Nat := none) (virtual : Bool := false) : Node :=
  (make "list" ((if filter.isEmpty then [] else [("filter", .str filter)]) ++ opt "empty" empty ++
    opt "max" (lines.map fun n => Json.obj [("lines", enc n)]) ++ flag "virtual" virtual) items).refer
      "selected" selected

def tabs (items : List (String × Text)) (active : String) (variant : Option TabsVariant := none) : Node :=
  make "tabs" ([("items", .arr (items.map fun (id, label) => .obj [("id", .str id), ("label", enc label)])),
    ("active", .str active)] ++ opt "variant" variant)

def button (text : String) (action : String) (icon : Option Icon := none) (keys : List String := [])
    (variant : Option ButtonVariant := none) (pressed : Option Bool := none)
    (disabled busy : Bool := false) : Node :=
  (make "button" ([("text", .str text)] ++ opt "icon" icon ++ some1 "keys" keys ++ opt "variant" variant ++
    opt "on" pressed ++ flag "disabled" disabled ++ flag "busy" busy)).click action

def buttons (children : List Node) (variant : Option ButtonsVariant := none) : Node :=
  make "buttons" (opt "variant" variant) children

structure Choice where
  value : String
  label : Option String := none
  detail : Option String := none

instance : Enc Choice where
  enc c := .obj ([("value", .str c.value)] ++ opt "label" c.label ++ opt "detail" c.detail)

def select (options : List Choice) (value : Option String := none) (label : Option String := none)
    (variant : Option SelectVariant := none) (disabled : Bool := false) : Node :=
  make "select" ([("options", enc options)] ++ opt "value" value ++ opt "variant" variant ++
    opt "label" label ++ flag "disabled" disabled)

def switch (label : String) (on : Bool) (disabled : Bool := false) : Node :=
  make "switch" ([("label", .str label), ("on", .bool on)] ++ flag "disabled" disabled)

def slider (value max : Dec) (min : Dec := 0) (step : Option Dec := none) (label : Option String := none)
    (format : Option SliderFormat := none) (disabled : Bool := false) : Node :=
  make "slider" ([("value", enc value), ("min", enc min), ("max", enc max)] ++ opt "step" step ++
    opt "label" label ++ opt "format" format ++ flag "disabled" disabled)

def input (f : Field) (placeholder : Option Text := none) (icon : Option Icon := none)
    (keys : List String := []) (clear secret : Bool := false) : Node :=
  make "input" ([("text", .str f.text), ("cursor", enc f.offset)] ++ opt "placeholder" placeholder ++
    opt "icon" icon ++ some1 "keys" keys ++ flag "clear" clear ++ flag "secret" secret)

def field (children : List Node) (label hint error : Option Text := none) : Node :=
  make "field" (opt "label" label ++ opt "hint" hint ++ opt "error" error) children

def progress (value : Option Dec := none) (label : Option Text := none) : Node :=
  make "progress" (opt "value" value ++ opt "label" label)

def meter (value : Dec) (label total : Option Text := none) (thresholds : Option Thresholds := none)
    (style : Option MeterStyle := none) (size : Option Size := none) : Node :=
  make "meter" ([("value", enc value)] ++ opt "label" label ++ opt "thresholds" thresholds ++
    opt "style" style ++ opt "size" size ++ opt "total" total)

structure Point where
  value : Dec
  label : Option String := none
  tone : Option Tone := none

instance : Enc Point where
  enc p := .obj ([("value", enc p.value)] ++ opt "label" p.label ++ opt "tone" p.tone)

def chart (kind : ChartKind) (series : List Point) (min max : Option Dec := none)
    (size : Option Size := none) (summary : Option Text := none) (unit : Option String := none) : Node :=
  make "chart" ([("kind", enc kind)] ++ opt "size" size ++ opt "summary" summary ++
    [("series", enc series)] ++ opt "min" min ++ opt "max" max ++ opt "unit" unit)

def heatmap (cells : List (List (Option Dec))) (rows : List String := []) (max : Option Dec := none)
    (summary : Option Text := none) : Node :=
  make "chart" ([("kind", enc ChartKind.heatmap)] ++ opt "summary" summary ++ opt "max" max ++
    [("cells", enc cells)] ++ some1 "rows" rows)

def spinner (label : Option Text := none) : Node := make "spinner" (opt "label" label)

def elapsed (ms : Nat) (stopped : Option Nat := none) (format : Option ElapsedFormat := none) : Node :=
  make "elapsed" ([("age", enc ms)] ++ opt "stopped" stopped ++ opt "format" format)

def empty (title : Text) (detail : Option Text := none) (icon : Option Icon := none)
    (variant : Option EmptyVariant := none) (children : List Node := []) : Node :=
  make "empty" ([("title", enc title)] ++ opt "text" detail ++ opt "variant" variant ++
    opt "icon" icon) children

def toast (text : String) (sub : Option String := none) (ms : Option Nat := none) : Node :=
  make "toast" ([("text", .str text)] ++ opt "sub" sub ++ opt "ttl" ms)

def overlay (children : List Node) (head : Option Text := none) (icon : Option Icon := none)
    (size : Option Size := none) (side : Option Side := none) (foot : Option Node := none)
    (modal : Bool := true) : Node :=
  (make "overlay" (opt "size" size ++ flag "modal" modal ++ opt "head" head ++ opt "icon" icon ++
    opt "side" side) children).slot "foot" foot

def unique (seen : Std.HashMap String Unit) (index : Nat) (key : Option String) : String :=
  match key with
  | none => if seen.contains s!"{index}" then s!"{index}~" else s!"{index}"
  | some k => if seen.contains k then s!"{k}~{index}" else k

mutual

def tree (id : String) : Node → Tree
  | mk kind key props refs children =>
    let keyed : Props := (key.map fun k => ("key", Json.str k)).toList
    .mk id kind (keyed ++ props ++ refs.map fun (prop, child) => (prop, .str s!"{id}.{child}"))
      (trees id {} 0 children)

def trees (parent : String) (seen : Std.HashMap String Unit) (index : Nat) : List Node → List Tree
  | [] => []
  | n :: rest =>
    let name := unique seen index (match n with | mk _ key _ _ _ => key)
    tree s!"{parent}.{name}" n :: trees parent (seen.insert name ()) (index + 1) rest

end

end Node

structure View where
  main : List Node
  dock : List Node := []
  layer : List Node := []
  focus : Option String := none

def View.regions (v : View) : List Tree :=
  [("main", v.main), ("dock", v.dock), ("layer", v.layer)].filterMap fun (id, nodes) =>
    if nodes.isEmpty then none else some (.mk id "col" [] (Node.trees id {} 0 nodes))

def View.tree (surface : String) (v : View) : Tree := .mk surface "col" [] v.regions

end Tsp
