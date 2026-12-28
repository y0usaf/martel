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

def role (name : String) (n : Node) : Node := n.add [("role", .str name)]
def anchored (to : Json) (n : Node) : Node := n.add [("anchor", to)]
def took (ms : Option Nat) (n : Node) : Node := n.add (opt "took" ms)
def startedAt (ms : Nat) (n : Node) : Node := n.add [("at", enc ms)]
def preview (lines : Nat) (n : Node) : Node := n.add [("preview", .obj [("lines", enc lines)])]
def previewBody (n : Node) : Node := n.add [("preview", .str "children")]
def access (name : String) (n : Node) : Node := n.add [("access", .str name)]
def wrapWords (n : Node) : Node := n.add [("wrap", .str "word")]
def exited (code : Nat) (n : Node) : Node := n.add [("exit", enc code)]
def shrink (share : Nat) (n : Node) : Node := n.add [("shrink", enc share)]
def numbered (path : String) (n : Node) : Node := n.add [("path", .str path), ("numbers", .bool true)]
def arriving (n : Node) : Node := n.add [("stream", .bool true)]
def aged (ms : Nat) (n : Node) : Node := n.add [("age", enc ms)]
def noWrap (n : Node) : Node := n.add [("wrap", .str "none")]
def hostChips (names : List String) (n : Node) : Node := n.add [("hostChips", enc names)]

def composerPart (part : String) (n : Node) : Node := n.add [("composerPart", .str part)]
def headed (n head : Node) : Node := n.slot "head" (some head)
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

def attachment (name : String) (variant : Option String := none) (blob : Option Blob := none)
    (path : Option String := none) (size : Option Nat := none) (removable : Bool := false) : Node :=
  make "attachment" ([("name", .str name)] ++ opt "variant" variant ++
    (blob.map fun b => ("blob", .str b.id)).toList ++ opt "path" path ++ opt "size" size ++
    flag "removable" removable)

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
    (keys : List String := []) (clear secret : Bool := false) (prompt : Option String := none) : Node :=
  make "input" ([("text", .str f.text), ("cursor", enc f.offset)] ++ opt "placeholder" placeholder ++
    opt "icon" icon ++ some1 "keys" keys ++ flag "clear" clear ++ flag "secret" secret ++
    opt "prompt" prompt)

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

def burst (t : Tone) : Node := make "spinner" [("style", .str "starburst"), ("tone", enc t)]

def shimmer (t : Text) (low mid high : Token) : Node :=
  make "shimmer" [("spans", enc t.spans), ("mode", .str "classic"),
    ("palette", .obj [("low", .str low.word), ("mid", .str mid.word), ("high", .str high.word)])]

def spinner (label : Option Text := none) : Node := make "spinner" (opt "label" label)

def elapsed (ms : Nat) (stopped : Option Nat := none) (format : Option ElapsedFormat := none) : Node :=
  make "elapsed" ([("age", enc ms)] ++ opt "stopped" stopped ++ opt "format" format)

def code (source : String) (lang : Option String := none) (wrap : Bool := false) : Node :=
  make "code" ([("text", .str source)] ++ opt "lang" lang ++ flag "wrap" wrap)

def ansi (output : String) (follow : Bool := false) : Node :=
  make "ansi" ([("text", .str output)] ++ flag "follow" follow)

structure ShellRun where
  node : String
  state : String
  active : Bool := false
  endedNs : Option Nat := none
  steps : Option Nat := none

instance : Enc ShellRun where
  enc r := .obj ([("active", .bool r.active), ("state", .str r.state)] ++ opt "executedAtNs" r.endedNs ++
    opt "executionSeq" r.steps)

structure ShellPart where
  text : String
  style : String := ""
  node : String := ""
  range : Nat × Nat := (0, 0)
  run : Option ShellRun := none
  language : Option String := none
  expanded : Option String := none
  tip : Option String := none

structure ShellEffect where
  kind : String
  glyph : String
  label : String
  why : String

structure ShellRow where
  id : String
  depth : Nat
  node : String := ""
  range : Nat × Nat
  role : String
  parts : List ShellPart
  run : Option ShellRun := none
  effects : List ShellEffect := []
  label : Option String := none
  detail : Option String := none

private def runProps (r : Option ShellRun) : Props :=
  match r.map enc with | some (.obj ps) => ps | _ => []

private def named (key value : String) : Props := if value == "" then [] else [(key, .str value)]

instance : Enc ShellPart where
  enc p := .obj ([("text", .str p.text), ("range", enc [p.range.1, p.range.2])] ++ runProps p.run ++
    named "style" p.style ++ named "node" p.node ++ named "executionNode" ((p.run.map (·.node)).getD "") ++
    opt "language" p.language ++ opt "expanded" p.expanded ++ opt "tip" p.tip)

instance : Enc ShellEffect where
  enc e := .obj [("kind", .str e.kind), ("glyph", .str e.glyph), ("label", .str e.label), ("why", .str e.why)]

instance : Enc ShellRow where
  enc r := .obj ([("id", .str r.id), ("depth", enc r.depth), ("range", enc [r.range.1, r.range.2]),
    ("role", .str r.role), ("segments", enc r.parts), ("effects", enc r.effects)] ++ named "node" r.node ++
    runProps r.run ++ opt "meta" r.label ++ opt "detail" r.detail)

def shell (rows : List ShellRow) (output : String) (elapsedNs : Nat := 0) (steps : Nat := 0)
    (running : Bool := false) : Node :=
  let layers := ["color", "inline", "idioms", "effects", "unwrap"].map fun l => (l, Json.bool true)
  let preferences := Json.obj [("view", .str "pseudo"), ("layers", .obj layers), ("split", .bool false),
    ("playing", .bool false), ("speed", enc 1), ("expandedNodes", .arr [])]
  let timeline := Json.obj [("length", enc steps), ("cursor", enc steps), ("elapsedNs", enc elapsedNs),
    ("durationNs", enc elapsedNs)]
  make "shell" [("lang", .str "bash"), ("replayEpoch", enc 0), ("liveOrigin", .bool true), ("steps", .bool true),
    ("focus", .arr []), ("presentation", .obj [("preferences", preferences), ("rows", enc rows),
      ("original", .arr []), ("output", .str output), ("running", .bool running), ("executing", .bool running),
      ("watches", .arr []), ("timeline", timeline)])]

structure Hunk where
  oldStart : Nat
  newStart : Nat
  lines : List String

instance : Enc Hunk where
  enc h := .obj [("oldStart", enc h.oldStart), ("newStart", enc h.newStart), ("lines", enc h.lines)]

def diff (hunks : List Hunk) (path : Option String := none) : Node :=
  make "diff" ([("hunks", enc hunks)] ++ opt "path" path)

def tool (name title : String) (status : Status) (children : List Node := [])
    (frame : Frame := .inline) (command target href : Option String := none)
    (targetKind : Option TargetKind := none) (detail : List String := [])
    (collapsed : Option Bool := none) : Node :=
  make "tool" ([("name", .str name), ("title", .str title), ("status", enc status), ("frame", enc frame),
    ("collapsible", .bool collapsed.isSome)] ++ opt "collapsed" collapsed ++ opt "command" command ++
    opt "target" target ++ opt "targetKind" targetKind ++ opt "href" href ++ some1 "meta" detail) children

def editor (f : Field) (placeholder : Option Text := none) (maxLines : Option Nat := none) : Node :=
  make "editor" ([("text", .str f.text), ("cursor", enc f.offset)] ++ opt "placeholder" placeholder ++
    opt "maxLines" maxLines)

def effort (level : String) (levels : List String) : Node :=
  make "effort" [("level", .str level), ("levels", enc levels)]

def status (children : List Node) (transparent : Bool := false) : Node :=
  make "status" (flag "transparent" transparent) children

def seg (t : Text) (icon : Option Icon := none) (priority : Nat := 0) : Node :=
  make "seg" ([("spans", enc t.spans), ("priority", enc priority)] ++ opt "icon" icon)

structure Mark where
  text : String
  seed : String
  icon : Option String := none

instance : Enc Mark where
  enc m := .obj ([("text", .str m.text), ("seed", .str m.seed)] ++ opt "icon" m.icon)

structure Scope where
  id : String
  label : String
  mark : Option Mark := none
  count : Option Nat := none
  icon : Option Icon := none
  group : Option String := none

instance : Enc Scope where
  enc s := .obj ([("id", .str s.id), ("label", .str s.label)] ++ opt "icon" s.icon ++ opt "mark" s.mark ++
    opt "group" s.group ++ opt "count" s.count)

structure FactColumn where
  id : String
  format : FactFormat := .text
  head : Option String := none
  priority : Option Nat := none

instance : Enc FactColumn where
  enc c := .obj ([("id", .str c.id), ("format", enc c.format)] ++ opt "head" c.head ++
    opt "priority" c.priority)

structure Entry where
  id : String
  label : String
  mark : Option Mark := none
  mono : Bool := false
  facts : List (String × Json) := []
  badges : List (String × Tone) := []
  title : Option String := none
  detail : Option Text := none
  icon : Option Icon := none

instance : Enc Entry where
  enc e := .obj ([("id", .str e.id), ("label", .str e.label)] ++ opt "mark" e.mark ++ flag "mono" e.mono ++
    (if e.facts.isEmpty then [] else [("facts", .obj e.facts)]) ++
    (if e.badges.isEmpty then [] else
      [("badges", .arr (e.badges.map fun (t, tone) => .obj [("text", .str t), ("tone", enc tone)]))]) ++
    opt "title" e.title ++ opt "detail" e.detail ++ opt "icon" e.icon)

structure EntryGroup where
  id : String
  label : Option String := none
  entries : List String

def EntryGroup.order (g : EntryGroup) : List Json :=
  (g.label.map fun l => Json.obj [("group", .str g.id), ("label", .str l),
    ("count", enc g.entries.length)]).toList ++ g.entries.map .str

structure PickerAction where
  id : String
  label : String
  keys : List String := []
  primary : Bool := false
  atEnd : Bool := false

instance : Enc PickerAction where
  enc a := .obj ([("id", .str a.id), ("label", .str a.label)] ++ some1 "keys" a.keys ++
    flag "primary" a.primary ++ flag "end" a.atEnd)

structure Level where
  label : String
  steps : List (String × String)
  value : String
  detail : Option String := none
  icon : Option Icon := none

structure Picker where
  noun : String
  query : Field := {}
  icon : Option Icon := none
  placeholder : Option String := none
  empty : Option String := none
  size : Size := .lg
  layout : PickerLayout := .rows
  search : Option PickerSearch := none
  overComposer : Bool := false
  scopes : List Scope := []
  scope : Option String := none
  columns : List FactColumn := []
  entries : List Entry
  groups : List EntryGroup
  selected : Option String := none
  current : List String := []
  level : Option Level := none
  actions : List PickerAction := []
  title : Option String := none
  side : List Node := []
  rail : Bool := true
  modal : Bool := true
  flowUp : Bool := false
  completion : Option String := none
  snug : Bool := true

def picker (p : Picker) : Node :=
  make "picker" ([("noun", .str p.noun), ("size", enc p.size), ("layout", enc p.layout),
    ("preview", .str (if p.side.isEmpty then "none" else "side")), ("query", .str p.query.text),
    ("cursor", enc p.query.offset), ("items", enc p.entries),
    ("order", .arr (p.groups.flatMap EntryGroup.order)), ("total", enc p.entries.length)] ++
    opt "icon" p.icon ++ opt "placeholder" p.placeholder ++ opt "empty" p.empty ++ opt "search" p.search ++
    (if p.overComposer then [("anchor", .str "composer")] else []) ++
    (if p.modal then [] else [("modal", .bool false)]) ++
    (if p.snug then [("density", .str "snug")] else []) ++
    (if p.flowUp then [("flow", .str "up")] else []) ++ opt "completion" p.completion ++
    (if p.scopes.isEmpty then [] else ("scopes", enc p.scopes) :: (if p.rail then [("scopeStyle", .str "rail")] else [])) ++
    opt "scope" p.scope ++ some1 "columns" p.columns ++ opt "selected" p.selected ++
    some1 "current" p.current ++ opt "level" (p.level.map fun l => Json.obj ([("label", .str l.label), ("value", .str l.value),
      ("steps", .arr (l.steps.map fun s => .obj [("id", .str s.1), ("label", .str s.2)]))] ++
      opt "detail" l.detail ++ opt "icon" l.icon)) ++ some1 "actions" p.actions ++ opt "title" p.title) p.side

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

structure Past where
  epoch : Nat := 0
  older : List Tree := []
  settled : Nat := 0

structure View where
  main : List Node
  past : Past := {}
  dock : List Node := []
  layer : List Node := []
  focus : Option String := none

def View.regions (v : View) : List Tree :=
  [("main", v.past.epoch != 0, v.main), ("dock", false, v.dock), ("layer", false, v.layer)].filterMap
    fun (id, always, nodes) =>
      if nodes.isEmpty && !always then none
      else some (.mk id "col" [] (Node.trees id {} 0 nodes))

def View.tree (surface : String) (v : View) : Tree := .mk surface "col" [] v.regions

end Tsp
