import Tsp

open Tsp

def limits : Node.Thresholds := { warn := 0.6, bad := 0.85 }

def nasty : String := "a;b=c;\"q\" \\ \n\t\x1b_tsp;x;\x1b\\ \x07 é 漢 🦀 \x7f"

def pixel : Blob := .ofBytes .png [1, 2, 3, 250].toByteArray

def rows (names : List String) : List Node := names.map fun (n : String) => (Node.item n).key n

def typed : Field := Field.at_ "hé🦀llo" 4

def views : List View := [
  { main := [] },
  { main := [
      .col [.text "plain", .text (styled [.strong, .error] nasty ++ "tail") (truncate := some .middle) (lines := some 2)]
        (gap := some .sm) (align := some .center),
      (Node.row [.badge "ok", (Node.badge "bad").tone .error, .kbd ["ctrl+r"], .icon .search]
        (gap := some .xs) (justify := some .between) (wrap := true)).key "r",
      .rule (some "or"), .spacer (some .lg), .md "**hi** <b>",
      .kv [("k", "v"), ("n", styled [.mono] "1.5")],
      .stats [{ label := "CPU", value := "4%", sub := some "ok", tone := some .success }]] },
  { main := [
      (Node.card [.text "body"] (head := some "Head") (icon := some .user) (detail := some "m")
        (ending := some (.button "Go" "go" (keys := ["enter"]) (variant := some .primary)))
        (status := some .running) (collapsed := some false) (selected := true)).key "c",
      .section_ [.spinner (some "wait")] (head := some "Sec") (collapsed := some true),
      .scroll [.text "in"] (gap := some .md) (stickToEnd := true),
      .split [.text "l", .text "r"] (column := true) (shares := [0.25, 0.75]),
      (Node.text "x").tooltip "tip" |>.aria "label" |>.grow |>.click "open" |>.doubleClick "run" |>.menu ["copy", "drop"]
        |>.draggable "sort" |>.maxLines 3 |>.hidden],
    dock := [.text (linked "https://example.org" "site")] },
  { main := [
      (Node.table [{ id := "a", head := some "A", align := some .end, truncate := some .end, grow := some 2, mono := true, sortable := true }, { id := "b" }]
        [{ id := "1", cells := [("a", "x"), ("b", .meter 0.5 limits (some .info))], menu := ["edit"] },
          { id := "2", cells := [("a", .mark "y" (some .success) (some .lock)), ("b", .badge "z" (some .warning))], disabled := true },
          { id := "3", cells := [("a", .button "Go" "go" (some .play) (some .quiet) true), ("b", .spark [1, 2.5, 3] (some .accent))] }]
        (selected := some "1") (selectable := true) (empty := some "none") (sort := some ("a", false))).key "t",
      (Node.list [(Node.item "One" (detail := some "d") (value := some "v") (icon := some .file) (hint := ["enter"])).key "one",
        .item "Two" (disabled := true)] (selected := some "one") (filter := "o") (empty := some "no") (lines := some 8) (virtual := true)).key "l"] },
  { main := [
      .tabs [("x", "X"), ("y", styled [.muted] "Y")] "x" (some .segmented),
      .buttons [.button "" "prev" (icon := some .rewind), .button "Play" "play" (pressed := some true) (busy := true)] (some .joined),
      .select [{ value := "a" }, { value := "b", label := some "B", detail := some "d" }] (some "b") (some "Pick") (some .quiet),
      .switch "On" false, .slider 30 100 (step := some 5) (label := some "Volume") (format := some .percent),
      .field [.input typed (placeholder := some "Name") (icon := some .key) (keys := ["/"]) (clear := true) (secret := true)]
        (label := some "L") (hint := some "H") (error := some "E"),
      .progress (some 0.25) (some "25%"), .progress,
      .meter 0.72 (label := some "72%") (total := some "200K") (thresholds := limits) (style := some .ring) (size := some .lg),
      .chart .spark [{ value := 1, label := some "a", tone := some .error }, { value := 2.5 }] (min := some 0) (max := some 5) (size := some .sm) (summary := some "s") (unit := some "%"),
      .heatmap [[some 0, some 0.5, none]] (rows := ["Mon"]) (max := some 1) (summary := some "week"),
      .elapsed 61000 (some 1000) (some .clock), .image pixel "cover" (some 4) (some 4),
      .empty "None" (some "Add one") (some .search) (some .inline) [.button "Add" "add"]],
    layer := [
      (Node.overlay [.text "sure?"] (head := some "Delete") (icon := some .trash) (size := some .sm) (side := some .right)
        (foot := some (.button "Delete" "yes" (variant := some .danger)))).key "o",
      (Node.toast "Saved" (some "now") (some 900)).tone .success] },
  { main := [.text "plain"], focus := some "main.0" },
  { main := [.text "plain text grows"] },
  { main := [.md "kind changed"] },
  { main := rows ["a", "b", "c", "d", "e"] },
  { main := rows ["e", "a", "x", "c", "d"] },
  { main := rows ["d", "c", "x", "a", "e", "b"] },
  { main := [] }]

def inputs : List (List UInt8) := [
  Input.ascii "aZ é漢🦀", [1, 3, 13, 9, 127, 0, 26], Input.ascii "\x1b[A\x1b[1;5C\x1b[3~\x1b[5;2~\x1b[Z\x1bOP\x1bx",
  Input.ascii "\x1b[97;5u\x1b[97;2u\x1b[13u\x1b[27u\x1b[32u\x1b[57414u\x1b[97:65;2u\x1b[97;1:3u\x1b[57400u",
  Input.ascii "\x1b[200~two\nlines \x1b[A\x1b[201~z", Input.ascii "\x1b[H\x1b[F\x1b[15~\x1b[24~"]

def keyJson : Item → List Json
  | .key k => [.obj ([("name", .str k.name)] ++ (if k.text.isEmpty then [] else [("text", .str k.text)]) ++
      flag "ctrl" k.ctrl ++ flag "alt" k.alt ++ flag "shift" k.shift ++ flag "meta" k.cmd)]
  | .paste t => [.obj [("name", .str "paste"), ("text", .str t)]]
  | _ => []

def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [Nat.digitChar (x.toNat / 16), Nat.digitChar (x.toNat % 16)])

def sequence : List Json := Id.run do
  let mut shown : Session := .start "app" 1000
  let mut out := []
  for v in views do
    let (next, frame) := shown.flush v
    out := out ++ [.obj [("tree", (v.tree "app").wire), ("frame", (frame.getD .null))]]
    shown := next
  out

def long : Json := .obj [("t", .str (String.join (List.replicate 400 nasty)))]

def parsed : List String := [
  "{\"a\":[1,-2.50,3e2,1.5e-3,0.1E+1],\"b\":\"\\u00e9\\ud83e\\udd80\\n\\/\",\"c\":{},\"d\":[],\"e\":null,\"f\":true}",
  " [ ] ", "[1,]", "{\"a\" 1}", "\"open", "12x"]

def report : Json := .obj [
  ("sequence", .arr sequence),
  ("keys", .arr (inputs.map fun l => .obj [("in", .str (hex l.toByteArray)),
    ("out", .arr (((Input.feed [] l.toByteArray).1.toList).flatMap keyJson))])),
  ("bytewise", .arr (inputs.map fun l => .arr
    ((l.foldl (fun (out, held) b =>
      let (items, held) := Input.feed held [b].toByteArray
      (out ++ items.toList.flatMap keyJson, held)) ([], [])).1))),
  ("chunked", .arr ([1, 7, 1000, 65536].map fun n => .obj [("limit", enc n), ("body", long),
    ("wire", .str (hex (message .frame n 5 long)))])),
  ("blob", .obj [("wire", .str (hex (blobMessage 5 9 pixel))), ("id", .str pixel.id)]),
  ("hashes", .arr ([0, 1, 55, 56, 63, 64, 65, 1000].map fun n =>
    let b := (List.replicate n (97 : UInt8)).toByteArray
    .arr [enc n, .str (Sha256.hash b), .str (base64 b)])),
  ("parsed", .arr (parsed.map fun s => .arr [.str s, ((Json.parse s).map fun j => Json.arr [j]).getD .null]))]

def checker : String := "
from importlib import import_module
sys, json, copy, hashlib, base64 = map(import_module, ('sys', 'json', 'copy', 'hashlib', 'base64'))
from tern_sdk import ui, wire
from tern_sdk.reconcile import View, reconcile
from tern_sdk.keys import KeyDecoder
r = json.load(open(sys.argv[1]))
S = ui.span
N = 'a;b=c;\"q\" \\\\ \\n\\t\\x1b_tsp;x;\\x1b\\\\ \\x07 \\u00e9 \\u6f22 \\U0001f980 \\x7f'
lim = {'warn': .6, 'bad': .85}
act = lambda name: {'click': name}
pix = hashlib.sha256(bytes([1, 2, 3, 250])).hexdigest()
items = lambda names: [ui.item(n, key=n) for n in names]
views = [
 {},
 {'main': ui.col(
   ui.col(ui.text('plain'), ui.text([S(N, 'strong error'), S('tail')], truncate='middle', lines=2), gap='sm', align='center'),
   ui.row(ui.badge('ok'), ui.badge('bad', tone='error'), ui.kbd('ctrl+r'), ui.icon('search'), gap='xs', justify='between', wrap=True, key='r'),
   ui.rule('or'), ui.spacer('lg'), ui.md('**hi** <b>'),
   ui.kv([('k', 'v'), ('n', [S('1.5', 'mono')])]),
   ui.stats([{'label': 'CPU', 'value': '4%', 'sub': 'ok', 'tone': 'success'}]))},
 {'main': ui.col(
   ui.card(ui.text('body'), head='Head', icon='user', meta='m', status='running', collapsible=True, collapsed=False, selected=True, key='c',
     end=ui.button('Go', keys=['enter'], variant='primary', actions=act('go'))),
   ui.section(ui.spinner('wait'), head='Sec', collapsible=True, collapsed=True),
   ui.scroll(ui.text('in'), gap='md', stick='end'),
   ui.split(ui.text('l'), ui.text('r'), dir='col', sizes=[.25, .75]),
   ui.text('x', title='tip', aria='label', grow=1, actions={'click': 'open', 'dblclick': 'run', 'menu': ['copy', 'drop']}, drag='sort', max={'h': '3lines'}, hidden=True)),
  'dock': ui.col(ui.text([S('site', href='https://example.org')]))},
 {'main': ui.col(
   ui.table([{'id': 'a', 'head': 'A', 'align': 'end', 'truncate': 'end', 'grow': 2, 'mono': True, 'sortable': True}, {'id': 'b'}],
     [{'id': '1', 'cells': {'a': 'x', 'b': {'meter': {'value': .5, 'thresholds': lim, 'tone': 'info'}}}, 'menu': ['edit']},
      {'id': '2', 'cells': {'a': {'text': 'y', 'dot': 'success', 'icon': 'lock'}, 'b': {'badge': {'text': 'z', 'tone': 'warning'}}}, 'disabled': True},
      {'id': '3', 'cells': {'a': {'button': {'text': 'Go', 'act': 'go', 'icon': 'play', 'variant': 'quiet', 'disabled': True}}, 'b': {'spark': {'values': [1, 2.5, 3], 'tone': 'accent'}}}}],
     selected='1', selectable=True, empty='none', sort={'col': 'a', 'dir': 'desc'}, key='t'),
   ui.list(ui.item('One', detail='d', value='v', icon='file', hint=['enter'], key='one'), ui.item('Two', disabled=True),
     selected='main.l.one', filter='o', empty='no', max={'lines': 8}, virtual=True, key='l'))},
 {'main': ui.col(
   ui.tabs([{'id': 'x', 'label': 'X'}, {'id': 'y', 'label': [S('Y', 'muted')]}], active='x', variant='segmented'),
   ui.buttons(ui.button('', icon='rewind', actions=act('prev')), ui.button('Play', on=True, busy=True, actions=act('play')), variant='joined'),
   ui.select([{'value': 'a'}, {'value': 'b', 'label': 'B', 'detail': 'd'}], value='b', label='Pick', variant='quiet'),
   ui.switch('On', on=False), ui.slider(30, min=0, max=100, step=5, label='Volume', format='percent'),
   ui.field(ui.input('h\\u00e9\\U0001f980llo', cursor=4, placeholder='Name', icon='key', keys=['/'], clear=True, secret=True), label='L', hint='H', error='E'),
   ui.progress(.25, label='25%'), ui.progress(),
   ui.meter(.72, label='72%', total='200K', thresholds=lim, style='ring', size='lg'),
   ui.chart('spark', series=[{'value': 1, 'label': 'a', 'tone': 'error'}, {'value': 2.5}], min=0, max=5, size='sm', summary='s', unit='%'),
   ui.chart('heatmap', cells=[[0, .5, None]], rows=['Mon'], max=1, summary='week'),
   ui.elapsed(61000, stopped=1000, format='clock'), ui.image(pix, alt='cover', w=4, h=4),
   ui.empty(ui.button('Add', actions=act('add')), title='None', text='Add one', icon='search', variant='inline')),
  'layer': ui.col(
   ui.overlay(ui.text('sure?'), head='Delete', icon='trash', size='sm', side='right', modal=True, key='o', foot=ui.button('Delete', variant='danger', actions=act('yes'))),
   ui.toast('Saved', sub='now', ttl=900, tone='success'))},
 {'main': ui.col(ui.text('plain'))}, {'main': ui.col(ui.text('plain text grows'))}, {'main': ui.col(ui.md('kind changed'))},
 {'main': ui.col(*items('abcde'))}, {'main': ui.col(*items('eaxcd'))}, {'main': ui.col(*items('dcxaeb'))}, {}]
fails = []
def same(name, a, b):
    if a != b: fails.append(name); print('FAIL', name, '\\n  lean  ', json.dumps(a)[:1500], '\\n  python', json.dumps(b)[:1500])
def find(n, id):
    if n['id'] == id: return n, None
    for c in n.get('c', []):
        if c['id'] == id: return c, n
        got = find(c, id)
        if got: return got
def put(doc, parent, before, node):
    c = find(doc, parent)[0].setdefault('c', [])
    c.insert(len(c) if before is None else [x['id'] for x in c].index(before), node)
def apply(doc, ops):
    for op in ops:
        kind, id = op[0], op[1]
        if kind == 'add': put(doc, op[2], op[3], copy.deepcopy(op[4]))
        elif kind == 'del': n, up = find(doc, id); up['c'].remove(n)
        elif kind == 'move': n, up = find(doc, id); up['c'].remove(n); put(doc, op[2], op[3], n)
        elif kind == 'set':
            p = find(doc, id)[0].setdefault('p', {})
            for k, v in op[2].items():
                if v is None: p.pop(k, None)
                else: p[k] = v
        elif kind == 'text':
            p = find(doc, id)[0].setdefault('p', {})
            p['text'] = op[3] if op[2] == 'replace' else p['text'] + op[3]
def tidy(n):
    return {'id': n['id'], 'k': n['k'], 'p': n.get('p') or {}, 'c': [tidy(c) for c in n.get('c', [])]}
doc = {'id': 'app', 'k': 'col'}
before = {}
used = set()
for i, (got, view) in enumerate(zip(r['sequence'], views, strict=True)):
    trees = [t.wire() for t in (View.build(view).main, View.build(view).dock, View.build(view).layer) if t is not None]
    want = {'id': 'app', 'k': 'col', 'c': trees}
    same(f'view {i}', tidy(got['tree']), tidy(want))
    ops = (got['frame'] or {}).get('ops', [])
    same(f'focus {i}', [op for op in ops if op[0] == 'focus'], {5: [['focus', 'main.0']], 6: [['focus', None]]}.get(i, []))
    plain = [op for op in ops if op[0] != 'focus']
    ref = reconcile(before, view, 'app')
    region = lambda ops: sorted(ops, key=lambda op: op[1].split('.')[0])
    if i < 9: same(f'ops {i}', region(plain), region(ref))
    else: print(f'ops {i}: lean {len(plain)}, python {len(ref)}')
    apply(doc, plain)
    same(f'applied {i}', tidy(doc), tidy(want))
    before = view
    def walk(n): used.add(n['k']); [walk(c) for c in n.get('c', [])]
    walk(want)
def keys(chunks):
    d = KeyDecoder(); return [k.to_json() for c in chunks for k in d.feed(c)]
for i, (got, single) in enumerate(zip(r['keys'], r['bytewise'])):
    raw = bytes.fromhex(got['in'])
    same(f'keys {i}', got['out'], keys([raw]))
    same(f'keys bytewise {i}', single, keys([bytes([b]) for b in raw]))
def unframe(raw):
    parts = raw.split(b'\\x1b\\\\')
    assert parts.pop() == b''
    for p in parts:
        assert p.startswith(b'\\x1b_tsp;') and b'\\x1b' not in p[1:] and b'\\x07' not in p
    return [wire.split(p[len(b'\\x1b_tsp;'):]) for p in parts]
for c in r['chunked']:
    got = unframe(bytes.fromhex(c['wire']))
    same('chunk limit', max(len(m.body) for m in got) <= c['limit'], True)
    same('chunk join', json.loads(b''.join(m.body for m in got)), c['body'])
    same('chunk params', [dict(m.params) for m in got], [{'c': '5', 'm': '1'}] * (len(got) - 1) + [{'c': '5'}] if len(got) > 1 else [{}])
got = unframe(bytes.fromhex(r['blob']['wire']))
same('blob', (base64.b64decode(b''.join(m.body for m in got)).hex(), r['blob']['id'], dict(got[0].params)['mime']), ('010203fa', pix, 'image/png'))
for n, h, b in r['hashes']:
    same(f'hash {n}', (h, b), (hashlib.sha256(b'a' * n).hexdigest(), base64.b64encode(b'a' * n).decode()))
for s, j in r['parsed']:
    try: want = [json.loads(s)]
    except ValueError: want = None
    same('parse ' + s, j, want)
print(len(views), 'views,', len(used), 'kinds:', ' '.join(sorted(used)))
print('FAILED ' + ', '.join(fails) if fails else 'oracle ok')
sys.exit(bool(fails))
"

def main (args : List String) : IO UInt32 := do
  let [sdk] := args | throw (IO.userError "usage: Oracle.lean <path to sdk/python/src>")
  IO.FS.withTempDir fun dir => do
    IO.FS.writeFile (dir / "report.json") report.render
    let child ← IO.Process.spawn
      { cmd := "python3", args := #["-c", checker, (dir / "report.json").toString]
        env := #[("PYTHONPATH", some sdk), ("PYTHONDONTWRITEBYTECODE", some "1")] }
    child.wait
