import Tsp.Session
import linux.Sys

namespace Tsp

structure App (σ : Type) where
  name : String
  title : String := name
  font : Font := .sans
  closable : Bool := true
  inline : Option String := none
  view : σ → View
  update : σ → Event → IO (Option σ)
  tick : σ → Option Nat := fun _ => none
  fds : σ → List UInt32 := fun _ => []
  blobs : σ → List Blob := fun _ => []
  drawn : σ → σ := id
  mood : σ → String := fun _ => "idle"
  page : σ → Option View := fun _ => none
  pasteEvents : Bool := false
  adopts : List String := []
  stays : IO Bool := pure false

namespace App

structure Link where
  saved : ByteArray
  signals : UInt32
  hello : Json
  held : List UInt8
  early : Array Item

structure Live (σ : Type) where
  state : σ
  session : Session
  held : List UInt8
  limit : Nat
  chunk : Nat := 1
  due : Option Nat := none
  sent : List String := []
  mood : String := ""
  page : Option Session := none

def fuel : Nat := 1 <<< 40

def surface : String := "app"

def pageSurface : String := "page"

def limitOf (hello : Json) : Nat := match hello.getNat "apc" 65536 with
  | 0 => 65536
  | n => min n 65536

def helloBytes (name : String) : ByteArray :=
  message .query 65536 0 (.obj [("q", .str "hello"), ("v", enc [1]), ("app", .str name),
    ("features", enc ["edit"])]) ++ "\x1b[c".toUTF8

def supported : IO Bool := do
  if (← IO.getEnv "TERN_TSP") == some "0" then return false
  for name in ["TMUX", "STY", "ZELLIJ"] do
    if ((← IO.getEnv name).getD "") != "" then return false
  pure ((← Sys.isTty 0) && (← Sys.isTty 1))

def await (deadline : Nat) : Nat → List UInt8 → Array Item → IO (Option (Json × List UInt8 × Array Item))
  | 0, _, _ => pure none
  | n + 1, held, early => do
    let now ← IO.monoMsNow
    if now ≥ deadline then return none
    if (← Sys.poll [0] (some (deadline - now))).isEmpty then return none
    match ← Sys.readSome 0 with
    | .closed => pure none
    | .later => await deadline n held early
    | .data bytes =>
      let (items, held) := Input.feed held bytes
      let reply := items.findIdx? fun
        | .reply j => j.getStr "r" == "hello"
        | .da1 => true
        | _ => false
      match reply with
      | none => await deadline n held (early ++ items)
      | some i => match items[i]? with
        | some (.reply j) => pure (some (j, held, early ++ items.extract (i + 1) items.size))
        | _ => pure none

def drain : Nat → IO Unit
  | 0 => pure ()
  | n + 1 => do
    if (← Sys.poll [0] (some 50)).isEmpty then return ()
    match ← Sys.readSome 0 with
    | .data _ => drain n
    | _ => pure ()

def restore (saved : ByteArray) (signals : UInt32) : IO Unit := do
  drain 64
  Sys.setTermios 0 saved
  Sys.closeFd signals
  let _ ← Sys.maskSignals false

def connect (name : String) : IO (Option Link) := do
  if !(← supported) then return none
  let some saved ← Sys.enterRaw 0 | return none
  let signals ← Sys.signalFd
  let _ ← Sys.writeAll 1 (helloBytes name)
  match ← await ((← IO.monoMsNow) + 1000) fuel [] #[] with
  | some (hello, held, early) => pure (some { saved, signals, hello, held, early })
  | none =>
    restore saved signals
    pure none

def opening {σ : Type} (app : App σ) : Json :=
  .obj ([("id", .str surface), ("title", .str app.title)] ++ match app.inline with
    | some role => [("mode", .str "inline"), ("role", .str role)] ++ if app.adopts.isEmpty then [] else [("adopt", .bool true)]
    | none => [("mode", .str "screen"), ("closable", .bool app.closable), ("font", enc app.font)])

def sendBlobs {σ : Type} (app : App σ) (l : Live σ) : IO (Live σ) :=
  (app.blobs l.state).foldlM (init := l) fun l b => do
    if l.sent.contains b.id then return l
    let _ ← Sys.writeAll 1 (blobMessage l.limit l.chunk b)
    pure { l with sent := b.id :: l.sent, chunk := l.chunk + 1 }

def tellMood {σ : Type} (app : App σ) (l : Live σ) : IO (Live σ) := do
  let mood := app.mood l.state
  if app.inline.isNone || mood == l.mood then return l
  let bell := if mood == "done" then "\x07" else ""
  let _ ← Sys.writeAll 1 s!"{bell}\x1b]7501;state={mood}:app={app.name}\x1b\\".toUTF8
  pure { l with mood }

def closing (id : String) : ByteArray :=
  message .close 65536 0 (.obj [("id", .str id), ("keep", .bool false)])

theorem page_apart : pageSurface ≠ surface := by decide

theorem same_mood_silent {σ : Type} (app : App σ) (l : Live σ) (h : app.mood l.state = l.mood) :
    tellMood app l = pure l := by
  simp [tellMood, h]

theorem closing_names_it (id : String) (h : id = surface ∨ id = pageSurface) :
    closing id = ("\x1b_tsp;x;{\"id\":\"" ++ id ++ "\",\"keep\":false}\x1b\\").toUTF8 := by
  rcases h with rfl | rfl <;> decide +kernel

def drawPage {σ : Type} (app : App σ) (l : Live σ) : IO (Live σ) := do
  match app.page l.state, l.page with
  | none, none => pure l
  | none, some _ =>
    let _ ← Sys.writeAll 1 (closing pageSurface)
    pure { l with page := none }
  | some view, page =>
    if page.isNone then
      let role := (app.inline.map fun r => ("role", Json.str r)).toList
      let _ ← Sys.writeAll 1 (message .open l.limit l.chunk
        (.obj ([("id", .str pageSurface), ("mode", .str "screen"), ("title", .str app.title)] ++ role)))
    let (page, frame) := (page.getD (.start pageSurface l.session.flow.credits)).flush view
    if let some frame := frame then
      let _ ← Sys.writeAll 1 (message .frame l.limit (l.chunk + 1) frame)
    pure { l with page := some page, chunk := l.chunk + 2 }

theorem no_page_silent {σ : Type} (app : App σ) (l : Live σ) (h : app.page l.state = none) (none_open : l.page = none) :
    drawPage app l = pure l := by
  simp [drawPage, h, none_open]

def draw {σ : Type} (app : App σ) (l : Live σ) : IO (Live σ) := do
  let l ← drawPage app (← sendBlobs app l)
  match l.session.flush (app.view l.state) with
  | (session, none) => tellMood app { l with session }
  | (session, some frame) =>
    let _ ← Sys.writeAll 1 (message .frame l.limit l.chunk frame)
    tellMood app { l with session, chunk := l.chunk + 1, state := app.drawn l.state }

def forward {σ : Type} (app : App σ) (l : Live σ) (e : Event) : IO (Option (Live σ)) := do
  pure ((← app.update l.state e).map fun state => { l with state })

def handle {σ : Type} (app : App σ) (l : Live σ) (i : Item) : IO (Option (Live σ)) := do
  match i with
  | .key k => if k.ctrl && k.name == "c" then pure none else forward app l (.key k)
  | .paste s => forward app l (.paste s)
  | .clipboard s => forward app l (.clipboard s)
  | .event j =>
    if j.getStr "ev" == "ack" then pure (some (if j.getStr "sf" == pageSurface
      then { l with page := l.page.map (·.ack (j.getNat "s")) }
      else { l with session := l.session.ack (j.getNat "s") }))
    else match Input.event? j with
      | some e => forward app l e
      | none => pure (some l)
  | _ => pure (some l)

theorem ctrl_c_ends {σ : Type} (app : App σ) (l : Live σ) (k : Key) (h : k.ctrl = true) (c : k.name = "c") :
    handle app l (.key k) = pure none := by
  simp [handle, h, c]

theorem page_ack_stays {σ : Type} (app : App σ) (l : Live σ) (j : Json) (h : j.getStr "ev" = "ack")
    (page : j.getStr "sf" = pageSurface) :
    handle app l (.event j) = pure (some { l with page := l.page.map (·.ack (j.getNat "s")) }) := by
  simp [handle, h, page]

def handleAll {σ : Type} (app : App σ) (l : Live σ) (items : Array Item) : IO (Option (Live σ)) :=
  items.foldlM (init := some l) fun l i => match l with
    | none => pure none
    | some l => handle app l i

def receive {σ : Type} (app : App σ) (signals : UInt32) (l : Live σ) (r : Sys.Ready) :
    IO (Option (Live σ)) := do
  if r.fd == signals then return none
  match ← Sys.readSome r.fd with
  | .later => pure (some l)
  | .closed => if r.fd == 0 then pure none else forward app l (.closed r.fd)
  | .data bytes =>
    if r.fd != 0 then forward app l (.data r.fd bytes)
    else
      let (items, held) := Input.feed l.held bytes
      handleAll app { l with held } items

def ticking {σ : Type} (app : App σ) (now : Nat) (l : Live σ) : IO (Option (Live σ)) := do
  match app.tick l.state, l.due with
  | none, _ => pure (some { l with due := none })
  | some every, none => pure (some { l with due := some (now + every) })
  | some every, some due =>
    if now < due then pure (some { l with due := some (min due (now + every)) })
    else forward app { l with due := some (now + max 1 every) } .tick

def loop {σ : Type} (app : App σ) (signals : UInt32) : Nat → Live σ → IO σ
  | 0, l => pure l.state
  | n + 1, l => do
    let some l ← ticking app (← IO.monoMsNow) l | return l.state
    let l ← draw app l
    let now ← IO.monoMsNow
    let wait := l.due.map (· - now)
    let wait := if !Input.undecided l.held then wait else some (min 40 (wait.getD 40))
    let ready ← Sys.poll (0 :: signals :: app.fds l.state) wait
    let next ← if ready.isEmpty && Input.undecided l.held then do
        let (items, held) := Input.feed l.held ByteArray.empty true
        handleAll app { l with held } items
      else ready.foldlM (init := some l) fun l r => match l with
        | none => pure none
        | some l => receive app signals l r
    match next with
    | none => pure l.state
    | some l => loop app signals n l

def farewell (inline pasteEvents : Bool) : ByteArray :=
  let clear := if inline then "\x1b]7501;state=clear\x1b\\" else ""
  let off := if pasteEvents then "\x1b[?5522l\x1b[<u\x1b[?2004l" else "\x1b[<u\x1b[?2004l"
  clear.toUTF8 ++ closing surface ++ off.toUTF8

theorem farewell_bytes (inline pasteEvents : Bool) :
    farewell inline pasteEvents = ((if inline then "\x1b]7501;state=clear\x1b\\" else "") ++
      "\x1b_tsp;x;{\"id\":\"app\",\"keep\":false}\x1b\\" ++
      (if pasteEvents then "\x1b[?5522l" else "") ++ "\x1b[<u\x1b[?2004l").toUTF8 := by
  cases inline <;> cases pasteEvents <;> decide +kernel

def run {σ : Type} (app : App σ) (init : IO σ) : IO (Option σ) := do
  let some link ← connect app.name | return none
  try
    let limit := limitOf link.hello
    let modes := if app.pasteEvents then "\x1b[?2004h\x1b[>1u\x1b[?5522h" else "\x1b[?2004h\x1b[>1u"
    let _ ← Sys.writeAll 1 (message .open limit 0 app.opening ++ if app.adopts.isEmpty then modes.toUTF8 else ByteArray.empty)
    let credits := max 1 (link.hello.getNat "credits" 2)
    let after ← IO.monoMsNow
    let live : Live σ :=
      { state := ← init, held := link.held, limit
        session := if app.adopts.isEmpty then .start surface credits
          else { Session.start surface credits with stale := app.adopts, flow := .resume credits after } }
    let greeting := #[Event.theme (link.hello.getBool "dark"), .resize (link.hello.getNat "cols"), .start]
    let begun ← greeting.foldlM (init := some live) fun l e => match l with
      | none => pure none
      | some l => forward app l e
    let some live := begun | return live.state
    let some live ← handleAll app live link.early | return live.state
    let live ← draw app live
    some <$> loop app link.signals fuel live
  finally
    if ← app.stays then
      Sys.closeFd link.signals
      let _ ← Sys.maskSignals false
    else
      let _ ← Sys.writeAll 1 (farewell app.inline.isSome app.pasteEvents)
      restore link.saved link.signals

end App

end Tsp
