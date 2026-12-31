import Tsp.Json

namespace Tsp

structure Key where
  name : String
  text : String := ""
  ctrl : Bool := false
  alt : Bool := false
  shift : Bool := false
  cmd : Bool := false
  deriving BEq, Repr, Inhabited

inductive Event where
  | start
  | tick
  | key (k : Key)
  | paste (text : String)
  | clipboard (payload : String)
  | action (id act : String) (value : Json) (item : String)
  | select (id item : String)
  | activate (id item : String)
  | change (id : String) (value : Json)
  | toggle (id : String) (collapsed : Bool)
  | focus (id : String)
  | edit (id : String) (start stop : Nat) (text : String) (cursor len : Nat)
  | theme (dark : Bool)
  | visible (shown : Bool)
  | resize (cols : Nat)
  | error (message : String)
  | gone (surface : String)
  | data (fd : UInt32) (bytes : ByteArray)
  | closed (fd : UInt32)
  deriving Inhabited

inductive Item where
  | key (k : Key)
  | paste (text : String)
  | clipboard (payload : String)
  | reply (j : Json)
  | event (j : Json)
  | da1
  | ignored
  deriving Inhabited

namespace Input

def decodeText (l : List UInt8) : String :=
  let b := l.toByteArray
  (String.fromUTF8? b).getD (String.ofList (l.map fun b => if b < 128 then Char.ofNat b.toNat else '?'))

def strip (s : List UInt8) (l : List UInt8) : Option (List UInt8) :=
  match s, l with
  | [], rest => some rest
  | _, [] => none
  | a :: s, b :: l => if a == b then strip s l else none

def until_ (stop : List UInt8) (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    match strip stop (b :: rest) with
    | some after => some (acc.reverse, after)
    | none => until_ stop (b :: acc) rest

def csiEnd (acc : List UInt8) : List UInt8 → Option (List UInt8 × UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
    if 0x40 ≤ b && b ≤ 0x7E then some (acc.reverse, b, rest) else csiEnd (b :: acc) rest

def ascii (s : String) : List UInt8 := s.toUTF8.toList

def tsp (body : List UInt8) : Item :=
  let decode := fun (l : List UInt8) => (String.fromUTF8? l.toByteArray).bind Json.parse
  match strip (ascii "tsp;r;") body with
  | some j => ((decode j).map Item.reply).getD .ignored
  | none =>
    match strip (ascii "tsp;e;") body with
    | some j => ((decode j).map Item.event).getD .ignored
    | none => .ignored

def oscEnd (acc : List UInt8) : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | 7 :: rest => some (acc.reverse, rest)
  | 27 :: 92 :: rest => some (acc.reverse, rest)
  | [27] => none
  | b :: rest => oscEnd (b :: acc) rest

def osc (body : List UInt8) : Item :=
  match strip (ascii "5522;") body with
  | some rest => .clipboard (decodeText rest)
  | none => .ignored

theorem oscEnd_stops_at_first (l : List UInt8) :
    match oscEnd [] l with
    | some (body, rest) => (l = body ++ 7 :: rest ∨ l = body ++ 27 :: 92 :: rest) ∧ 7 ∉ body ∧ ¬ [27, 92] <:+: body
    | none => 7 ∉ l ∧ ¬ [27, 92] <:+: l := by
  have from_ : ∀ acc l : List UInt8,
      match oscEnd acc l with
      | some (body, rest) => ∃ mid, body = acc.reverse ++ mid ∧
          (l = mid ++ 7 :: rest ∨ l = mid ++ 27 :: 92 :: rest) ∧ 7 ∉ mid ∧ ¬ [27, 92] <:+: mid
      | none => 7 ∉ l ∧ ¬ [27, 92] <:+: l := by
    intro acc l
    fun_induction oscEnd acc l with
    | case1 => simp
    | case2 acc rest => exact ⟨[], by simp⟩
    | case3 acc rest => exact ⟨[], by simp⟩
    | case4 => simp [List.infix_cons_iff]
    | case5 acc b rest bell st lone ih =>
      have apart : ∀ tail, [27, 92] <+: b :: tail → tail <+: rest → False := by
        intro tail head within
        rw [List.cons_prefix_cons] at head
        obtain ⟨rfl, next⟩ := head
        obtain ⟨more, rfl⟩ := next.trans within
        exact st more rfl rfl
      split at ih
      · rename_i body after found
        obtain ⟨mid, rfl, split_, quiet, unsplit⟩ := ih
        refine ⟨b :: mid, by simp, ?_, ?_, ?_⟩
        · rcases split_ with rfl | rfl <;> simp
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => bell h.symm, quiet⟩
        · rw [List.infix_cons_iff, not_or]
          refine ⟨fun head => apart mid head ?_, unsplit⟩
          rcases split_ with rfl | rfl <;> exact List.prefix_append _ _
      ·
        simp only [List.mem_cons, List.infix_cons_iff, not_or]
        exact ⟨⟨fun h => bell h.symm, ih.1⟩, fun head => apart rest head (List.prefix_refl _), ih.2⟩
  have whole := from_ [] l
  split at whole
  · obtain ⟨mid, rfl, rest_⟩ := whole
    exact rest_
  · exact whole

theorem osc_takes_only_clipboard (body : List UInt8) :
    ((∃ text, osc body = .clipboard text) ∧ [53, 53, 50, 50, 59] <+: body) ∨
      (osc body = .ignored ∧ ¬ [53, 53, 50, 50, 59] <+: body) := by
  have key : ascii "5522;" = [53, 53, 50, 50, 59] := by decide +kernel
  rw [← key]
  have sound : ∀ s l r : List UInt8, strip s l = some r → l = s ++ r := by
    intro s l r
    fun_induction strip s l <;> simp_all
    assumption
  have complete : ∀ s r : List UInt8, strip s (s ++ r) = some r := by
    intro s r
    induction s <;> simp_all [strip]
  unfold osc
  split
  · rename_i rest found
    exact .inl ⟨⟨_, rfl⟩, rest, (sound _ _ _ found).symm⟩
  · rename_i found
    refine .inr ⟨rfl, fun ⟨rest, h⟩ => ?_⟩
    rw [← h, complete] at found
    cases found

theorem osc_hands_over (text : String) : osc ([53, 53, 50, 50, 59] ++ text.toUTF8.data.toList) = .clipboard text := by
  have key : ascii "5522;" = [53, 53, 50, 50, 59] := by decide +kernel
  rw [← key]
  have complete : ∀ s r : List UInt8, strip s (s ++ r) = some r := by
    intro s r
    induction s <;> simp_all [strip]
  unfold osc
  rw [complete]
  have same : text.toUTF8.data.toList.toByteArray = text.toUTF8 := by
    apply ByteArray.ext
    simp
  unfold decodeText
  simp only [same]
  simp [String.fromUTF8?, text.isValidUTF8, String.fromUTF8]

def withMods (k : Key) (m : Nat) : Key :=
  let m := m - 1
  { k with
    shift := k.shift || m &&& 1 != 0, alt := m &&& 2 != 0, ctrl := k.ctrl || m &&& 4 != 0
    cmd := m &&& 8 != 0 || m &&& 32 != 0 }

def letterName : UInt8 → Option String
  | 65 => some "up"
  | 66 => some "down"
  | 67 => some "right"
  | 68 => some "left"
  | 72 => some "home"
  | 70 => some "end"
  | 80 => some "f1"
  | 81 => some "f2"
  | 82 => some "f3"
  | 83 => some "f4"
  | _ => none

def tildeName : Nat → Option String
  | 1 | 7 => some "home"
  | 2 => some "insert"
  | 3 => some "delete"
  | 4 | 8 => some "end"
  | 5 => some "page_up"
  | 6 => some "page_down"
  | 15 => some "f5"
  | 17 => some "f6"
  | 18 => some "f7"
  | 19 => some "f8"
  | 20 => some "f9"
  | 21 => some "f10"
  | 23 => some "f11"
  | 24 => some "f12"
  | _ => none

def codeName : Nat → Option String
  | 9 => some "tab"
  | 13 | 57414 => some "enter"
  | 27 => some "escape"
  | 8 | 127 => some "backspace"
  | 57417 => some "left"
  | 57418 => some "right"
  | 57419 => some "up"
  | 57420 => some "down"
  | 57421 => some "page_up"
  | 57422 => some "page_down"
  | 57423 => some "home"
  | 57424 => some "end"
  | 57425 => some "insert"
  | 57426 => some "delete"
  | _ => none

def charKey (c : Char) : Key :=
  if c == ' ' then { name := "space", text := " " }
  else { name := c.toLower.toString, text := c.toString, shift := c.isUpper }

def codeKey (code shifted mods : Nat) : Option Key :=
  match codeName code with
  | some name => some (withMods { name } mods)
  | none =>
    let code := if 57399 ≤ code && code ≤ 57408 then code - 57351 else code
    if code < 32 || (57344 ≤ code && code ≤ 63743) then none
    else
      let base := Char.ofNat code
      let k := withMods (charKey base) mods
      if k.ctrl || k.alt || k.cmd then some { k with text := "" }
      else if k.shift then
        let up := if shifted == 0 then base.toUpper else Char.ofNat shifted
        some { k with text := up.toString }
      else some k

def numbers (l : List UInt8) : List (List Nat) :=
  ((decodeText l).splitOn ";").map fun part => (part.splitOn ":").map fun n => n.toNat?.getD 0

def csi (body : List UInt8) (final : UInt8) : Item :=
  let ps := numbers body
  let first := ps.headD []
  let second := ps.getD 1 []
  let mods := max 1 (second.headD 1)
  if body.head? == some 63 then (if final == 99 then .da1 else .ignored)
  else if second.getD 1 1 == 3 then .ignored
  else
    let found :=
      if final == 117 then codeKey (first.headD 0) (first.getD 1 0) mods
      else if final == 126 then (tildeName (first.headD 0)).map fun name => withMods { name } mods
      else if final == 90 then some { name := "tab", shift := true }
      else (letterName final).map fun name => withMods { name } mods
    (found.map Item.key).getD .ignored

def control (b : UInt8) : Key :=
  match b.toNat with
  | 13 | 10 => { name := "enter" }
  | 9 => { name := "tab" }
  | 127 | 8 => { name := "backspace" }
  | 27 => { name := "escape" }
  | 0 => { name := "space", ctrl := true }
  | n => { name := (Char.ofNat (if n ≤ 26 then n + 96 else n + 64)).toString, ctrl := true }

def width (b : UInt8) : Nat :=
  if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

def plain (l : List UInt8) : Option (Key × List UInt8) :=
  match l with
  | [] => none
  | b :: rest =>
    if b < 32 || b == 127 then some (control b, rest)
    else
      let n := width b
      if l.length < n then none
      else some (charKey ((decodeText (l.take n)).toList.headD '?'), l.drop n)

def next (final : Bool) (l : List UInt8) : Option (Item × List UInt8) :=
  match l with
  | [27] => if final then some (.key { name := "escape" }, []) else none
  | 27 :: 91 :: 50 :: 48 :: 48 :: 126 :: rest =>
    (until_ [27, 91, 50, 48, 49, 126] [] rest).map fun (t, r) => (.paste (decodeText t), r)
  | 27 :: 91 :: rest => (csiEnd [] rest).map fun (body, f, r) => (csi body f, r)
  | 27 :: 95 :: rest => (until_ [27, 92] [] rest).map fun (body, r) => (tsp body, r)
  | 27 :: 93 :: rest => (oscEnd [] rest).map fun (body, r) => (osc body, r)
  | 27 :: 80 :: rest => (until_ [27, 92] [] rest).map fun (_, r) => (.ignored, r)
  | 27 :: 79 :: c :: rest => some (((letterName c).map fun name => Item.key { name }).getD .ignored, rest)
  | [27, 79] => if final then some (.key { name := "o", alt := true }, []) else none
  | 27 :: rest => (plain rest).map fun (k, r) => (.key { k with alt := true, text := "" }, r)
  | l => (plain l).map fun (k, r) => (.key k, r)

def run (final : Bool) : Nat → Array Item → List UInt8 → Array Item × List UInt8
  | 0, out, l => (out, l)
  | fuel + 1, out, l =>
    match next final l with
    | none => (out, l)
    | some (i, rest) => run final fuel (out.push i) rest

def undecided : List UInt8 → Bool
  | [] | 27 :: 95 :: _ | 27 :: 93 :: _ | 27 :: 80 :: _ | 27 :: 91 :: 50 :: 48 :: 48 :: 126 :: _ => false
  | _ => true

def feed (held : List UInt8) (more : ByteArray) (final : Bool := false) : Array Item × List UInt8 :=
  let l := held ++ more.toList
  let (items, rest) := run final l.length #[] l
  (items, if final && undecided rest then [] else rest)

def child (id item : String) : String :=
  let under := id ++ "."
  if item.startsWith under then String.ofList (item.toList.drop under.length) else item

def event? (j : Json) : Option Event :=
  let id := j.getStr "id"
  let value := (j.get? "value").getD .null
  match j.getStr "ev" with
  | "action" => some (.action id (j.getStr "act") value (child id (j.getStr "item")))
  | "select" => some (.select id (child id (j.getStr "item")))
  | "activate" => some (.activate id (child id (j.getStr "item")))
  | "change" => some (.change id value)
  | "toggle" => some (.toggle id (j.getBool "collapsed"))
  | "focus" => some (.focus id)
  | "edit" => some (.edit id (j.getNat "from") (j.getNat "to") (j.getStr "text") (j.getNat "cursor") (j.getNat "len"))
  | "theme" => some (.theme (j.getBool "dark"))
  | "visible" => some (.visible (j.getBool "visible"))
  | "resize" => some (.resize (j.getNat "cols"))
  | "error" => some (.error (j.getStr "msg"))
  | "gone" => some (.gone (j.getStr "sf"))
  | _ => none

end Input

structure Field where
  before : List Char := []
  after : List Char := []
  deriving BEq, Inhabited

namespace Field

def ofString (s : String) : Field := { before := s.toList.reverse }

def text (f : Field) : String := String.ofList (f.before.reverse ++ f.after)

def units (l : List Char) : Nat := l.foldl (fun n c => n + (if c.toNat < 0x10000 then 1 else 2)) 0

def offset (f : Field) : Nat := units f.before

def seek (before : List Char) (n : Nat) : List Char → Field
  | [] => { before }
  | c :: rest =>
    let w := units [c]
    if n < w then { before, after := c :: rest } else seek (c :: before) (n - w) rest

def at_ (s : String) (offset : Nat) : Field := seek [] offset s.toList

def insert (f : Field) (s : String) : Field :=
  { f with before := (s.toList.filter fun c => c.toNat ≥ 32).reverse ++ f.before }

def edit (f : Field) (start stop : Nat) (new : String) (cursor len : Nat) : Field :=
  if units (f.before ++ f.after) != len then f
  else
    let left := (at_ f.text start).before.reverse
    let right := (at_ f.text stop).after
    let fresh := new.toList.filter fun c => c.toNat ≥ 32
    at_ (String.ofList (left ++ fresh ++ right)) cursor

def wordStart (l : List Char) : List Char := (l.dropWhile (· == ' ')).dropWhile (· != ' ')

def key (f : Field) (k : Key) : Option Field :=
  match k.name, k.ctrl, k.alt || k.cmd with
  | "left", false, false => match f.before with
    | c :: b => some { before := b, after := c :: f.after }
    | [] => some f
  | "right", false, false => match f.after with
    | c :: a => some { before := c :: f.before, after := a }
    | [] => some f
  | "home", _, _ | "a", true, false => some { after := f.before.reverse ++ f.after }
  | "end", _, _ | "e", true, false => some { before := f.after.reverse ++ f.before }
  | "backspace", false, false => some { f with before := f.before.drop 1 }
  | "backspace", _, _ | "w", true, false => some { f with before := wordStart f.before }
  | "delete", false, false => some { f with after := f.after.drop 1 }
  | "u", true, false => some { f with before := [] }
  | "k", true, false => some { f with after := [] }
  | _, false, false => if k.text.isEmpty then none else some (f.insert k.text)
  | _, _, _ => none

def update (f : Field) (id : String) : Event → Option Field
  | .key k => f.key k
  | .paste s => some (f.insert s)
  | .edit at_ start stop new cursor len =>
    if at_ == id then some (f.edit start stop new cursor len) else none
  | _ => none

end Field

end Tsp
