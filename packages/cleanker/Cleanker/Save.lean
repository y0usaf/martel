namespace Cleanker.Save

abbrev Name := { s : String // s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ ∀ c ∈ s.toList, c ≠ '/' ∧ c.toNat ≠ 0 }

structure Home where
  drive : Nat
  node : Nat
  deriving DecidableEq

structure Place where
  home : Home
  name : Name
  deriving DecidableEq

structure Rights where
  owner : Nat
  group : Nat
  mode : Nat
  deriving DecidableEq

inductive Kind where
  | regular
  | link
  | other
  deriving DecidableEq

structure Facts where
  kind : Kind
  rights : Rights
  extras : Bool
  links : Nat
  deriving DecidableEq

structure Seen extends Facts where
  bytes : ByteArray
  deriving DecidableEq

structure Job where
  folder : String
  home : Home
  name : Name
  temp : Name
  old : ByteArray
  new : ByteArray

def Job.place (j : Job) : Place := ⟨j.home, j.name⟩

def Job.spare (j : Job) : Place := ⟨j.home, j.temp⟩

def Distinct (jobs : List Job) : Prop := (jobs.flatMap fun j => [j.place, j.spare]).Nodup

instance (jobs : List Job) : Decidable (Distinct jobs) := by unfold Distinct; exact inferInstance

inductive Why where
  | changed
  | link
  | hardLink
  | extras
  | readOnly
  | notAFile
  | tempWrong
  | clash
  | flush (code : Nat)
  | system (code : Nat)
  deriving DecidableEq

inductive Outcome where
  | saved
  | failed (why : Why) (tempLeft : Bool)
  deriving DecidableEq

def Outcome.tempLeft : Outcome → Bool
  | .saved => false
  | .failed _ left => left

inductive Call where
  | look (p : Place)
  | peek (p : Place)
  | create (p : Place) (mustBeNew : Bool)
  | write (b : ByteArray)
  | own (owner group : Nat)
  | mode (bits : Nat)
  | fsync
  | close
  | watch (h : Home)
  | syncfs (drive : Nat)
  | unwatch (drive : Nat)
  | rename (src dst : Place)
  | remove (p : Place)

abbrev Gives : Call → Type
  | .look _ => Seen
  | .peek _ => Facts
  | .write _ => Nat
  | _ => Unit

abbrev Answer (c : Call) := Except Nat (Gives c)

inductive Prog (α : Type) where
  | done (a : α)
  | ask (c : Call) (next : Answer c → Prog α)

def run {α : Type} (perform : (c : Call) → BaseIO (Answer c)) : Prog α → BaseIO α
  | .done a => pure a
  | .ask c next => do run perform (next (← perform c))

structure File extends Seen where
  drive : Nat
  watched : Bool
  shut : Bool
  flushed : Bool
  lost : Bool

structure Disk where
  leads : Place → Option Nat
  file : Nat → File
  hand : Option Nat
  watch : Nat → Bool
  next : Nat

def Disk.Sound (d : Disk) : Prop :=
  (∀ n i, d.leads n = some i → i < d.next) ∧
  ∀ i (names : List Place), names.Nodup → (∀ n ∈ names, d.leads n = some i) → names.length ≤ (d.file i).links

def Disk.point (d : Disk) (n : Place) (i : Option Nat) : Disk := { d with leads := fun m => if m = n then i else d.leads m }

def Disk.change (d : Disk) (i : Nat) (f : File → File) : Disk := { d with file := fun j => if j = i then f (d.file j) else d.file j }

def Disk.onDrive (d : Disk) (v : Nat) (f : File → File) : Disk :=
  { d with file := fun j => if (d.file j).drive = v then f (d.file j) else d.file j }

structure Leaves (jobs : List Job) (a b : Disk) : Prop where
  spot : ∀ j ∈ jobs, b.leads j.spare = a.leads j.spare
  hand : b.hand = a.hand
  watch : b.watch = a.watch
  ours : ∀ i, (∃ j ∈ jobs, a.leads j.spare = some i) ∨ a.hand = some i →
    b.file i = a.file i ∧ ∀ n, b.leads n = some i → a.leads n = some i
  next : a.next ≤ b.next
  sound : a.Sound → b.Sound

structure World (jobs : List Job) where
  fails : Nat → Option Nat
  takes : Nat → Nat
  born : Nat → Rights × Bool
  others : Nat → Disk → Disk
  law : ∀ k d, Leaves jobs d (others k d)

def privateMode : Nat := 0o600

def File.lose (f : File) : File := if f.flushed then f else { f with lost := true }

def File.settle (f : File) : File := if f.watched && f.shut && !f.lost then { f with flushed := true } else f

def plainMode (f : File) : File := { f with rights.mode := f.rights.mode % 1024, flushed := false }

def act {jobs : List Job} (w : World jobs) (k : Nat) (d : Disk) (c : Call) : Answer c × Disk :=
  match w.fails k, c with
  | some e, .close => (.error e, { d with hand := none })
  | some e, .fsync => (.error e, match d.hand with
    | none => d
    | some i => d.change i (fun f => { f with flushed := false, lost := true }))
  | some e, .syncfs v => (.error e, d.onDrive v File.lose)
  | some e, .unwatch v => (.error e, { d.onDrive v (fun f => { f with watched := false }) with watch := fun u => u != v && d.watch u })
  | some e, _ => (.error e, d)
  | none, .look n => match d.leads n with
    | none => (.error 2, d)
    | some i => if (d.file i).kind = .link then (.error 40, d) else (.ok (d.file i).toSeen, d)
  | none, .peek n => match d.leads n with
    | none => (.error 2, d)
    | some i => (.ok (d.file i).toFacts, d)
  | none, .create n mustBeNew => match d.hand, d.leads n with
    | some _, _ => (.error 24, d)
    | none, none => (.ok (), { (d.point n (some d.next)).change d.next
        (fun _ => ⟨⟨⟨.regular, { (w.born k).1 with mode := (w.born k).1.mode &&& privateMode }, (w.born k).2, 1⟩, .empty⟩, n.home.drive, d.watch n.home.drive, false, false, false⟩)
          with hand := some d.next, next := d.next + 1 })
    | none, some i =>
      if mustBeNew then (.error 17, d)
      else if (d.file i).kind = .link then (.error 40, d)
      else (.ok (), { d.change i (fun f =>
        { f with bytes := .empty, watched := d.watch f.drive, shut := false, flushed := false }) with hand := some i })
  | none, .write b => match d.hand with
    | none => (.error 9, d)
    | some i =>
      let n := min (max 1 (w.takes k)) b.size
      (.ok n, d.change i (fun f => { plainMode f with bytes := f.bytes ++ b.extract 0 n }))
  | none, .own o g => match d.hand with
    | none => (.error 9, d)
    | some i => (.ok (), d.change i (fun f => { plainMode f with rights := ⟨o, g, f.rights.mode % 1024⟩ }))
  | none, .mode m => match d.hand with
    | none => (.error 9, d)
    | some i => (.ok (), d.change i (fun f => { f with rights.mode := m, flushed := false }))
  | none, .fsync => match d.hand with
    | none => (.error 9, d)
    | some i => (.ok (), d.change i (fun f => { f with flushed := !f.lost }))
  | none, .close => match d.hand with
    | none => (.error 9, d)
    | some i => (.ok (), { d.change i (fun f => { f with shut := true }) with hand := none })
  | none, .watch h => (.ok (), { d with watch := fun u => u == h.drive || d.watch u })
  | none, .syncfs v => if d.watch v then (.ok (), d.onDrive v File.settle) else (.error 9, d)
  | none, .unwatch v =>
    if d.watch v then (.ok (), { d.onDrive v (fun f => { f with watched := false }) with watch := fun u => u != v && d.watch u })
    else (.error 9, d)
  | none, .rename src dst => match d.leads src with
    | none => (.error 2, d)
    | some i =>
      if src.home.drive ≠ dst.home.drive then (.error 18, d)
      else if d.leads dst = some i then (.ok (), d)
      else
        let d' := (d.point src none).point dst (some i)
        (.ok (), match d.leads dst with
          | none => d'
          | some j => d'.change j (fun f => { f with links := f.links - 1 }))
  | none, .remove n => match d.leads n with
    | none => (.error 2, d)
    | some i => (.ok (), (d.point n none).change i (fun f => { f with links := f.links - 1 }))

structure Step where
  call : Call
  answer : Answer call
  before : Disk
  after : Disk

def Step.ok (s : Step) : Bool := match s.answer with
  | .ok _ => true
  | .error _ => false

def Step.saw : Step → Option (Place × Seen)
  | ⟨.look n, .ok x, _, _⟩ => some (n, x)
  | _ => none

def Step.told : Step → Option (Place × Rights)
  | ⟨.look n, .ok x, _, _⟩ => some (n, x.rights)
  | ⟨.peek n, .ok x, _, _⟩ => some (n, x.rights)
  | _ => none

structure Ran (α : Type) where
  steps : List Step
  result : α
  last : Disk

def Prog.play {α : Type} {jobs : List Job} (w : World jobs) : Nat → Disk → Prog α → Ran α
  | k, d, .done a => ⟨[], a, w.others k d⟩
  | k, d, .ask c next =>
    let before := w.others k d
    let r := act w k before c
    let rest := (next r.1).play w (k + 1) r.2
    ⟨⟨c, r.1, before, r.2⟩ :: rest.steps, rest.result, rest.last⟩

def Ready (j : Job) (saw : Seen) : Prop :=
  saw.kind = .regular ∧ saw.links = 1 ∧ saw.extras = false ∧ saw.rights.mode / 128 % 2 = 1 ∧ saw.bytes = j.old

def Whole (j : Job) (rights : Rights) (f : File) : Prop :=
  f.toSeen = ⟨⟨.regular, rights, false, 1⟩, j.new⟩ ∧ f.shut = true ∧ f.flushed = true

def Swaps (j : Job) (s : Step) : Prop := s.call = .rename j.spare j.place ∧ s.ok = true

def File.what (f : File) : Kind × Rights × Bool × ByteArray := (f.kind, f.rights, f.extras, f.bytes)

def Same (n : Place) (a b : Disk) : Prop :=
  b.leads n = a.leads n ∧ ∀ i, a.leads n = some i → (b.file i).what = (a.file i).what

def Start (d : Disk) : Prop := d.Sound ∧ d.hand = none ∧ ∀ v, d.watch v = false

def Lost (j : Job) (d : Disk) : Prop := ∃ i, d.leads j.spare = some i ∧ (d.file i).lost = true

def Call.places : Call → List Place
  | .look p | .peek p | .create p _ | .remove p => [p]
  | .rename a b => [a, b]
  | _ => []

def Call.drive : Call → Option Nat
  | .watch h => some h.drive
  | .syncfs v | .unwatch v => some v
  | _ => none

def Call.onHand : Call → Bool
  | .write _ | .own _ _ | .mode _ | .fsync | .close => true
  | _ => false

def Call.flushes : Call → Bool
  | .fsync | .syncfs _ => true
  | _ => false

def About (j : Job) (s : Step) : Prop :=
  j.place ∈ s.call.places ∨ j.spare ∈ s.call.places ∨ s.call.drive = some j.home.drive ∨
    s.call.onHand = true ∧ s.before.hand ≠ none ∧ s.before.hand = s.before.leads j.spare

def Alone (j : Job) (a b : Disk) : Prop :=
  b.leads j.place = a.leads j.place ∧ ∀ i, a.leads j.place = some i → b.file i = a.file i

structure Fair {jobs : List Job} (w : World jobs) (d : Disk) (steps : List Step) (j : Job) : Prop where
  free : d.leads j.spare = none
  ready : ∃ i, d.leads j.place = some i ∧ Ready j (d.file i).toSeen
  alone : ∀ k a, Alone j a (w.others k a)
  luck : ∀ k s, steps[k]? = some s → About j s → w.fails k = none ∧ (w.born k).2 = false

def fewFiles : Nat := 64

def drives (jobs : List Job) : List Nat := (jobs.map (·.home.drive)).eraseDups

def Hidden (j : Job) (earlier : List Step) (rights : Rights) : Prop :=
  rights.mode &&& privateMode = rights.mode ∨ ∃ t ∈ earlier, t.told = some (j.place, rights)

structure Keeps (jobs : List Job) (p : Prog (List Outcome)) : Prop where
  untouched : ∀ (w : World jobs) d, Start d → ∀ s ∈ (p.play w 0 d).steps, ∀ n,
    (¬ ∃ j ∈ jobs, n = j.spare ∧ d.leads j.spare = none) → (¬ ∃ j ∈ jobs, n = j.place ∧ Swaps j s) → Same n s.before s.after
  checked : ∀ (w : World jobs) d, Start d → ∀ xs s ys, (p.play w 0 d).steps = xs ++ s :: ys → ∀ j ∈ jobs, Swaps j s →
    ∃ l saw i, xs.getLast? = some l ∧ l.saw = some (j.place, saw) ∧ Ready j saw ∧
      s.before.leads j.spare = some i ∧ Whole j saw.rights (s.before.file i)
  answers : ∀ (w : World jobs) d, Start d → (p.play w 0 d).result.length = jobs.length
  honest : ∀ (w : World jobs) d, Start d → ∀ x ∈ jobs.zip (p.play w 0 d).result,
    (x.2 = .saved ↔ ∃ s ∈ (p.play w 0 d).steps, Swaps x.1 s)
  doomed : ∀ (w : World jobs) d, Start d → ∀ x ∈ jobs.zip (p.play w 0 d).result,
    ∀ s ∈ (p.play w 0 d).steps, Lost x.1 s.after → x.2 ≠ .saved
  tidy : ∀ (w : World jobs) d, Start d → (p.play w 0 d).last.hand = none ∧ (∀ v, (p.play w 0 d).last.watch v = false) ∧
    ∀ x ∈ jobs.zip (p.play w 0 d).result,
      if x.2.tempLeft then
        (p.play w 0 d).last.leads x.1.spare ≠ d.leads x.1.spare ∧
          ∃ s ∈ (p.play w 0 d).steps, s.call = .remove x.1.spare ∧ s.ok = false
      else (p.play w 0 d).last.leads x.1.spare = d.leads x.1.spare
  able : ∀ (w : World jobs) d, Start d → ∀ x ∈ jobs.zip (p.play w 0 d).result,
    Fair w d (p.play w 0 d).steps x.1 → x.2 = .saved
  few : ∀ (w : World jobs) d, Start d →
    ((p.play w 0 d).steps.filter (·.call.flushes)).length ≤ if jobs.length ≤ fewFiles then jobs.length else (drives jobs).length
  hidden : ∀ (w : World jobs) d, Start d → ∀ xs s ys, (p.play w 0 d).steps = xs ++ s :: ys → ∀ j ∈ jobs, d.leads j.spare = none →
    ∀ i, s.after.leads j.spare = some i → Hidden j xs (s.after.file i).rights
  alwaysNew : ∀ (w : World jobs) d, Start d → ∀ s ∈ (p.play w 0 d).steps, ∀ n new, s.call = .create n new → new = true
  rightFlush : ∀ (w : World jobs) d, Start d → ∀ s ∈ (p.play w 0 d).steps,
    if jobs.length ≤ fewFiles then ∀ v, s.call ≠ .syncfs v else s.call ≠ .fsync

def Refused (jobs : List Job) (p : Prog (List Outcome)) : Prop := p = .done (jobs.map fun _ => .failed .clash false)

def Safe (jobs : List Job) (p : Prog (List Outcome)) : Prop := (Distinct jobs → Keeps jobs p) ∧ (¬ Distinct jobs → Refused jobs p)

def Saver : Type := (jobs : List Job) → { p : Prog (List Outcome) // Safe jobs p }

structure Edit where
  folder : String
  name : Name
  old : ByteArray
  new : ByteArray
  deriving DecidableEq

def together : List (Job × Option Nat) → List Outcome → List (Job × Outcome)
  | [], _ => []
  | (j, some n) :: rest, os => (j, .failed (.system n) false) :: together rest os
  | (j, none) :: rest, o :: os => (j, o) :: together rest os
  | (j, none) :: rest, [] => (j, .failed (.system 0) false) :: together rest []

def weave : List (Job × Option Nat) → List Outcome → List (Job × Outcome) → List (Job × Outcome)
  | [], _, done => done.reverse
  | (j, some n) :: rest, os, done => weave rest os ((j, .failed (.system n) false) :: done)
  | (j, none) :: rest, o :: os, done => weave rest os ((j, o) :: done)
  | (j, none) :: rest, [], done => weave rest [] ((j, .failed (.system 0) false) :: done)

theorem weave_together (tries : List (Job × Option Nat)) : ∀ os done, weave tries os done = done.reverse ++ together tries os := by
  induction tries with
  | nil => intro os done; simp [weave, together]
  | cons t rest ih =>
    obtain ⟨j, n⟩ := t
    intro os done
    cases n with
    | some n => simp [weave, together, ih]
    | none => cases os <;> simp [weave, together, ih]

def opened (tries : List (Job × Option Nat)) : List Job := (tries.filter (·.2.isNone)).map (·.1)

theorem every_edit_is_answered (tries : List (Job × Option Nat)) : ∀ os, (together tries os).map (·.1) = tries.map (·.1) := by
  induction tries with
  | nil => intro os; rfl
  | cons t rest ih =>
    obtain ⟨j, n⟩ := t
    intro os
    cases n with
    | some n => simp [together, ih]
    | none => cases os <;> simp [together, ih]

theorem a_closed_folder_stops_only_its_files (tries : List (Job × Option Nat)) : ∀ os, os.length = (opened tries).length →
    ((tries.zip (together tries os)).filter (·.1.2.isNone)).map (·.2) = (opened tries).zip os := by
  induction tries with
  | nil => intro os _; simp [together, opened]
  | cons t rest ih =>
    obtain ⟨j, n⟩ := t
    intro os h
    cases n with
    | some n => simpa [together, opened] using ih os (by simpa [opened] using h)
    | none =>
      cases os with
      | nil => simp [opened] at h
      | cons o os => simpa [together, opened] using ih os (by simpa [opened] using h)

structure Hands where
  enter : String → BaseIO (Except Nat Home)
  fresh : BaseIO Name
  call : (c : Call) → BaseIO (Answer c)
  letGo : BaseIO Unit

def Job.edit (j : Job) : Edit := ⟨j.folder, j.name, j.old, j.new⟩

def Tries (edits : List Edit) : Type := { t : List (Job × Option Nat) // t.map (·.1.edit) = edits }

def enterAll (hands : Hands) {all : List Edit} (es : List Edit)
    (done : { t : List (Job × Option Nat) // (t.map (·.1.edit)).reverse ++ es = all }) :
    BaseIO { t : List (Job × Option Nat) // t.map (·.1.edit) = all } := match es with
  | [] => pure ⟨done.1.reverse, by simpa using done.2⟩
  | e :: es => do
    let temp ← hands.fresh
    let entered ← hands.enter e.folder
    enterAll hands es (match entered with
      | .ok home => ⟨(⟨e.folder, home, e.name, temp, e.old, e.new⟩, none) :: done.1, by simp only [List.map_cons, List.reverse_cons, List.append_assoc]; exact done.2⟩
      | .error n => ⟨(⟨e.folder, ⟨0, 0⟩, e.name, temp, e.old, e.new⟩, some n) :: done.1, by simp only [List.map_cons, List.reverse_cons, List.append_assoc]; exact done.2⟩)

def Answered (edits : List Edit) : Type := { r : List (Job × Outcome) // r.map (·.1.edit) = edits }

def saveBatch (save : Saver) (hands : Hands) (edits : List Edit) : BaseIO { r : List (Job × Outcome) // r.map (·.1.edit) = edits } := do
  let tries ← enterAll hands edits ⟨[], rfl⟩
  let outcomes ← run hands.call (save (opened tries.1)).1
  hands.letGo
  pure ⟨weave tries.1 outcomes [], by
    rw [weave_together]
    have := congrArg (List.map Job.edit) (every_edit_is_answered tries.1 outcomes)
    simp only [List.map_map] at this
    exact this.trans tries.2⟩

structure Limit where
  files : Nat
  folders : Nat
  bytes : Nat

def weight (es : List Edit) : Nat := (es.map fun e => e.old.size + e.new.size).sum

def Fits (l : Limit) (es : List Edit) : Prop :=
  es.length ≤ l.files ∧ (es.map (·.folder)).eraseDups.length ≤ l.folders ∧ weight es ≤ l.bytes

structure Cut (l : Limit) (es : List Edit) (out : List (List Edit)) : Prop where
  all : out.flatten = es
  small : ∀ b ∈ out, Fits l b ∨ b.length = 1
  full : ∀ xs a b ys, out = xs ++ a :: b :: ys → b ≠ [] ∧ ¬ Fits l (a ++ b)

def Cutter : Type := (l : Limit) → (es : List Edit) → { out : List (List Edit) // Cut l es out }

def shown (s : String) : String := String.ofList (s.toList.flatMap fun c =>
  if c = '\\' then ['\\', '\\'] else if c.toNat < 32 ∨ c.toNat = 127 then ['\\', Char.ofNat ((c.toNat + 64) % 128)] else [c])

def Why.text : Why → String
  | .changed => "it changed after Cleanker read it"
  | .link => "it is a symlink"
  | .hardLink => "it has more than one hard link"
  | .extras => "it has extended attributes or an ACL"
  | .readOnly => "it is read-only"
  | .notAFile => "it is not a regular file"
  | .tempWrong => "the temporary file came out wrong"
  | .clash => "two edits in one batch use the same file"
  | .flush n => "flushing to disk failed, error " ++ toString n
  | .system n => "a system call failed, error " ++ toString n

def failLine (j : Job) (why : Why) : String := shown ("could not save " ++ j.folder ++ "/" ++ j.name.1 ++ ": " ++ why.text)

def leftLine (j : Job) : String := shown ("left a temporary file behind: " ++ j.folder ++ "/" ++ j.temp.1)

def linesFor : Job × Outcome → List String
  | (_, .saved) => []
  | (j, .failed why false) => [failLine j why]
  | (j, .failed why true) => [failLine j why, leftLine j]

def Told (saves : List (Job × Outcome)) (code : UInt32) (r : List String × UInt32) : Prop :=
  r = (saves.flatMap linesFor, if ∀ x ∈ saves, x.2 = .saved then code else 1)

def Reporter : Type := (saves : List (Job × Outcome)) → (code : UInt32) → { r : List String × UInt32 // Told saves code r }

def CleankerSavesBatchesSafely : Prop := Nonempty Saver ∧ Nonempty Cutter ∧ Nonempty Reporter

theorem nodup_swap {a b : Place} {l : List Place} (h : l.Nodup) (ha : a ∉ l) : (l.map fun n => if n = b then a else n).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at h ha
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨fun y hy e => ?_, ih h.2 ha.2⟩
    split at e <;> split at e
    · next p q => exact h.1 ((p.trans q.symm) ▸ hy)
    · exact ha.1 e
    · exact ha.2 (e ▸ hy)
    · exact h.1 (e ▸ hy)

theorem sound_of_same {a b : Disk} (h : a.Sound) (l : b.leads = a.leads) (k : ∀ i, (b.file i).links = (a.file i).links) (n : b.next = a.next) :
    b.Sound := ⟨fun m i e => n ▸ h.1 m i (l ▸ e), fun i ns nd e => k i ▸ h.2 i ns nd (l ▸ e)⟩

theorem every_call_stays_sound {jobs : List Job} (w : World jobs) (k : Nat) (d : Disk) (c : Call) (h : d.Sound) : (act w k d c).2.Sound := by
  have easy : ∀ b : Disk, b.leads = d.leads → (∀ i, (b.file i).links = (d.file i).links) → b.next = d.next → b.Sound :=
    fun b => sound_of_same h
  cases hw : w.fails k with
  | some e =>
    cases c <;> simp only [act, hw] <;> (try exact h) <;> (repeat' split) <;> refine easy _ rfl (fun i => ?_) rfl <;>
      simp only [Disk.change, Disk.onDrive, File.lose] <;> (repeat' split) <;> rfl
  | none =>
    cases c with
    | create n new =>
      simp only [act, hw]
      split
      · exact h
      · next =>
        refine ⟨fun m i e => ?_, fun i ns nd e => ?_⟩
        · simp only [Disk.change, Disk.point] at e ⊢
          split at e
          · cases e; omega
          · have := h.1 m i e; omega
        · simp only [Disk.change, Disk.point] at e ⊢
          by_cases hi : i = d.next
          · subst hi
            simp only [ite_true]
            match ns, nd, e with
            | [], _, _ => simp
            | [_], _, _ => simp
            | x :: y :: zs, nd, e =>
              have only : ∀ m, (if m = n then some d.next else d.leads m) = some d.next → m = n := fun m q => by
                split at q
                · assumption
                · exact absurd (h.1 m _ q) (by omega)
              have p := only x (e x (by simp))
              have q := only y (e y (by simp))
              simp [p, q] at nd
          · simp only [hi, ite_false]
            refine h.2 i ns nd fun m hm => ?_
            have := e m hm
            split at this
            · cases this; exact absurd rfl hi
            · exact this
      · split
        · exact h
        · split
          · exact h
          · refine easy _ rfl (fun i => ?_) rfl
            simp only [Disk.change]; split <;> rfl
    | remove n =>
      simp only [act, hw]
      split
      · exact h
      · next i hi =>
        refine ⟨fun m x e => ?_, fun x ns nd e => ?_⟩
        · simp only [Disk.change, Disk.point] at e ⊢
          split at e
          · cases e
          · exact h.1 m x e
        · simp only [Disk.change, Disk.point] at e ⊢
          have old : ∀ m ∈ ns, m ≠ n ∧ d.leads m = some x := fun m hm => by
            have := e m hm
            split at this
            · cases this
            · next g => exact ⟨g, this⟩
          split
          · next g =>
            subst g
            have := h.2 x (n :: ns) (List.nodup_cons.2 ⟨fun g => (old n g).1 rfl, nd⟩) (by
              intro m hm
              rcases List.mem_cons.1 hm with rfl | hm
              · exact hi
              · exact (old m hm).2)
            simp only [List.length_cons] at this ⊢
            omega
          · exact h.2 x ns nd fun m hm => (old m hm).2
    | rename src dst =>
      simp only [act, hw]
      split
      · exact h
      · next i hi =>
        split
        · exact h
        · split
          · exact h
          · next ne =>
            have low : ∀ m x, (if m = dst then some i else if m = src then none else d.leads m) = some x → x < d.next := fun m x e => by
              split at e
              · cases e; exact h.1 _ _ hi
              · split at e
                · cases e
                · exact h.1 _ _ e
            have count : ∀ x (ns : List Place), ns.Nodup → (∀ m ∈ ns, (if m = dst then some i else if m = src then none else d.leads m) = some x) →
                ns.length ≤ (d.file x).links ∧ (d.leads dst = some x → ns.length ≤ (d.file x).links - 1) := fun x ns nd e => by
              by_cases hx : x = i
              · subst hx
                refine ⟨?_, fun g => absurd g ne⟩
                by_cases sd : src = dst
                · exact absurd (sd ▸ hi) ne
                · have away : src ∉ ns := fun g => by simpa [sd] using e src g
                  have := h.2 x _ (nodup_swap (b := dst) nd away) (by
                    intro m hm
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
                    split
                    · exact hi
                    · next g =>
                      have := e y hy
                      simp only [g, ite_false] at this
                      split at this
                      · cases this
                      · exact this)
                  simpa using this
              · have old : ∀ m ∈ ns, m ≠ dst ∧ d.leads m = some x := fun m hm => by
                  have := e m hm
                  split at this
                  · cases this; exact absurd rfl hx
                  · next g =>
                    split at this
                    · cases this
                    · exact ⟨g, this⟩
                refine ⟨h.2 x ns nd fun m hm => (old m hm).2, fun g => ?_⟩
                have := h.2 x (dst :: ns) (List.nodup_cons.2 ⟨fun g => (old dst g).1 rfl, nd⟩) (by
                  intro m hm
                  rcases List.mem_cons.1 hm with rfl | hm
                  · exact g
                  · exact (old m hm).2)
                simp only [List.length_cons] at this
                omega
            split
            · exact ⟨fun m x e => low m x e, fun x ns nd e => (count x ns nd e).1⟩
            · next j hj =>
              refine ⟨fun m x e => low m x e, fun x ns nd e => ?_⟩
              have := count x ns nd e
              simp only [Disk.change, Disk.point]
              split
              · next g => subst g; exact this.2 hj
              · exact this.1
    | _ =>
      simp only [act, hw]
      repeat' split
      all_goals first
        | exact h
        | (refine easy _ rfl (fun i => ?_) rfl
           simp only [Disk.change, Disk.onDrive, File.settle, plainMode]
           repeat' split
           all_goals rfl)

theorem distinct_places {jobs : List Job} (h : Distinct jobs) : jobs.Nodup ∧ ∀ a ∈ jobs, ∀ b ∈ jobs,
    a.place ≠ b.spare ∧ (a.place = b.place → a = b) ∧ (a.spare = b.spare → a = b) := by
  induction jobs with
  | nil => exact ⟨.nil, fun a ha => nomatch ha⟩
  | cons j js ih =>
    unfold Distinct at h ih
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false, not_or, not_exists, not_and] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    refine ⟨List.nodup_cons.2 ⟨fun g => (h2 j g).1 rfl, (ih h4).1⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact ⟨h1, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨(h2 b hb).2, fun e => absurd e (h2 b hb).1, fun e => absurd e (h3 b hb).2⟩
    · exact ⟨fun e => (h3 a ha).1 e.symm, fun e => absurd e.symm (h2 a ha).1, fun e => absurd e.symm (h3 a ha).2⟩
    · exact (ih h4).2 a ha b hb

abbrev Moment := Void IO.RealWorld

def Traced (perform : (c : Call) → BaseIO (Answer c)) : Moment → List Step → Moment → Prop
  | s, [], e => e = s
  | s, t :: rest, e => ∃ m, perform t.call s = .mk t.answer m ∧ Traced perform m rest e

def Obeys (jobs : List Job) (Sees : Moment → Disk → Prop) (c : Call) (act_ : BaseIO (Answer c)) : Prop :=
  ∀ s d, Sees s d → ∃ w : World jobs, ∃ m, act_ s = .mk (act w 0 (w.others 0 d) c).1 m ∧ Sees m (act w 0 (w.others 0 d) c).2

def World.after {jobs : List Job} (w later : World jobs) : World jobs where
  fails := fun | 0 => w.fails 0 | k + 1 => later.fails k
  takes := fun | 0 => w.takes 0 | k + 1 => later.takes k
  born := fun | 0 => w.born 0 | k + 1 => later.born k
  others := fun | 0 => w.others 0 | k + 1 => later.others k
  law := fun | 0 => w.law 0 | k + 1 => later.law k

theorem play_after {α : Type} {jobs : List Job} (w later : World jobs) (p : Prog α) :
    ∀ k d, p.play (w.after later) (k + 1) d = p.play later k d := by
  induction p with
  | done a => intro k d; rfl
  | ask c next ih =>
    intro k d
    have same : act (w.after later) (k + 1) (later.others k d) c = act later k (later.others k d) c := rfl
    simp only [Prog.play]
    rw [show (w.after later).others (k + 1) d = later.others k d from rfl, same, ih]

def World.still (jobs : List Job) : World jobs :=
  ⟨fun _ => none, fun _ => 0, fun _ => (⟨0, 0, 0⟩, false), fun _ d => d, fun _ _ => ⟨fun _ _ => rfl, rfl, rfl, fun _ _ => ⟨rfl, fun _ h => h⟩, Nat.le_refl _, id⟩⟩

theorem run_is_play {α : Type} {jobs : List Job} {perform : (c : Call) → BaseIO (Answer c)} {Sees : Moment → Disk → Prop}
    (obeys : ∀ c, Obeys jobs Sees c (perform c)) (p : Prog α) : ∀ s d, Sees s d →
    ∃ w : World jobs, ∃ e, run perform p s = .mk (p.play w 0 d).result e ∧ Traced perform s (p.play w 0 d).steps e ∧ Sees e (p.play w 0 d).last := by
  induction p with
  | done a => exact fun s d h => ⟨.still jobs, s, rfl, rfl, h⟩
  | ask c next ih =>
    intro s d h
    obtain ⟨w, m, did, sees⟩ := obeys c s d h
    obtain ⟨later, e, result, traced, last⟩ := ih _ m _ sees
    refine ⟨w.after later, e, ?_, ⟨m, did, ?_⟩, ?_⟩
    · show (match perform c s with | .mk a t => run perform (next a) t) = _
      rw [did]
      simp only [Prog.play, play_after]
      exact result
    · simp only [play_after]
      exact traced
    · simp only [Prog.play, play_after]
      exact last

theorem mk_then {α β : Type} {x : BaseIO α} {f : α → BaseIO β} {s m : Moment} {a : α} (h : x s = .mk a m) : (x >>= f) s = f a m := by
  have g : x >>= f = ST.bind x f := rfl
  rw [g]
  simp only [ST.bind, h]

def Entered (h : Hands) : List Edit → Moment → List (Job × Option Nat) → Moment → Prop
  | [], s, [], e => e = s
  | x :: rest, s, t :: ts, e => ∃ temp a r b, h.fresh s = .mk temp a ∧ h.enter x.folder a = .mk r b ∧ t.1.edit = x ∧ t.1.temp = temp ∧
      (∀ home, r = .ok home → t.1.home = home ∧ t.2 = none) ∧ (∀ n, r = .error n → t.2 = some n) ∧ Entered h rest b ts e
  | _, _, _, _ => False

theorem enterAll_keeps_each_answer (h : Hands) {all : List Edit} (es : List Edit) : ∀ done s,
    ∃ ts, (enterAll h (all := all) es done s).val.1 = done.1.reverse ++ ts ∧ Entered h es s ts (enterAll h (all := all) es done s).state := by
  induction es with
  | nil => exact fun done _ => ⟨[], (List.append_nil _).symm, rfl⟩
  | cons x rest ih =>
    intro done s
    cases named : h.fresh s with
    | mk temp a =>
    cases came : h.enter x.folder a with
    | mk r b =>
    unfold enterAll
    rw [mk_then named, mk_then came]
    cases r with
    | ok home =>
      obtain ⟨ts, same, did⟩ := ih _ b
      exact ⟨_ :: ts, same.trans (by simp only [List.reverse_cons, List.append_assoc]; rfl), temp, a, _, b, named, came, rfl, rfl, fun _ e => by cases e; exact ⟨rfl, rfl⟩, fun _ e => (nomatch e), did⟩
    | error n =>
      obtain ⟨ts, same, did⟩ := ih _ b
      exact ⟨_ :: ts, same.trans (by simp only [List.reverse_cons, List.append_assoc]; rfl), temp, a, _, b, named, came, rfl, rfl, fun _ e => (nomatch e), fun _ e => by cases e; rfl, did⟩

def SavesByHand (save : Saver) (h : Hands) (edits : List Edit) (x : BaseIO { r : List (Job × Outcome) // r.map (·.1.edit) = edits }) : Prop :=
  ∀ s, ∃ tries a os b c, Entered h edits s tries a ∧ run h.call (save (opened tries)).1 a = .mk os b ∧ h.letGo b = .mk () c ∧
    (x s).val.1 = together tries os ∧ (x s).state = c

theorem saveBatch_reports_what_the_calls_said (save : Saver) (h : Hands) (edits : List Edit) : SavesByHand save h edits (saveBatch save h edits) := by
  intro s
  obtain ⟨ts, same, did⟩ := enterAll_keeps_each_answer h (all := edits) edits ⟨[], rfl⟩ s
  have same : (enterAll h (all := edits) edits ⟨[], rfl⟩ s).val.1 = ts := same
  subst same
  exact ⟨_, _, _, _, _, did, rfl, rfl, by
    show weave _ _ [] = _
    rw [weave_together]
    rfl, rfl⟩

end Cleanker.Save
