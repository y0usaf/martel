import Cleanker.Kernel

namespace Cleanker.Sweep

open Cleanker.Save
open Cleanker.Kernel

def isRun (s : String) : Bool :=
  let cs := s.toList
  cs.length = 42 && cs.take 10 == ".cleanker-".toList && (cs.drop 10).all hexDigit

def madeBy (run s : String) : Bool :=
  let mark := run.toList ++ ['-']
  let count := s.toList.drop mark.length
  s.toList.take mark.length == mark && !count.isEmpty && count.all Char.isDigit

inductive Ask where
  | runs
  | open (run : String)
  | lock (fd : USize)
  | read (fd : USize)
  | uid
  | enter (folder : String)
  | list (h : Home)
  | peek (p : Place)
  | remove (p : Place)
  | letGo
  | forget (run : String)
  | close (fd : USize)

def Reply : Ask → Type
  | .runs => List String
  | .open _ => Except Nat USize
  | .lock _ => Bool
  | .read _ => Except Nat ByteArray
  | .uid => Nat
  | .enter _ => Except Nat Home
  | .list _ => Except Nat (List String)
  | .peek _ => Except Nat Facts
  | .remove _ => Except Nat Unit
  | .letGo => Unit
  | .forget _ => Bool
  | .close _ => Unit

inductive Plan (α : Type) where
  | done (a : α)
  | ask (c : Ask) (next : Reply c → Plan α)

def Plan.bind {α β : Type} : Plan α → (α → Plan β) → Plan β
  | .done a, f => f a
  | .ask c next, f => .ask c fun r => (next r).bind f

structure Step where
  ask : Ask
  reply : Reply ask

inductive Walks {α : Type} : Plan α → List Step → α → Prop
  | done (a : α) : Walks (.done a) [] a
  | ask (c : Ask) (next : Reply c → Plan α) (r : Reply c) (rest : List Step) (a : α) :
      Walks (next r) rest a → Walks (.ask c next) (⟨c, r⟩ :: rest) a

structure Ledger where
  opened : Option (String × USize)
  held : Option (String × USize)
  me : Option Nat
  last : Option (Place × Facts)

def Ledger.start : Ledger := ⟨none, none, none, none⟩

def Ledger.after (l : Ledger) : (c : Ask) → Reply c → Ledger
  | .open run, .ok fd => ⟨some (run, fd), none, l.me, none⟩
  | .open _, .error _ => ⟨none, none, l.me, none⟩
  | .lock fd, true => ⟨l.opened, if l.opened.map (·.2) = some fd then l.opened else none, l.me, none⟩
  | .lock _, false => ⟨l.opened, none, l.me, none⟩
  | .close _, _ => ⟨none, none, l.me, none⟩
  | .uid, n => ⟨l.opened, l.held, some n, none⟩
  | .peek p, .ok f => ⟨l.opened, l.held, l.me, some (p, f)⟩
  | _, _ => ⟨l.opened, l.held, l.me, none⟩

def Ledger.step (l : Ledger) (s : Step) : Ledger := l.after s.ask s.reply

def Allowed (l : Ledger) : Ask → Prop
  | .remove p => ∃ run fd me f, l.held = some (run, fd) ∧ madeBy run p.name.1 = true ∧ l.me = some me ∧
      l.last = some (p, f) ∧ f.kind = .regular ∧ f.rights.owner = me
  | .forget run => ∃ fd, l.held = some (run, fd)
  | _ => True

def Fine : Ledger → List Step → Prop
  | _, [] => True
  | l, s :: rest => Allowed l s.ask ∧ Fine (l.step s) rest

def SweepsSafely {α : Type} (p : Plan α) : Prop := ∀ t a, Walks p t a → Fine .start t

def entries (run : String) (me : Nat) (h : Home) : List String → Plan (Nat × Bool)
  | [] => .done (0, true)
  | n :: rest =>
    let later := entries run me h rest
    match madeBy run n, (nameOf n).1 with
    | true, some name => .ask (.peek ⟨h, name⟩) fun
      | .error _ => later.bind fun r => .done (r.1, false)
      | .ok f => if f.kind = .regular ∧ f.rights.owner = me then .ask (.remove ⟨h, name⟩) fun
          | .ok () => later.bind fun r => .done (r.1 + 1, r.2)
          | .error _ => later.bind fun r => .done (r.1, false)
        else later
    | _, _ => later

def inFolder (run : String) (me : Nat) (folder : String) : Plan (Nat × Bool) :=
  .ask (.enter folder) fun
  | .error e => .done (0, e == 2)
  | .ok h => .ask (.list h) fun
    | .error _ => .done (0, false)
    | .ok names => entries run me h names

def inFolders (run : String) (me : Nat) : List String → Plan (Nat × Bool)
  | [] => .done (0, true)
  | f :: rest => (inFolder run me f).bind fun r => .ask .letGo fun _ =>
      (inFolders run me rest).bind fun q => .done (r.1 + q.1, r.2 && q.2)

def held (run : String) (fd : USize) : Plan Nat :=
  .ask (.lock fd) fun
  | false => .done 0
  | true => .ask (.read fd) fun
    | .error _ => .done 0
    | .ok text => if text.isEmpty then .done 0 else .ask .uid fun me =>
      (inFolders run me (Sys.splitNul (Sys.utf8 text))).bind fun r =>
        if r.2 then .ask (.forget run) fun _ => .done r.1 else .done r.1

def oneRun (run : String) : Plan Nat :=
  .ask (.open run) fun
  | .error _ => .done 0
  | .ok fd => (held run fd).bind fun n => .ask (.close fd) fun _ => .done n

def runs : List String → Plan Nat
  | [] => .done 0
  | r :: rest => (if isRun r then oneRun r else .done 0).bind fun n => (runs rest).bind fun m => .done (n + m)

def plan : Plan Nat := .ask .runs runs

theorem walks_bind {α β : Type} (p : Plan α) (f : α → Plan β) : ∀ t b, Walks (p.bind f) t b →
    ∃ t1 a t2, t = t1 ++ t2 ∧ Walks p t1 a ∧ Walks (f a) t2 b := by
  induction p with
  | done a => intro t b w; exact ⟨[], a, t, rfl, .done a, w⟩
  | ask c next ih =>
    intro t b w
    cases w with
    | ask _ _ r rest _ w =>
      obtain ⟨t1, a, t2, e, w1, w2⟩ := ih r rest b w
      exact ⟨⟨c, r⟩ :: t1, a, t2, by rw [e]; rfl, .ask c next r t1 a w1, w2⟩

theorem fine_append (t1 : List Step) : ∀ l t2, Fine l (t1 ++ t2) ↔ Fine l t1 ∧ Fine (t1.foldl Ledger.step l) t2 := by
  induction t1 with
  | nil => intro l t2; simp [Fine]
  | cons s rest ih => intro l t2; simp only [List.cons_append, Fine, List.foldl_cons, ih, and_assoc]

def Keeps {α : Type} (P : Ledger → Prop) (p : Plan α) (Q : α → Ledger → Prop) : Prop :=
  ∀ l t a, P l → Walks p t a → Fine l t ∧ Q a (t.foldl Ledger.step l)

theorem keeps_done {α : Type} {P : Ledger → Prop} {Q : α → Ledger → Prop} (a : α) (h : ∀ l, P l → Q a l) : Keeps P (.done a) Q := by
  intro l t b p w
  cases w
  exact ⟨trivial, h l p⟩

theorem keeps_ask {α : Type} {P : Ledger → Prop} {Q : α → Ledger → Prop} (c : Ask) (next : Reply c → Plan α)
    (ok : ∀ l, P l → Allowed l c) (go : ∀ r, Keeps (fun l' => ∃ l, P l ∧ l' = l.after c r) (next r) Q) : Keeps P (.ask c next) Q := by
  intro l t a p w
  cases w with
  | ask _ _ r rest _ w =>
    obtain ⟨f, q⟩ := go r (l.after c r) rest a ⟨l, p, rfl⟩ w
    exact ⟨⟨ok l p, f⟩, q⟩

theorem keeps_bind {α β : Type} {P : Ledger → Prop} {Q : α → Ledger → Prop} {R : β → Ledger → Prop} {p : Plan α} {f : α → Plan β}
    (hp : Keeps P p Q) (hf : ∀ a, Keeps (Q a) (f a) R) : Keeps P (p.bind f) R := by
  intro l t b pl w
  obtain ⟨t1, a, t2, e, w1, w2⟩ := walks_bind p f t b w
  obtain ⟨f1, q⟩ := hp l t1 a pl w1
  obtain ⟨f2, r⟩ := hf a _ t2 b q w2
  subst e
  exact ⟨(fine_append t1 l t2).2 ⟨f1, f2⟩, by rw [List.foldl_append]; exact r⟩

theorem keeps_mono {α : Type} {P P' : Ledger → Prop} {Q Q' : α → Ledger → Prop} {p : Plan α}
    (hp : ∀ l, P' l → P l) (hq : ∀ a l, Q a l → Q' a l) (h : Keeps P p Q) : Keeps P' p Q' := by
  intro l t a pl w
  obtain ⟨f, q⟩ := h l t a (hp l pl) w
  exact ⟨f, hq a _ q⟩

def Holding (run : String) (me : Nat) (l : Ledger) : Prop := (∃ fd, l.held = some (run, fd)) ∧ l.me = some me

theorem holding_after {run : String} {me : Nat} {l : Ledger} (h : Holding run me l) (c : Ask) (r : Reply c)
    (no : ∀ x, c ≠ .open x) (nl : ∀ x, c ≠ .lock x) (nc : ∀ x, c ≠ .close x) (nu : c ≠ .uid) : Holding run me (l.after c r) := by
  obtain ⟨⟨fd, hd⟩, hm⟩ := h
  cases c with
  | peek p =>
    cases r with
    | ok f => exact ⟨⟨fd, by simpa [Ledger.after] using hd⟩, by simpa [Ledger.after] using hm⟩
    | error _ => exact ⟨⟨fd, by simpa [Ledger.after] using hd⟩, by simpa [Ledger.after] using hm⟩
  | «open» x => exact absurd rfl (no x)
  | lock x => exact absurd rfl (nl x)
  | close x => exact absurd rfl (nc x)
  | uid => exact absurd rfl nu
  | _ => exact ⟨⟨fd, by simpa [Ledger.after] using hd⟩, by simpa [Ledger.after] using hm⟩

theorem entries_keeps (run : String) (me : Nat) (h : Home) (names : List String) :
    Keeps (Holding run me) (entries run me h names) (fun _ => Holding run me) := by
  induction names with
  | nil => exact keeps_done _ fun _ x => x
  | cons n rest ih =>
    have later : ∀ c r, c ≠ .uid → (∀ x, c ≠ .open x) → (∀ x, c ≠ .lock x) → (∀ x, c ≠ .close x) →
        ∀ (g : Nat × Bool → Nat × Bool), Keeps (fun l' => ∃ l, Holding run me l ∧ l' = l.after c r)
          ((entries run me h rest).bind fun q => .done (g q)) (fun _ => Holding run me) := by
      intro c r nu no nl nc g
      exact keeps_bind (keeps_mono (fun _ ⟨l, x, e⟩ => e ▸ holding_after x c r no nl nc nu) (fun _ _ x => x) ih)
        fun _ => keeps_done _ fun _ x => x
    simp only [entries]
    split
    · next name hb hn =>
      have same : name.1 = n := ((nameOf n).2 name).1 hn
      refine keeps_ask _ _ (fun _ _ => trivial) fun r => ?_
      cases r with
      | error _ => exact later _ _ (by simp) (by simp) (by simp) (by simp) _
      | ok f =>
        dsimp only
        split
        · next good =>
          refine keeps_ask _ _ (fun l ⟨l0, ⟨⟨fd, hd⟩, hm⟩, e⟩ => ?_) fun r => ?_
          · subst e
            exact ⟨run, fd, me, f, by simpa [Ledger.after] using hd, by rw [same]; exact hb, by simpa [Ledger.after] using hm, by simp [Ledger.after], good.1, good.2⟩
          · have mid : ∀ l', (∃ l, (∃ l0, Holding run me l0 ∧ l = l0.after (.peek ⟨h, name⟩) (.ok f)) ∧ l' = l.after (.remove ⟨h, name⟩) r) →
                ∃ l, Holding run me l ∧ l' = l.after (.remove ⟨h, name⟩) r := fun _ ⟨l, ⟨l0, x, e0⟩, e⟩ =>
              ⟨l, e0 ▸ holding_after x _ _ (by simp) (by simp) (by simp) (by simp), e⟩
            cases r with
            | ok _ => exact keeps_mono mid (fun _ _ x => x) (later _ _ (by simp) (by simp) (by simp) (by simp) _)
            | error _ => exact keeps_mono mid (fun _ _ x => x) (later _ _ (by simp) (by simp) (by simp) (by simp) _)
        · exact keeps_mono (fun _ ⟨l, x, e⟩ => e ▸ holding_after x _ _ (by simp) (by simp) (by simp) (by simp)) (fun _ _ x => x) ih
    · exact ih

theorem keeps_after {α : Type} {run : String} {me : Nat} {c : Ask} {r : Reply c} {p : Plan α} {Q : α → Ledger → Prop}
    (no : ∀ x, c ≠ .open x) (nl : ∀ x, c ≠ .lock x) (nc : ∀ x, c ≠ .close x) (nu : c ≠ .uid)
    (h : Keeps (Holding run me) p Q) : Keeps (fun l' => ∃ l, Holding run me l ∧ l' = l.after c r) p Q :=
  keeps_mono (fun _ ⟨_, x, e⟩ => e ▸ holding_after x c r no nl nc nu) (fun _ _ x => x) h

theorem inFolder_keeps (run : String) (me : Nat) (folder : String) :
    Keeps (Holding run me) (inFolder run me folder) (fun _ => Holding run me) := by
  refine keeps_ask _ _ (fun _ _ => trivial) fun r => ?_
  cases r with
  | error _ => exact keeps_after (by simp) (by simp) (by simp) (by simp) (keeps_done _ fun _ x => x)
  | ok h =>
    refine keeps_after (by simp) (by simp) (by simp) (by simp) (keeps_ask _ _ (fun _ _ => trivial) fun r => ?_)
    cases r with
    | error _ => exact keeps_after (by simp) (by simp) (by simp) (by simp) (keeps_done _ fun _ x => x)
    | ok names => exact keeps_after (by simp) (by simp) (by simp) (by simp) (entries_keeps run me h names)

theorem inFolders_keeps (run : String) (me : Nat) (folders : List String) :
    Keeps (Holding run me) (inFolders run me folders) (fun _ => Holding run me) := by
  induction folders with
  | nil => exact keeps_done _ fun _ x => x
  | cons f rest ih =>
    refine keeps_bind (inFolder_keeps run me f) fun _ => keeps_ask _ _ (fun _ _ => trivial) fun _ => ?_
    exact keeps_after (by simp) (by simp) (by simp) (by simp) (keeps_bind ih fun _ => keeps_done _ fun _ x => x)

theorem held_keeps (run : String) (fd : USize) :
    Keeps (fun l => l.opened = some (run, fd)) (held run fd) (fun _ _ => True) := by
  refine keeps_ask _ _ (fun _ _ => trivial) fun r => ?_
  cases r with
  | false => exact keeps_done _ fun _ _ => trivial
  | true =>
    have got : ∀ l : Ledger, (∃ l0 : Ledger, l0.opened = some (run, fd) ∧ l = l0.after (.lock fd) true) → l.held = some (run, fd) :=
      fun _ ⟨l0, o, e⟩ => by subst e; simp [Ledger.after, o]
    refine keeps_ask _ _ (fun _ _ => trivial) fun r => ?_
    cases r with
    | error _ => exact keeps_done _ fun _ _ => trivial
    | ok text =>
      dsimp only
      split
      · exact keeps_done _ fun _ _ => trivial
      · refine keeps_ask _ _ (fun _ _ => trivial) fun me => ?_
        refine keeps_bind (keeps_mono (fun l ⟨l1, ⟨l0, w, e1⟩, e⟩ => ?_) (fun _ _ x => x) (inFolders_keeps run me _)) fun r => ?_
        · split
          · exact keeps_ask _ _ (fun _ ⟨⟨f, hf⟩, _⟩ => ⟨f, hf⟩) fun _ => keeps_done _ fun _ _ => trivial
          · exact keeps_done _ fun _ _ => trivial
        · subst e e1
          exact ⟨⟨fd, by simpa [Ledger.after] using got _ w⟩, by simp [Ledger.after]⟩

theorem oneRun_keeps (run : String) : Keeps (fun _ => True) (oneRun run) (fun _ _ => True) := by
  refine keeps_ask _ _ (fun _ _ => trivial) fun r => ?_
  cases r with
  | error _ => exact keeps_done _ fun _ _ => trivial
  | ok fd =>
    refine keeps_bind (keeps_mono (fun l ⟨l0, _, e⟩ => by subst e; rfl) (fun _ _ x => x) (held_keeps run fd)) fun _ => ?_
    exact keeps_ask _ _ (fun _ _ => trivial) fun _ => keeps_done _ fun _ _ => trivial

theorem runs_keeps (names : List String) : Keeps (fun _ => True) (runs names) (fun _ _ => True) := by
  induction names with
  | nil => exact keeps_done _ fun _ _ => trivial
  | cons r rest ih =>
    refine keeps_bind (Q := fun _ _ => True) ?_ fun _ => keeps_bind ih fun _ => keeps_done _ fun _ _ => trivial
    split
    · exact oneRun_keeps r
    · exact keeps_done _ fun _ _ => trivial

theorem plan_sweeps_safely : SweepsSafely plan := fun t a w =>
  (keeps_ask (P := fun _ => True) (Q := fun _ _ => True) Ask.runs runs (fun _ _ => trivial)
    (fun names => keeps_mono (fun _ _ => trivial) (fun _ _ x => x) (runs_keeps names)) .start t a trivial w).1

def catching {α : Type} (no : α) (x : IO α) : BaseIO α := do
  match ← x.toBaseIO with
  | .ok a => return a
  | .error _ => return no

def unlessBroken {α : Type} (k : Kit) (no : α) (x : IO α) : BaseIO α := do
  if ← k.broken.get then return no
  catching no x

def listFolder : IO String := do
  let home := Sys.joinPath (← Sys.home) ".local/state"
  let state := (← IO.getEnv "XDG_STATE_HOME").getD ""
  return Sys.joinPath (if state.isEmpty then home else state) "cleanker"

def does (k : Kit) : (c : Ask) → BaseIO (Reply c)
  | .runs => catching [] do return (← listAt (← listFolder)).toList.map (·.fileName)
  | .open run => unlessBroken k (.error 5) do
    let fd ← openPath k (0 - 100) (Sys.joinPath (← listFolder) run) 0o2400002
    return if failed fd then .error (errno fd) else .ok fd
  | .lock fd => catching false (lockRun fd)
  | .read fd => unlessBroken k (.error 5) (readRest k fd .empty 65536)
  | .uid => whoAmI
  | .enter folder => unlessBroken k (.error 5) (openFolder k folder)
  | .list h => unlessBroken k (.error 5) do return .ok ((← listAt s!"/proc/self/fd/{← folderOf k h}").toList.map (·.fileName))
  | .peek p => unlessBroken k (.error 5) (peek k p)
  | .remove p => unlessBroken k (.error 5) (perform k (.remove p))
  | .letGo => letGo k
  | .forget run => catching false do Sys.removeFile (Sys.joinPath (← listFolder) run)
  | .close fd => do let _ ← Posix.syscall6 3 fd 0 0 0 0 0

theorem unlessBroken_refuses {α : Type} {k : Kit} {s m : Moment} (broken : (k.broken.get : BaseIO Bool) s = .mk true m) (no : α) (x : IO α) :
    unlessBroken k no x s = .mk no m :=
  (mk_then broken).trans (by rw [ite_eq_left rfl]; rfl)

def StopsOnceBroken (k : Kit) (does : (c : Ask) → BaseIO (Reply c)) : Prop :=
  ∀ s m, (k.broken.get : BaseIO Bool) s = .mk true m →
    (∀ p, does (.remove p) s = .mk (.error 5) m) ∧ (∀ p, does (.peek p) s = .mk (.error 5) m) ∧ (∀ h, does (.list h) s = .mk (.error 5) m) ∧
    (∀ f, does (.enter f) s = .mk (.error 5) m) ∧ (∀ fd, does (.read fd) s = .mk (.error 5) m) ∧ ∀ run, does (.open run) s = .mk (.error 5) m

theorem does_nothing_once_broken (k : Kit) : StopsOnceBroken k (does k) := fun _ _ broken =>
  ⟨fun _ => unlessBroken_refuses broken _ _, fun _ => unlessBroken_refuses broken _ _, fun _ => unlessBroken_refuses broken _ _,
    fun _ => unlessBroken_refuses broken _ _, fun _ => unlessBroken_refuses broken _ _, fun _ => unlessBroken_refuses broken _ _⟩

def Passes {α β : Type} (y : BaseIO β) (s : Moment) (x : IO α) (m : Moment) (f : α → β) (no : β) : Prop :=
  (∀ a e, x m = .ok a e → y s = .mk (f a) e) ∧ ∀ why e, x m = .error why e → y s = .mk no e

def After {α β : Type} (y : BaseIO β) (s : Moment) (x : IO α) (m : Moment) (no : β) (next : α → Moment → Prop) : Prop :=
  (∀ a n, x m = .ok a n → next a n) ∧ ∀ why n, x m = .error why n → y s = .mk no n

structure AnswersFromTheCalls (k : Kit) (does : (c : Ask) → BaseIO (Reply c)) : Prop where
  runs : ∀ s, After (does .runs) s listFolder s [] fun dir n => Passes (does .runs) s (listAt dir) n (fun all => all.toList.map (·.fileName)) []
  lock : ∀ fd s, Passes (does (.lock fd)) s (lockRun fd) s id false
  uid : ∀ s, does .uid s = whoAmI s
  forget : ∀ run s, After (does (.forget run)) s listFolder s false fun dir n =>
    Passes (does (.forget run)) s (IO.FS.removeFile (Sys.joinPath dir run)) n (fun _ => true) false
  close : ∀ fd s r e, (Posix.syscall6 3 fd 0 0 0 0 0 : BaseIO USize) s = .mk r e → does (.close fd) s = .mk () e
  letGo : LetsGo k (does .letGo)
  «open» : ∀ run s m, (k.broken.get : BaseIO Bool) s = .mk false m → After (does (.open run)) s listFolder m (.error 5) fun dir n =>
    Passes (does (.open run)) s (openPath k (0 - 100) (Sys.joinPath dir run) 0o2400002) n (fun fd => if failed fd then .error (errno fd) else .ok fd) (.error 5)
  read : ∀ fd s m, (k.broken.get : BaseIO Bool) s = .mk false m → Passes (does (.read fd)) s (readRest k fd .empty 65536) m id (.error 5)
  enter : ∀ folder s m, (k.broken.get : BaseIO Bool) s = .mk false m → Passes (does (.enter folder)) s (openFolder k folder) m id (.error 5)
  list : ∀ h s m, (k.broken.get : BaseIO Bool) s = .mk false m → After (does (.list h)) s (folderOf k h) m (.error 5) fun fd n =>
    Passes (does (.list h)) s (listAt s!"/proc/self/fd/{fd}") n (fun all => .ok (all.toList.map (·.fileName))) (.error 5)
  peek : ∀ p s m, (k.broken.get : BaseIO Bool) s = .mk false m → Passes (does (.peek p)) s (peek k p) m id (.error 5)
  remove : ∀ p s m, (k.broken.get : BaseIO Bool) s = .mk false m → Passes (does (.remove p)) s (perform k (.remove p)) m id (.error 5)

theorem catching_ok {α : Type} {no : α} {x : IO α} {s e : Moment} {a : α} (h : x s = .ok a e) : catching no x s = .mk a e :=
  mk_then (show x.toBaseIO s = .mk (.ok a) e by unfold EIO.toBaseIO; rw [h])

theorem catching_error {α : Type} {no : α} {x : IO α} {s e : Moment} {why : IO.Error} (h : x s = .error why e) : catching no x s = .mk no e :=
  mk_then (show x.toBaseIO s = .mk (.error why) e by unfold EIO.toBaseIO; rw [h])

theorem unlessBroken_whole {α : Type} {k : Kit} {s m : Moment} (whole : (k.broken.get : BaseIO Bool) s = .mk false m) (no : α) (x : IO α) :
    unlessBroken k no x s = catching no x m :=
  (mk_then whole).trans (by rw [ite_eq_right (by decide)])

theorem try_ok {α : Type} {x : IO α} {f : IO.Error → IO α} {s e : Moment} {a : α} (h : x s = .ok a e) : (tryCatch x f) s = .ok a e := by
  have g : tryCatch x f = EST.tryCatch x f := rfl
  rw [g]
  simp only [EST.tryCatch, h]

theorem try_error {α : Type} {x : IO α} {f : IO.Error → IO α} {s e : Moment} {why : IO.Error} (h : x s = .error why e) : (tryCatch x f) s = f why e := by
  have g : tryCatch x f = EST.tryCatch x f := rfl
  rw [g]
  simp only [EST.tryCatch, h]

theorem removeFile_says_what_happened (path : String) (s : Moment) :
    (∀ e, IO.FS.removeFile path s = .ok () e → Sys.removeFile path s = .ok true e) ∧
      ∀ why e, IO.FS.removeFile path s = .error why e → Sys.removeFile path s = .ok false e :=
  ⟨fun _ h => (show Sys.removeFile path s = _ from bind_ok (try_ok (bind_ok h))).trans rfl, fun _ _ h => (show Sys.removeFile path s = _ from bind_ok (try_error (bind_error h))).trans rfl⟩

theorem does_answers_from_the_calls (k : Kit) : AnswersFromTheCalls k (does k) where
  runs _ := ⟨fun _ _ l => ⟨fun _ _ h => catching_ok ((bind_ok l).trans (bind_ok h)), fun _ _ h => catching_error ((bind_ok l).trans (bind_error h))⟩,
    fun _ _ l => catching_error (bind_error l)⟩
  lock _ _ := ⟨fun _ _ h => catching_ok h, fun _ _ h => catching_error h⟩
  uid _ := rfl
  forget _ _ := ⟨fun _ n l => ⟨fun _ _ h => catching_ok ((bind_ok l).trans ((removeFile_says_what_happened _ n).1 _ h)),
    fun _ _ h => catching_ok ((bind_ok l).trans ((removeFile_says_what_happened _ n).2 _ _ h))⟩, fun _ _ l => catching_error (bind_error l)⟩
  close _ _ _ _ h := mk_then h
  letGo := letGo_closes_each_held_folder_once k
  «open» _ _ _ w := ⟨fun _ _ l => ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok ((bind_ok l).trans (bind_ok h))),
    fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error ((bind_ok l).trans (bind_error h)))⟩,
    fun _ _ l => (unlessBroken_whole w _ _).trans (catching_error (bind_error l))⟩
  read _ _ _ w := ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok h), fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error h)⟩
  enter _ _ _ w := ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok h), fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error h)⟩
  list _ _ _ w := ⟨fun _ _ l => ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok ((bind_ok l).trans (bind_ok h))),
    fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error ((bind_ok l).trans (bind_error h)))⟩,
    fun _ _ l => (unlessBroken_whole w _ _).trans (catching_error (bind_error l))⟩
  peek _ _ _ w := ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok h), fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error h)⟩
  remove _ _ _ w := ⟨fun _ _ h => (unlessBroken_whole w _ _).trans (catching_ok h), fun _ _ h => (unlessBroken_whole w _ _).trans (catching_error h)⟩

theorem a_removal_is_ok_only_if_unlinkat_was (k : Kit) (p : Place) (s m e : Moment) (whole : (k.broken.get : BaseIO Bool) s = .mk false m)
    (did : does k (.remove p) s = .mk (.ok ()) e) :
    ∃ a dir b r, folderOf k p.home a = .ok dir b ∧ (Posix.syscall6 263 dir k.page 0 0 0 0 : BaseIO USize) b = .mk r e ∧ failed r = false := by
  have pass := (does_answers_from_the_calls k).remove p s m whole
  cases h : perform k (.remove p) m with
  | error why n =>
    have := did.symm.trans (pass.2 why n h)
    cases this
  | ok a n =>
    have := did.symm.trans (pass.1 a n h)
    cases this
    obtain ⟨_, a, _, h⟩ := ok_bind h
    obtain ⟨dir, b, f, h⟩ := ok_bind h
    obtain ⟨r, c, u, h⟩ := ok_bind h
    rw [pure_ok] at h
    injection h with good same
    cases same
    exact ⟨a, dir, b, r, f, ok_lift u, (plain_iff r).1.1 good⟩

def go {α : Type} (does : (c : Ask) → BaseIO (Reply c)) : Plan α → BaseIO α
  | .done a => pure a
  | .ask c next => do go does (next (← does c))

def Traced (does : (c : Ask) → BaseIO (Reply c)) : Moment → List Step → Moment → Prop
  | s, [], e => e = s
  | s, t :: rest, e => ∃ m, does t.ask s = .mk t.reply m ∧ Traced does m rest e

theorem go_walks {α : Type} (does : (c : Ask) → BaseIO (Reply c)) (p : Plan α) :
    ∀ s, ∃ t, Walks p t (go does p s).val ∧ Traced does s t (go does p s).state := by
  induction p with
  | done a => exact fun s => ⟨[], .done a, rfl⟩
  | ask c next ih =>
    intro s
    obtain ⟨t, w, tr⟩ := ih (does c s).val (does c s).state
    exact ⟨⟨c, (does c s).val⟩ :: t, .ask c next _ t _ w, ⟨(does c s).state, rfl, tr⟩⟩

def sweep (k : Kit) : BaseIO Nat := go (does k) plan

theorem sweep_removes_only_what_it_may (k : Kit) (s : Moment) :
    ∃ t, Walks plan t (sweep k s).val ∧ Traced (does k) s t (sweep k s).state ∧ Fine .start t :=
  let ⟨t, w, tr⟩ := go_walks (does k) plan s
  ⟨t, w, tr, plan_sweeps_safely t _ w⟩

theorem madeBy_iff (run s : String) : madeBy run s = true ↔
    ∃ count : List Char, s.toList = run.toList ++ '-' :: count ∧ count ≠ [] ∧ ∀ c ∈ count, c.isDigit = true := by
  unfold madeBy
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
  constructor
  · rintro ⟨⟨t, d⟩, a⟩
    refine ⟨s.toList.drop (run.toList ++ ['-']).length, ?_, d, a⟩
    rw [← List.take_append_drop (run.toList ++ ['-']).length s.toList, t]
    simp
  · rintro ⟨count, e, d, a⟩
    rw [e]
    have : run.toList ++ '-' :: count = (run.toList ++ ['-']) ++ count := by simp
    rw [this]
    simp only [List.take_left', List.drop_left', true_and]
    exact ⟨d, a⟩

theorem madeBy_names_of_the_run (run : Name) (n : Nat) : madeBy run.1 (named run n).1 = true := by
  rw [madeBy_iff]
  refine ⟨n.repr.toList, by simp [named], by simp [Nat.toList_repr], fun c hc => ?_⟩
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem isRun_iff (s : String) : isRun s = true ↔
    ∃ h : List Char, s.toList = ".cleanker-".toList ++ h ∧ h.length = 32 ∧ ∀ c ∈ h, hexDigit c = true := by
  unfold isRun
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨l, t⟩, a⟩
    refine ⟨s.toList.drop 10, ?_, by simp [l], a⟩
    rw [← List.take_append_drop 10 s.toList, t]
    simp
  · rintro ⟨h, e, l, a⟩
    rw [e]
    refine ⟨⟨by simp [l], by simp⟩, ?_⟩
    simpa using a

theorem isRun_names_every_run (b : ByteArray) (h : b.size = 16) : isRun (".cleanker-" ++ hex b) = true := by
  rw [isRun_iff]
  obtain ⟨l, a⟩ := hex_digits b
  exact ⟨(hex b).toList, by simp, by omega, a⟩

def folderText (folders : List String) : ByteArray := folders.foldl (fun b f => b ++ f.toUTF8.push 0) .empty

theorem folderText_ends_each_with_zero (folders : List String) :
    (folderText folders).data.toList = folders.flatMap fun f => f.toUTF8.data.toList ++ [0] := by
  have go : ∀ (fs : List String) (acc : ByteArray), (fs.foldl (fun b f => b ++ f.toUTF8.push 0) acc).data.toList =
      acc.data.toList ++ fs.flatMap fun f => f.toUTF8.data.toList ++ [0] := by
    intro fs
    induction fs with
    | nil => intro acc; simp
    | cons f rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      simp [ByteArray.data_append, ByteArray.data_push, List.append_assoc]
  simpa [folderText] using go folders .empty

def listFd (k : Kit) : IO USize := do
  match ← k.list.get with
  | some fd => return fd
  | none =>
    let dir ← listFolder
    IO.FS.createDirAll dir
    let fd ← openPath k (0 - 100) (Sys.joinPath dir k.run.1) 0o2400302
    match failed fd with
    | true => throw (.userError "the list of folders cannot be opened")
    | false =>
      match ← lockRun fd with
      | false => throw (.userError "the list of folders cannot be locked")
      | true =>
        k.list.set (some fd)
        return fd

theorem listFd_is_kept_or_locked (k : Kit) (s : Moment) :
    match listFd k s with
    | .ok fd _ => Read k.list (some fd) ∨ ∃ m n, lockRun fd m = .ok true n
    | .error _ _ => True := by
  cases did : listFd k s with
  | error _ _ => trivial
  | ok fd e =>
    obtain ⟨got, m, g, did⟩ := ok_bind did
    cases got with
    | some x =>
      dsimp only at did
      rw [pure_ok] at did
      cases did
      exact .inl (ok_read g)
    | none =>
      dsimp only at did
      obtain ⟨_, _, _, did⟩ := ok_bind did
      obtain ⟨_, _, _, did⟩ := ok_bind did
      obtain ⟨fd', _, _, did⟩ := ok_bind did
      dsimp only
      cases h : failed fd' with
      | true =>
        rw [h] at did
        cases did
      | false =>
        rw [h] at did
        obtain ⟨locked, n1, l, did⟩ := ok_bind did
        cases locked with
        | false => cases did
        | true =>
          obtain ⟨_, _, _, did⟩ := ok_bind did
          rw [pure_ok] at did
          cases did
          exact .inr ⟨_, _, l⟩

def noteFolders (k : Kit) (edits : List Edit) : IO Unit := do
  if ← k.broken.get then throw (.userError "the pipe broke")
  let fd ← listFd k
  let text := folderText (edits.map (·.folder))
  match ← writeFrom k fd text 0 (text.size / 65536 + 1) with
  | .ok n => if n = text.size then return else throw (.userError "the list of folders cannot be written")
  | .error _ => throw (.userError "the list of folders cannot be written")

theorem noteFolders_writes_every_folder_on_a_whole_pipe (k : Kit) (edits : List Edit) (s : Moment) :
    match noteFolders k edits s with
    | .ok _ e => ∃ n fd m, (k.broken.get : BaseIO Bool) s = .mk false n ∧ listFd k n = .ok fd m ∧ writeFrom k fd (folderText (edits.map (·.folder))) 0
        ((folderText (edits.map (·.folder))).size / 65536 + 1) m = .ok (.ok (folderText (edits.map (·.folder))).size) e
    | .error _ _ => True := by
  cases did : noteFolders k edits s with
  | error _ _ => trivial
  | ok _ e =>
    obtain ⟨b, o, g, did⟩ := ok_bind did
    cases b with
    | true => cases did
    | false =>
    obtain ⟨fd, m, l, did⟩ := ok_bind did
    obtain ⟨r, n, w, did⟩ := ok_bind did
    cases r with
    | error _ => cases did
    | ok size =>
      dsimp only at did
      split at did
      · next same =>
        rw [pure_ok] at did
        cases did
        exact ⟨o, fd, m, ok_lift g, l, by rw [same] at w; exact w⟩
      · cases did

def clean (k : Kit) : BaseIO Bool := return (← k.list.get).isSome && !(← k.left.get)

theorem clean_only_with_a_list_and_no_leftover (k : Kit) (s : Moment) :
    if (clean k s).val = true then (∃ fd, Read k.list (some fd)) ∧ Read k.left false else True := by
  unfold clean
  split
  · next yes =>
    have g : ((k.list.get : BaseIO (Option USize)) >>= fun a => do
        let b ← (k.left.get : BaseIO Bool)
        pure (a.isSome && !b)) =
        ST.bind (k.list.get : BaseIO (Option USize)) (fun a => do
          let b ← (k.left.get : BaseIO Bool)
          pure (a.isSome && !b)) := rfl
    rw [g] at yes
    simp only [ST.bind] at yes
    cases h1 : (k.list.get : BaseIO (Option USize)) s with
    | mk list m =>
      rw [h1] at yes
      dsimp only at yes
      cases h2 : (k.left.get : BaseIO Bool) m with
      | mk left n =>
        simp only [Bind.bind, ST.bind] at yes
        rw [h2] at yes
        dsimp only at yes
        change list.isSome && !left = true at yes
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists] at yes
        obtain ⟨⟨fd, some_e⟩, left_false⟩ := yes
        have lf : left = false := by simpa using left_false
        exact ⟨⟨fd, s, m, by rw [h1, some_e]⟩, ⟨m, n, by rw [h2, lf]⟩⟩
  · trivial

def dropList (k : Kit) : IO Unit := do
  if ← clean k then
    let _ ← Sys.removeFile (Sys.joinPath (← listFolder) k.run.1)

theorem dropList_keeps_a_list_with_leftovers (k : Kit) (s : Moment) :
    match dropList k s with
    | .ok _ e => (clean k s).val = false → e = (clean k s).state
    | .error _ _ => True := by
  cases did : dropList k s with
  | error _ _ => trivial
  | ok _ e =>
    intro no
    obtain ⟨b, m, g, did⟩ := ok_bind did
    have g := ok_lift g
    rw [g] at no ⊢
    cases no
    rw [ite_eq_right (by decide)] at did
    rw [pure_ok] at did
    cases did
    rfl

end Cleanker.Sweep
