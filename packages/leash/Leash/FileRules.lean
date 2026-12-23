namespace Leash.FileRules

abbrev Bytes := List UInt8

inductive Kind where
  | missing | regular | other
  deriving DecidableEq

inductive Stream where
  | out | err
  deriving DecidableEq

inductive Which where
  | out | err | both
  deriving DecidableEq

def Which.covers : Which → Stream → Bool
  | .both, _ | .out, .out | .err, .err => true
  | _, _ => false

inductive Op where
  | replace | force | append
  deriving DecidableEq

structure Redir where
  which : Which
  op : Op
  words : List String

inductive Step where
  | file (r : Redir)
  | join (s to : Stream)

structure Open where
  which : Which
  path : String
  create : Bool
  mustBeNew : Bool
  empty : Bool
  append : Bool
  mode : Nat

inductive Event where
  | looked (path : String) (saw : Kind)
  | opened (o : Open) (ok : Bool)
  | lookedAgain (saw : Kind)
  | joined (s to : Stream) (ok : Bool)
  | started
  | wrote (s : Stream) (asked : Bytes) (took : Option Nat)

abbrev Pieces := List (Stream × Bytes)

inductive Cmd where
  | builtin (says : Pieces) (code : Nat)
  | program (code : Nat)
  | group (code : Nat)
  | nothing (code : Nat)

def readWriteForAll : Nat := 0o666

def normal (r : Redir) (p : String) : Open :=
  ⟨r.which, p, true, false, r.op != .append, r.op == .append, readWriteForAll⟩

def onlyNew (r : Redir) (p : String) : Open := ⟨r.which, p, true, true, false, false, readWriteForAll⟩

def asItIs (r : Redir) (p : String) : Open := ⟨r.which, p, false, false, false, false, readWriteForAll⟩

def guarded (keep : Bool) (r : Redir) : Bool := keep && r.op == .replace

theorem asks_read_write_for_all (r : Redir) (p : String) :
    (normal r p).mode = 0o666 ∧ (onlyNew r p).mode = 0o666 ∧ (asItIs r p).mode = 0o666 := ⟨rfl, rfl, rfl⟩

def modeFor (o : Open) : Option IO.FS.Mode :=
  if o.create then some (if o.mustBeNew then .writeNew else if o.empty then .write else .append) else none

def Asks (o : Open) : Option IO.FS.Mode → Prop
  | some .write => o.create ∧ ¬o.mustBeNew ∧ o.empty ∧ ¬o.append
  | some .writeNew => o.create ∧ o.mustBeNew ∧ ¬o.empty ∧ ¬o.append
  | some .append => o.create ∧ ¬o.mustBeNew ∧ ¬o.empty ∧ o.append
  | some _ => False
  | none => ¬o.create ∧ ¬o.mustBeNew ∧ ¬o.empty ∧ ¬o.append

theorem modeFor_asks (r : Redir) (p : String) :
    Asks (normal r p) (modeFor (normal r p)) ∧ Asks (onlyNew r p) (modeFor (onlyNew r p)) ∧ Asks (asItIs r p) (modeFor (asItIs r p)) := by
  rcases r with ⟨_, _ | _ | _, _⟩ <;> simp [Asks, modeFor, normal, onlyNew, asItIs]

theorem guarded_iff (keep : Bool) (r : Redir) : guarded keep r = true ↔ keep = true ∧ r.op = .replace := by
  simp [guarded]

inductive Opens (keep : Bool) (r : Redir) : List Event → Bool → Prop where
  | notOneName : (∀ p, r.words ≠ [p]) → Opens keep r [] false
  | plain {p ok} : r.words = [p] → guarded keep r = false → Opens keep r [.opened (normal r p) ok] ok
  | regular {p} : r.words = [p] → guarded keep r = true → Opens keep r [.looked p .regular] false
  | missing {p ok} : r.words = [p] → guarded keep r = true →
      Opens keep r [.looked p .missing, .opened (onlyNew r p) ok] ok
  | deviceFails {p} : r.words = [p] → guarded keep r = true →
      Opens keep r [.looked p .other, .opened (asItIs r p) false] false
  | device {p saw ok} : r.words = [p] → guarded keep r = true → ok = (saw != .regular) →
      Opens keep r [.looked p .other, .opened (asItIs r p) true, .lookedAgain saw] ok

inductive Takes (keep : Bool) : Step → List Event → Bool → Prop where
  | file {r es ok} : Opens keep r es ok → Takes keep (.file r) es ok
  | join {s to ok} : Takes keep (.join s to) [.joined s to ok] ok

inductive OpensAll (keep : Bool) : List Step → List Event → Bool → Prop where
  | done : OpensAll keep [] [] true
  | fails {r rs es} : Takes keep r es false → OpensAll keep (r :: rs) es false
  | next {r rs es es' ok} : Takes keep r es true → OpensAll keep rs es' ok → OpensAll keep (r :: rs) (es ++ es') ok

inductive Writes (s : Stream) : Bytes → List Event → Bool → Prop where
  | done : Writes s [] [] true
  | fails {left} : left ≠ [] → Writes s left [.wrote s left none] false
  | part {left n es ok} : 0 < n → n ≤ left.length → Writes s (left.drop n) es ok →
      Writes s left (.wrote s left (some n) :: es) ok

inductive Says : List Stream → Pieces → List Event → List Stream → Prop where
  | done {broken} : Says broken [] [] broken
  | skip {broken s b ps es broken'} : s ∈ broken → Says broken ps es broken' → Says broken ((s, b) :: ps) es broken'
  | next {broken s b ps es ok es' broken'} : s ∉ broken → Writes s b es ok →
      Says (if ok then broken else s :: broken) ps es' broken' → Says broken ((s, b) :: ps) (es ++ es') broken'

inductive Runs : Cmd → List Event → Nat → Prop where
  | builtin {ps code es broken} : Says [] ps es broken →
      Runs (.builtin ps code) (.started :: es) (if .out ∈ broken ∧ code = 0 then 1 else code)
  | program {code} : Runs (.program code) [.started] code
  | group {code} : Runs (.group code) [.started] code
  | nothing {code} : Runs (.nothing code) [] code

inductive Allowed (keep : Bool) (rs : List Step) (cmd : Cmd) : List Event → Nat → Prop where
  | refused {es} : OpensAll keep rs es false → Allowed keep rs cmd es 1
  | ran {es es' status} : OpensAll keep rs es true → Runs cmd es' status → Allowed keep rs cmd (es ++ es') status

structure World where
  look : List Event → String → Kind
  opens : List Event → Open → Bool
  again : List Event → Kind
  joins : List Event → Stream → Stream → Bool
  write : List Event → Stream → Bytes → Option Nat
  some_but_not_too_many : ∀ past s b n, write past s b = some n → 0 < n ∧ n ≤ b.length

def World.Said (w : World) (past : List Event) : Event → Prop
  | .looked p saw => w.look past p = saw
  | .opened o ok => w.opens past o = ok
  | .lookedAgain saw => w.again past = saw
  | .joined s to ok => w.joins past s to = ok
  | .started => True
  | .wrote s b took => w.write past s b = took

def World.Fits (w : World) : List Event → List Event → Prop
  | _, [] => True
  | past, e :: es => w.Said past e ∧ w.Fits (past ++ [e]) es

theorem fits_append {w : World} : ∀ {a b past}, w.Fits past (a ++ b) ↔ w.Fits past a ∧ w.Fits (past ++ a) b
  | [], b, past => by simp [World.Fits]
  | e :: a, b, past => by simp [World.Fits, fits_append (a := a), and_assoc]

theorem opens_one {w : World} {keep r past es ok es' ok'} (h : Opens keep r es ok) (f : w.Fits past es)
    (h' : Opens keep r es' ok') (f' : w.Fits past es') : es = es' ∧ ok = ok' := by
  cases h <;> cases h' <;> simp_all [World.Fits, World.Said]

theorem takes_one {w : World} {keep r past es ok es' ok'} (h : Takes keep r es ok) (f : w.Fits past es)
    (h' : Takes keep r es' ok') (f' : w.Fits past es') : es = es' ∧ ok = ok' := by
  cases h with
  | file h => cases h' with | file h' => exact opens_one h f h' f'
  | join => cases h' with | join => simp_all [World.Fits, World.Said]

theorem opensAll_one {w : World} {keep rs es ok} (h : OpensAll keep rs es ok) :
    ∀ {past es' ok' tail tail'}, w.Fits past (es ++ tail) → OpensAll keep rs es' ok' → w.Fits past (es' ++ tail') → es = es' ∧ ok = ok' := by
  induction h with
  | done => intro _ _ _ _ _ _ h' _; cases h'; exact ⟨rfl, rfl⟩
  | fails h =>
    intro _ _ _ _ _ f h' f'
    cases h' with
    | fails h' => exact ⟨(takes_one h (fits_append.mp f).1 h' (fits_append.mp f').1).1, rfl⟩
    | next h' _ =>
      rw [List.append_assoc] at f'
      cases (takes_one h (fits_append.mp f).1 h' (fits_append.mp f').1).2
  | next h _ ih =>
    intro _ _ _ _ _ f h' f'
    rw [List.append_assoc] at f
    cases h' with
    | fails h' => cases (takes_one h (fits_append.mp f).1 h' (fits_append.mp f').1).2
    | next h' h2' =>
      rw [List.append_assoc] at f'
      obtain ⟨rfl, _⟩ := takes_one h (fits_append.mp f).1 h' (fits_append.mp f').1
      obtain ⟨rfl, rfl⟩ := ih (fits_append.mp f).2 h2' (fits_append.mp f').2
      exact ⟨rfl, rfl⟩

theorem writes_one {w : World} {s left es ok} (h : Writes s left es ok) :
    ∀ {past es' ok' tail tail'}, w.Fits past (es ++ tail) → Writes s left es' ok' → w.Fits past (es' ++ tail') → es = es' ∧ ok = ok' := by
  induction h with
  | done =>
    intro _ _ _ _ _ _ h' _
    cases h' with
    | done => exact ⟨rfl, rfl⟩
    | fails h => exact absurd rfl h
    | part h1 h2 _ => simp at h2; omega
  | fails h =>
    intro _ _ _ _ _ f h' f'
    cases h' with
    | done => exact absurd rfl h
    | fails _ => exact ⟨rfl, rfl⟩
    | part _ _ _ => simp [World.Fits, World.Said] at f f'; simp_all
  | part h1 h2 _ ih =>
    intro _ _ _ _ _ f h' f'
    cases h' with
    | done => simp at h2; omega
    | fails _ => simp [World.Fits, World.Said] at f f'; simp_all
    | part _ _ h' =>
      obtain ⟨a, f⟩ := f
      obtain ⟨b, f'⟩ := f'
      simp only [World.Said] at a b
      cases Option.some.inj (a.symm.trans b)
      obtain ⟨rfl, rfl⟩ := ih f h' f'
      exact ⟨rfl, rfl⟩

theorem says_one {w : World} {broken ps es after} (h : Says broken ps es after) :
    ∀ {past es' after'}, w.Fits past es → Says broken ps es' after' → w.Fits past es' → es = es' ∧ after = after' := by
  induction h with
  | done => intro _ _ _ _ h' _; cases h'; exact ⟨rfl, rfl⟩
  | skip hs _ ih =>
    intro _ _ _ f h' f'
    cases h' with
    | skip _ h' => exact ih f h' f'
    | next hn _ _ => exact absurd hs hn
  | next hn hw _ ih =>
    intro _ _ _ f h' f'
    cases h' with
    | skip hs _ => exact absurd hs hn
    | next _ hw' h' =>
      obtain ⟨rfl, rfl⟩ := writes_one hw f hw' f'
      obtain ⟨rfl, rfl⟩ := ih (fits_append.mp f).2 h' (fits_append.mp f').2
      exact ⟨rfl, rfl⟩

theorem runs_one {w : World} {cmd past es st es' st'} (h : Runs cmd es st) (f : w.Fits past es) (h' : Runs cmd es' st')
    (f' : w.Fits past es') : es = es' ∧ st = st' := by
  cases h with
  | builtin a =>
    cases h' with
    | builtin a' =>
      obtain ⟨rfl, rfl⟩ := says_one a f.2 a' f'.2
      exact ⟨rfl, rfl⟩
  | program => cases h'; exact ⟨rfl, rfl⟩
  | group => cases h'; exact ⟨rfl, rfl⟩
  | nothing => cases h'; exact ⟨rfl, rfl⟩

theorem one_outcome {w : World} {keep rs cmd es st es' st'} (h : Allowed keep rs cmd es st) (f : w.Fits [] es)
    (h' : Allowed keep rs cmd es' st') (f' : w.Fits [] es') : es = es' ∧ st = st' := by
  cases h with
  | refused h =>
    cases h' with
    | refused h' => exact ⟨(opensAll_one (tail := []) (tail' := []) h (by simpa using f) h' (by simpa using f')).1, rfl⟩
    | ran h' _ => cases (opensAll_one (tail := []) h (by simpa using f) h' f').2
  | ran h r =>
    cases h' with
    | refused h' => cases (opensAll_one (tail' := []) h f h' (by simpa using f')).2
    | ran h' r' =>
      obtain ⟨rfl, _⟩ := opensAll_one h f h' f'
      obtain ⟨rfl, rfl⟩ := runs_one r (fits_append.mp f).2 r' (fits_append.mp f').2
      exact ⟨rfl, rfl⟩

structure Disk where
  leads : String → Option Nat
  holds : Nat → Option Bytes

structure OpenEffect (o : Open) (ok : Bool) (before after : Disk) : Prop where
  failed : ok = false → after = before
  names : ∀ p i, before.leads p = some i → after.leads p = some i
  others : ∀ i b, before.leads o.path ≠ some i → before.holds i = some b → after.holds i = some b
  created : ok = true → before.leads o.path = none → ∃ i, after.leads o.path = some i ∧ before.holds i = none ∧ after.holds i = some []
  emptied : ok = true → o.empty = true → ∀ i b, before.leads o.path = some i → before.holds i = some b → after.holds i = some []
  kept : ok = true → o.empty = false → ∀ i b, before.leads o.path = some i → before.holds i = some b → after.holds i = some b
  wasNew : ok = true → o.mustBeNew = true → before.leads o.path = none

structure WriteEffect (i : Nat) (took : Bytes) (before after : Disk) : Prop where
  names : ∀ p j, before.leads p = some j → after.leads p = some j
  others : ∀ j, j ≠ i → after.holds j = before.holds j
  added : ∀ b, before.holds i = some b → after.holds i = some (b ++ took)

structure Routes where
  goes : Stream → Option Nat
  last : Option Nat

def Routes.start : Routes := ⟨fun _ => none, none⟩

def Routes.opened (rt : Routes) (o : Open) (d : Disk) : Routes :=
  ⟨fun s => if o.which.covers s then d.leads o.path else rt.goes s, d.leads o.path⟩

def Routes.joined (rt : Routes) (s to : Stream) : Routes := ⟨fun t => if t = s then rt.goes to else rt.goes t, rt.last⟩

structure Elsewhere (rt : Routes) (before after : Disk) : Prop where
  names : ∀ p j, before.leads p = some j → after.leads p = some j
  untouched : ∀ i, rt.last = some i → after.holds i = before.holds i

inductive Happens : Routes → Disk → List Event → Routes → Disk → Prop where
  | done {rt d} : Happens rt d [] rt d
  | looked {rt d p saw es rt' d'} : Happens rt d es rt' d' → Happens rt d (.looked p saw :: es) rt' d'
  | lookedAgain {rt d saw es rt' d'} : (∀ i, rt.last = some i → saw ≠ .regular → d.holds i = none) → Happens rt d es rt' d' →
      Happens rt d (.lookedAgain saw :: es) rt' d'
  | started {rt d es rt' d'} : Happens rt d es rt' d' → Happens rt d (.started :: es) rt' d'
  | opened {rt d o d1 es rt' d'} : OpenEffect o true d d1 → Happens (rt.opened o d1) d1 es rt' d' →
      Happens rt d (.opened o true :: es) rt' d'
  | notOpened {rt d o d1 es rt' d'} : OpenEffect o false d d1 → Happens rt d1 es rt' d' → Happens rt d (.opened o false :: es) rt' d'
  | joined {rt d s to es rt' d'} : Happens (rt.joined s to) d es rt' d' → Happens rt d (.joined s to true :: es) rt' d'
  | notJoined {rt d s to es rt' d'} : Happens rt d es rt' d' → Happens rt d (.joined s to false :: es) rt' d'
  | wrote {rt d s b n i d1 es rt' d'} : rt.goes s = some i → WriteEffect i (b.take n) d d1 → Happens rt d1 es rt' d' →
      Happens rt d (.wrote s b (some n) :: es) rt' d'
  | wroteElsewhere {rt d s b took d1 es rt' d'} : rt.goes s = none → Elsewhere rt d d1 → Happens rt d1 es rt' d' →
      Happens rt d (.wrote s b took :: es) rt' d'
  | writeFailed {rt d s b i es rt' d'} : rt.goes s = some i → Happens rt d es rt' d' → Happens rt d (.wrote s b none :: es) rt' d'

theorem happens_append : ∀ {es rt d es' rt' d'}, Happens rt d (es ++ es') rt' d' →
    ∃ rt1 d1, Happens rt d es rt1 d1 ∧ Happens rt1 d1 es' rt' d'
  | [], _, _, _, _, _, h => ⟨_, _, .done, h⟩
  | _ :: _, _, _, _, _, _, h => by
    cases h with
    | looked h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .looked a, b⟩
    | lookedAgain e h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .lookedAgain e a, b⟩
    | started h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .started a, b⟩
    | opened e h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .opened e a, b⟩
    | notOpened e h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .notOpened e a, b⟩
    | joined h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .joined a, b⟩
    | notJoined h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .notJoined a, b⟩
    | wrote c e h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .wrote c e a, b⟩
    | wroteElsewhere c e h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .wroteElsewhere c e a, b⟩
    | writeFailed c h => obtain ⟨_, _, a, b⟩ := happens_append h; exact ⟨_, _, .writeFailed c a, b⟩

theorem names_kept {rt d es rt' d'} (h : Happens rt d es rt' d') : ∀ p i, d.leads p = some i → d'.leads p = some i := by
  induction h with
  | done => exact fun _ _ h => h
  | looked _ ih | lookedAgain _ _ ih | started _ ih | joined _ ih | notJoined _ ih | writeFailed _ _ ih => exact ih
  | opened e _ ih | notOpened e _ ih | wrote _ e _ ih | wroteElsewhere _ e _ ih => exact fun p i h => ih p i (e.names p i h)

def sent (goes : Stream → Bool) : Pieces → Bytes
  | [] => []
  | (s, b) :: ps => (if goes s then b else []) ++ sent goes ps

def here (rt : Routes) (i : Nat) (s : Stream) : Bool := rt.goes s == some i

theorem writes_land {s left es ok} (h : Writes s left es ok) : ∀ {rt d rt' d' i b}, Happens rt d es rt' d' →
    rt.last = some i → d.holds i = some b → rt' = rt ∧ (∀ p j, d.leads p = some j → d'.leads p = some j) ∧
      ∃ got rest, left = got ++ rest ∧ (ok = true → rest = []) ∧ d'.holds i = some (b ++ if here rt i s then got else []) := by
  induction h with
  | done => intro _ _ _ _ _ _ g _ hb; cases g; exact ⟨rfl, fun _ _ h => h, [], [], rfl, fun _ => rfl, by simp [hb]⟩
  | @fails left _ =>
    intro _ _ _ _ _ _ g hl hb
    cases g with
    | wroteElsewhere _ e g => cases g; exact ⟨rfl, e.names, [], left, rfl, nofun, by rw [e.untouched _ hl, hb]; simp⟩
    | writeFailed _ g => cases g; exact ⟨rfl, fun _ _ h => h, [], left, rfl, nofun, by simp [hb]⟩
  | @part left n es ok _ _ _ ih =>
    intro rt _ _ _ i b g hl hb
    cases g with
    | @wrote _ _ _ _ _ j _ _ _ _ hj e g =>
      rcases Decidable.em (i = j) with rfl | hne
      · obtain ⟨a1, a2, got, rest, a3, a4, a5⟩ := ih g hl (e.added _ hb)
        exact ⟨a1, fun p j h => a2 p j (e.names p j h), left.take n ++ got, rest,
          by rw [List.append_assoc, ← a3, List.take_append_drop], a4, by rw [a5]; simp [here, hj]⟩
      · obtain ⟨a1, a2, got, rest, a3, a4, a5⟩ := ih g hl ((e.others _ hne).trans hb)
        exact ⟨a1, fun p j h => a2 p j (e.names p j h), left.take n ++ got, rest,
          by rw [List.append_assoc, ← a3, List.take_append_drop], a4, by rw [a5]; simp [here, hj, Ne.symm hne]⟩
    | wroteElsewhere hj e g =>
      obtain ⟨a1, a2, got, rest, a3, a4, a5⟩ := ih g hl ((e.untouched _ hl).trans hb)
      exact ⟨a1, fun p j h => a2 p j (e.names p j h), left.take n ++ got, rest,
        by rw [List.append_assoc, ← a3, List.take_append_drop], a4, by rw [a5]; simp [here, hj]⟩

theorem failed_write {s left es} (h : Writes s left es false) : ∃ b, .wrote s b none ∈ es := by
  generalize hf : false = ok at h
  induction h with
  | done => cases hf
  | @fails left _ => exact ⟨left, by simp⟩
  | part _ _ _ ih => obtain ⟨b, hb⟩ := ih hf; exact ⟨b, by simp [hb]⟩

theorem says_land {broken ps es after} (h : Says broken ps es after) : ∀ {rt d rt' d' i b}, Happens rt d es rt' d' →
    rt.last = some i → d.holds i = some b → (∀ p j, d.leads p = some j → d'.leads p = some j) ∧
      ∃ more, d'.holds i = some (b ++ more) ∧
        ((∀ s ∈ broken, here rt i s = false) → (∀ s x, here rt i s = true → .wrote s x none ∉ es) → more = sent (here rt i) ps) := by
  induction h with
  | done => intro _ _ _ _ _ _ g _ hb; cases g; exact ⟨fun _ _ h => h, [], by simp [hb], fun _ _ => rfl⟩
  | skip hs _ ih =>
    intro _ _ _ _ _ _ g hl hb
    obtain ⟨a1, more, a2, a3⟩ := ih g hl hb
    exact ⟨a1, more, a2, fun h1 h2 => by rw [a3 h1 h2, sent, h1 _ hs]; rfl⟩
  | @next broken s x ps es ok es' after hn hw _ ih =>
    intro rt _ _ _ i _ g hl hb
    obtain ⟨rt1, _, g1, g2⟩ := happens_append g
    obtain ⟨hrt, b1, got, rest, b2, b3, b4⟩ := writes_land hw g1 hl hb
    subst rt1
    obtain ⟨a1, more, a2, a3⟩ := ih g2 hl b4
    refine ⟨fun p j h => a1 p j (b1 p j h), _, by rw [a2, List.append_assoc], fun h1 h2 => ?_⟩
    have hok : here rt i s = true → ok = true := by
      intro hh
      rcases ok with _ | _
      · obtain ⟨y, hy⟩ := failed_write hw; exact absurd (List.mem_append_left _ hy) (h2 s y hh)
      · rfl
    rw [a3 ?_ fun t y ht hy => h2 t y ht (List.mem_append_right _ hy), sent]
    · rcases hh : here rt i s with _ | _
      · rfl
      · rw [b2, b3 (hok hh)]; simp
    · intro t ht
      rcases ok with _ | _
      · rcases List.mem_cons.mp ht with rfl | ht
        · rcases hh : here rt i t with _ | _
          · rfl
          · cases hok hh
        · exact h1 t ht
      · exact h1 t ht

theorem builtin_lands {ps code es st rt d rt' d' i b} (h : Runs (.builtin ps code) es st) (g : Happens rt d es rt' d')
    (hl : rt.last = some i) (hb : d.holds i = some b) : (∀ p j, d.leads p = some j → d'.leads p = some j) ∧
      ∃ more, d'.holds i = some (b ++ more) ∧ ((∀ s x, here rt i s = true → .wrote s x none ∉ es) → more = sent (here rt i) ps) := by
  cases h with
  | builtin h =>
    cases g with
    | started g =>
      obtain ⟨a1, more, a2, a3⟩ := says_land h g hl hb
      exact ⟨a1, more, a2, fun h2 => a3 nofun fun s x hs hx => h2 s x hs (by simp [hx])⟩

def joins (js : List (Stream × Stream)) : List Step := js.map fun j => .join j.1 j.2

def oneFile (before : List (Stream × Stream)) (r : Redir) (after : List (Stream × Stream)) : List Step :=
  joins before ++ .file r :: joins after

def follow {α : Type} (g : Stream → α) : List (Stream × Stream) → Stream → α
  | [] => g
  | (s, to) :: js => follow (fun t => if t = s then g to else g t) js

theorem follow_map {α β : Type} (f : α → β) : ∀ js (g : Stream → α) s, follow (fun t => f (g t)) js s = f (follow g js s)
  | [], _, _ => rfl
  | (s, to) :: js, g, t => by
    rw [follow, follow, ← follow_map f js]
    congr 1; funext u; split <;> rfl

theorem follow_same {α : Type} (a : α) : ∀ js, follow (fun _ => a) js = fun _ => a
  | [] => rfl
  | (_, _) :: js => by rw [follow]; simp only [ite_self]; exact follow_same a js

theorem opensAll_append {keep b} : ∀ {a es ok}, OpensAll keep (a ++ b) es ok →
    (ok = false ∧ OpensAll keep a es false) ∨ ∃ e1 e2, es = e1 ++ e2 ∧ OpensAll keep a e1 true ∧ OpensAll keep b e2 ok
  | [], es, _, h => .inr ⟨[], es, rfl, .done, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | fails h => exact .inl ⟨rfl, .fails h⟩
    | next h h' =>
      rcases opensAll_append h' with ⟨rfl, h3⟩ | ⟨e1, e2, rfl, h1, h2⟩
      · exact .inl ⟨rfl, .next h h3⟩
      · exact .inr ⟨_, e2, (List.append_assoc ..).symm, .next h h1, h2⟩

theorem joins_land {keep} : ∀ {js es ok rt d rt' d'}, OpensAll keep (joins js) es ok → Happens rt d es rt' d' →
    d' = d ∧ rt'.last = rt.last ∧ (ok = true → rt'.goes = follow rt.goes js)
  | [], _, _, _, _, _, _, h, g => by cases h; cases g; exact ⟨rfl, rfl, fun _ => rfl⟩
  | (_, _) :: js, _, _, _, _, _, _, h, g => by
    cases h with
    | fails h => cases h; cases g with | notJoined g => cases g; exact ⟨rfl, rfl, nofun⟩
    | next h h' =>
      cases h
      cases g with
      | joined g => obtain ⟨a, b, c⟩ := joins_land h' g; exact ⟨a, b, c⟩

theorem no_start {keep steps es ok} (h : OpensAll keep steps es ok) : .started ∉ es ∧ ∀ s b t, .wrote s b t ∉ es := by
  induction h with
  | done => simp
  | fails h =>
    cases h with
    | file h => cases h <;> simp
    | join => simp
  | next h _ ih =>
    cases h with
    | file h => cases h <;> simp_all
    | join => simp_all

def Safe (keep : Bool) : Step → Prop
  | .file r => r.op = .append ∨ guarded keep r = true
  | .join _ _ => True

theorem opens_keep {keep steps es ok} (h : OpensAll keep steps es ok) : (∀ st ∈ steps, Safe keep st) → ∀ {rt d rt' d' i b},
    Happens rt d es rt' d' → d.holds i = some b → d'.holds i = some b := by
  have one : ∀ {o ok d d1 i b}, OpenEffect o ok d d1 → o.empty = false → d.holds i = some b → d1.holds i = some b := by
    intro o ok d d1 i b e he hb
    rcases ok with _ | _
    · rw [e.failed rfl]; exact hb
    · rcases Decidable.em (d.leads o.path = some i) with hi | hi
      · exact e.kept rfl he _ _ hi hb
      · exact e.others _ _ hi hb
  have step : ∀ {st es ok rt d rt' d' i b}, Takes keep st es ok → Safe keep st → Happens rt d es rt' d' → d.holds i = some b → d'.holds i = some b := by
    intro st es ok rt d rt' d' i b h hs g hb
    cases h with
    | join => cases g with | joined g => cases g; exact hb | notJoined g => cases g; exact hb
    | @file r _ _ h =>
      cases h with
      | notOneName => cases g; exact hb
      | plain _ hg =>
        have he : ∀ p, (normal r p).empty = false := by
          rcases hs with hs | hs
          · simp [normal, hs]
          · rw [hg] at hs; cases hs
        cases g with | opened e g => cases g; exact one e (he _) hb | notOpened e g => cases g; exact one e (he _) hb
      | regular => cases g with | looked g => cases g; exact hb
      | missing => cases g with | looked g => cases g with | opened e g => cases g; exact one e rfl hb | notOpened e g => cases g; exact one e rfl hb
      | deviceFails => cases g with | looked g => cases g with | notOpened e g => cases g; exact one e rfl hb
      | device => cases g with | looked g => cases g with | opened e g => cases g with | lookedAgain _ g => cases g; exact one e rfl hb
  induction h with
  | done => intro _ _ _ _ _ _ _ g hb; cases g; exact hb
  | fails h => intro hs _ _ _ _ _ _ g hb; exact step h (hs _ (by simp)) g hb
  | next h _ ih =>
    intro hs _ _ _ _ _ _ g hb
    obtain ⟨_, _, g1, g2⟩ := happens_append g
    exact ih (fun st h => hs st (by simp [h])) g2 (step h (hs _ (by simp)) g1 hb)

theorem file_lands {keep r p es rt d rt' d'} (hp : r.words = [p]) (h : Opens keep r es true) (g : Happens rt d es rt' d') :
    ∃ o i, OpenEffect o true d d' ∧ o.path = p ∧ d'.leads p = some i ∧ rt'.last = some i ∧
      rt'.goes = (fun s => if r.which.covers s then some i else rt.goes s) ∧ (guarded keep r = false → o = normal r p) := by
  have at_ : ∀ {o d1}, OpenEffect o true d d1 → o.path = p → ∃ i, d1.leads p = some i := by
    intro o d1 e ho
    rcases hd : d.leads p with _ | i
    · obtain ⟨i, hi, _⟩ := e.created rfl (ho ▸ hd); exact ⟨i, ho ▸ hi⟩
    · exact ⟨i, e.names _ _ hd⟩
  cases h with
  | plain hq _ =>
    cases hp.symm.trans hq
    cases g with
    | opened e g =>
      cases g
      obtain ⟨i, hi⟩ := at_ e rfl
      exact ⟨_, i, e, rfl, hi, hi, by simp only [Routes.opened, normal, hi], fun _ => rfl⟩
  | missing hq hg =>
    cases hp.symm.trans hq
    cases g with
    | looked g =>
      cases g with
      | opened e g =>
        cases g
        obtain ⟨i, hi⟩ := at_ e rfl
        exact ⟨_, i, e, rfl, hi, hi, by simp only [Routes.opened, onlyNew, hi], fun h => by rw [hg] at h; cases h⟩
  | device hq hg _ =>
    cases hp.symm.trans hq
    cases g with
    | looked g =>
      cases g with
      | opened e g =>
        cases g with
        | lookedAgain _ g =>
          cases g
          obtain ⟨i, hi⟩ := at_ e rfl
          exact ⟨_, i, e, rfl, hi, hi, by simp only [Routes.opened, asItIs, hi], fun h => by rw [hg] at h; cases h⟩

def reaches (r : Redir) (after : List (Stream × Stream)) : Stream → Bool := follow r.which.covers after

def Whole (goes : Stream → Bool) (es : List Event) : Prop := ∀ s b, goes s = true → .wrote s b none ∉ es

theorem one_file {keep js r js' p ps code es st d rt d'} (hp : r.words = [p])
    (h : Allowed keep (oneFile js r js') (.builtin ps code) es st) (g : Happens .start d es rt d') (hs : .started ∈ es) :
    ∃ o i d1, OpenEffect o true d d1 ∧ o.path = p ∧ (guarded keep r = false → o = normal r p) ∧ d1.leads p = some i ∧ d'.leads p = some i ∧
      ∀ b, d1.holds i = some b → ∃ more, d'.holds i = some (b ++ more) ∧ (Whole (reaches r js') es → more = sent (reaches r js') ps) := by
  cases h with
  | refused h => exact absurd hs (no_start h).1
  | ran h hr =>
    obtain ⟨_, _, g, gr⟩ := happens_append g
    rcases opensAll_append h with ⟨h, _⟩ | ⟨e1, e2, rfl, h1, h2⟩
    · cases h
    · obtain ⟨_, _, g1, g2⟩ := happens_append g
      obtain ⟨rfl, _, b⟩ := joins_land h1 g1
      cases h2 with
      | next hf h3 =>
        cases hf with
        | file hf =>
          obtain ⟨_, _, g2, g3⟩ := happens_append g2
          obtain ⟨o, i, c1, c2, c3, c4, c5, c6⟩ := file_lands hp hf g2
          obtain ⟨rfl, k2, k3⟩ := joins_land h3 g3
          have hr' : ∀ {rt1 : Routes}, rt1.goes = follow (fun s => if r.which.covers s then some i else none) js' → here rt1 i = reaches r js' := by
            intro rt1 h
            funext s
            rw [here, h, reaches, ← follow_map (· == some i)]
            congr 1; funext t; cases r.which.covers t <;> simp
          have b0 := b rfl
          rw [show Routes.start.goes = fun _ => none from rfl, follow_same] at b0
          have k := hr' ((k3 rfl).trans (by rw [c5, b0]))
          refine ⟨o, i, _, c1, c2, c6, c3, ?_, fun b hb => ?_⟩
          · rcases hr with ⟨hr⟩
            cases gr with
            | started gr => exact names_kept gr _ _ c3
          · obtain ⟨_, more, m1, m2⟩ := builtin_lands hr gr (k2.trans c4) hb
            rw [k] at m2
            exact ⟨more, m1, fun hw => m2 fun s x hx hm => hw s x hx (by simp [hm])⟩

theorem append_keeps_old {keep js which js' p ps code es st d rt d' i old}
    (h : Allowed keep (oneFile js ⟨which, .append, [p]⟩ js') (.builtin ps code) es st) (g : Happens .start d es rt d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : ∃ more, d'.holds i = some (old ++ more) := by
  have safe : ∀ st ∈ oneFile js ⟨which, .append, [p]⟩ js', Safe keep st := by
    intro st hst
    simp only [oneFile, joins, List.mem_append, List.mem_cons, List.mem_map] at hst
    rcases hst with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> simp [Safe]
  cases h with
  | refused h => exact ⟨[], by rw [List.append_nil]; exact opens_keep h safe g hold⟩
  | ran h hr =>
    obtain ⟨o, j, d1, e, ho, hn, _, _, hm⟩ := one_file rfl (.ran h hr) g (List.mem_append_right _ (by cases hr with | builtin _ => simp))
    cases hn (by simp [guarded])
    have hj := e.names _ _ hi
    rcases Decidable.em (j = i) with rfl | hne
    · obtain ⟨more, hm, _⟩ := hm _ (e.kept rfl (by simp [normal]) _ _ hi hold); exact ⟨more, hm⟩
    · simp_all

theorem append_result {keep js which js' p ps code es st d rt d' i old}
    (h : Allowed keep (oneFile js ⟨which, .append, [p]⟩ js') (.builtin ps code) es st) (g : Happens .start d es rt d')
    (hs : .started ∈ es) (hw : Whole (reaches ⟨which, .append, [p]⟩ js') es) (hi : d.leads p = some i) (hold : d.holds i = some old) :
    d'.leads p = some i ∧ d'.holds i = some (old ++ sent (reaches ⟨which, .append, [p]⟩ js') ps) := by
  obtain ⟨o, j, d1, e, ho, hn, h1, h2, hm⟩ := one_file rfl h g hs
  cases hn (by simp [guarded])
  cases Option.some.inj (h1.symm.trans (e.names _ _ hi))
  obtain ⟨more, hm, hf⟩ := hm _ (e.kept rfl (by simp [normal]) _ _ hi hold)
  exact ⟨h2, by rw [hm, hf hw]⟩

theorem replace_result {keep js which op js' p ps code es st d rt d' i old} (hop : op ≠ .append)
    (hk : guarded keep ⟨which, op, [p]⟩ = false)
    (h : Allowed keep (oneFile js ⟨which, op, [p]⟩ js') (.builtin ps code) es st) (g : Happens .start d es rt d')
    (hs : .started ∈ es) (hw : Whole (reaches ⟨which, op, [p]⟩ js') es) (hi : d.leads p = some i) (hold : d.holds i = some old) :
    d'.leads p = some i ∧ d'.holds i = some (sent (reaches ⟨which, op, [p]⟩ js') ps) := by
  obtain ⟨o, j, d1, e, ho, hn, h1, h2, hm⟩ := one_file rfl h g hs
  cases hn hk
  cases Option.some.inj (h1.symm.trans (e.names _ _ hi))
  obtain ⟨more, hm, hf⟩ := hm _ (e.emptied rfl (by simpa [normal] using hop) _ _ hi hold)
  exact ⟨h2, by rw [hm, hf hw]; rfl⟩

theorem new_file_result {keep js which op js' p ps code es st d rt d'}
    (h : Allowed keep (oneFile js ⟨which, op, [p]⟩ js') (.builtin ps code) es st) (g : Happens .start d es rt d')
    (hs : .started ∈ es) (hw : Whole (reaches ⟨which, op, [p]⟩ js') es) (hi : d.leads p = none) :
    ∃ i, d'.leads p = some i ∧ d'.holds i = some (sent (reaches ⟨which, op, [p]⟩ js') ps) := by
  obtain ⟨o, j, d1, e, ho, _, h1, h2, hm⟩ := one_file rfl h g hs
  subst ho
  obtain ⟨i, a1, _, a2⟩ := e.created rfl hi
  cases Option.some.inj (h1.symm.trans a1)
  obtain ⟨more, hm, hf⟩ := hm _ a2
  exact ⟨j, h2, by rw [hm, hf hw]; rfl⟩

theorem guarded_refuses {which p es ok rt d rt' d' i old} (h : Opens true ⟨which, .replace, [p]⟩ es ok) (g : Happens rt d es rt' d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : ok = false := by
  cases h with
  | notOneName hn => rfl
  | plain _ hg => simp [guarded] at hg
  | regular => rfl
  | @missing _ ok hp _ =>
    cases hp
    cases g with
    | looked g =>
      cases g with
      | opened e g => rw [show d.leads p = none from e.wasNew rfl rfl] at hi; cases hi
      | notOpened => rfl
  | deviceFails => rfl
  | @device _ saw _ hp _ hk =>
    cases hp
    cases g with
    | looked g =>
      cases g with
      | opened e g =>
        cases g with
        | lookedAgain hs g =>
          subst hk
          rcases Decidable.em (saw = .regular) with rfl | hne
          · rfl
          · have := hs i (e.names _ _ hi) hne
            rw [e.kept rfl rfl _ _ hi hold] at this; cases this

theorem kept_when_guarded {js which js' p cmd es st d rt d' i old}
    (h : Allowed true (oneFile js ⟨which, .replace, [p]⟩ js') cmd es st) (g : Happens .start d es rt d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : .started ∉ es ∧ d'.holds i = some old := by
  have safe : ∀ st ∈ oneFile js ⟨which, .replace, [p]⟩ js', Safe true st := by
    intro st hst
    simp only [oneFile, joins, List.mem_append, List.mem_cons, List.mem_map] at hst
    rcases hst with ⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ <;> simp [Safe, guarded]
  cases h with
  | refused h => exact ⟨(no_start h).1, opens_keep h safe g hold⟩
  | ran h _ =>
    obtain ⟨_, _, g, _⟩ := happens_append g
    rcases opensAll_append h with ⟨h, _⟩ | ⟨_, _, rfl, h1, h2⟩
    · cases h
    · obtain ⟨_, _, g1, g2⟩ := happens_append g
      obtain ⟨rfl, _⟩ := joins_land h1 g1
      cases h2 with
      | next hf _ =>
        cases hf with
        | file hf =>
          obtain ⟨_, _, g2, _⟩ := happens_append g2
          cases guarded_refuses hf g2 hi hold

theorem failed_only {s left es ok} (h : Writes s left es ok) : ∀ {t b}, .wrote t b none ∈ es → t = s ∧ ok = false := by
  induction h with
  | done => simp
  | fails _ => intro t b h; simp at h; exact ⟨h.1, rfl⟩
  | part _ _ _ ih => intro t b h; exact ih (by simpa using h)

theorem broken_grows {broken ps es after} (h : Says broken ps es after) : (∀ s ∈ broken, s ∈ after) ∧ ∀ s b, .wrote s b none ∈ es → s ∈ after := by
  induction h with
  | done => simp
  | skip _ _ ih => exact ih
  | @next broken s x ps es ok es' after _ hw _ ih =>
    refine ⟨fun t ht => ih.1 t (by split <;> simp [ht]), fun t b hb => ?_⟩
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨rfl, rfl⟩ := failed_only hw hb
      exact ih.1 t (by simp)
    · exact ih.2 t b hb

theorem success_means_written {keep steps ps code es} (h : Allowed keep steps (.builtin ps code) es 0) :
    .started ∈ es ∧ ∀ b, .wrote .out b none ∉ es := by
  generalize hst : 0 = st at h
  cases h with
  | refused _ => cases hst
  | ran h r =>
    cases r with
    | builtin hs =>
      refine ⟨by simp, fun b hb => ?_⟩
      have hm := (broken_grows hs).2 .out b (by simpa [(no_start h).2] using hb)
      simp only [hm, true_and] at hst
      split at hst <;> omega

def outputOf (ps : Pieces) : Bytes := sent (· == .out) ps

def allOf (ps : Pieces) : Bytes := sent (fun _ => true) ps

theorem out_only {op p} : reaches ⟨.out, op, [p]⟩ [] = (· == .out) := by
  funext s; cases s <;> rfl

theorem both_with_join {op p} : reaches ⟨.out, op, [p]⟩ [(.err, .out)] = fun _ => true := by
  funext s; cases s <;> rfl

theorem plain_append {keep p ps code es d rt d' i old}
    (h : Allowed keep [.file ⟨.out, .append, [p]⟩] (.builtin ps code) es 0) (g : Happens .start d es rt d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : d'.leads p = some i ∧ d'.holds i = some (old ++ outputOf ps) := by
  have hs := success_means_written h
  have := append_result (js := []) (js' := []) h g hs.1 (by rw [out_only]; intro s b hc; cases s <;> simp_all) hi hold
  rwa [out_only] at this

theorem plain_replace {p ps code es d rt d' i old}
    (h : Allowed false [.file ⟨.out, .replace, [p]⟩] (.builtin ps code) es 0) (g : Happens .start d es rt d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : d'.leads p = some i ∧ d'.holds i = some (outputOf ps) := by
  have hs := success_means_written h
  have := replace_result (js := []) (js' := []) (by decide) rfl h g hs.1 (by rw [out_only]; intro s b hc; cases s <;> simp_all) hi hold
  rwa [out_only] at this

theorem both_into_one_file {p ps code es d rt d' i old}
    (h : Allowed false [.file ⟨.out, .replace, [p]⟩, .join .err .out] (.builtin ps code) es 0) (g : Happens .start d es rt d')
    (herr : ∀ b, .wrote .err b none ∉ es) (hi : d.leads p = some i) (hold : d.holds i = some old) :
    d'.leads p = some i ∧ d'.holds i = some (allOf ps) := by
  have hs := success_means_written h
  have := replace_result (js := []) (js' := [(.err, .out)]) (by decide) rfl h g hs.1
    (by intro s b _; cases s <;> simp_all) hi hold
  rwa [both_with_join] at this

theorem errors_to_the_old_output {p ps code es d rt d' i old}
    (h : Allowed false [.join .err .out, .file ⟨.out, .replace, [p]⟩] (.builtin ps code) es 0) (g : Happens .start d es rt d')
    (hi : d.leads p = some i) (hold : d.holds i = some old) : d'.leads p = some i ∧ d'.holds i = some (outputOf ps) := by
  have hs := success_means_written h
  have := replace_result (js := [(.err, .out)]) (js' := []) (by decide) rfl h g hs.1
    (by rw [out_only]; intro s b hc; cases s <;> simp_all) hi hold
  rwa [out_only] at this

theorem one_redirect {keep r es ok} (h : OpensAll keep [.file r] es ok) : Opens keep r es ok := by
  cases h with
  | fails h => cases h with | file h => exact h
  | next h h' => cases h with | file h => cases h'; simpa using h

theorem says_single {s b es broken} (h : Says [] [(s, b)] es broken) : ∃ ok, Writes s b es ok ∧ broken = if ok then [] else [s] := by
  cases h with
  | skip h _ => cases h
  | next _ hw h =>
    cases h with
    | done => exact ⟨_, by simpa using hw, rfl⟩

theorem plain_shape {which op p cmd es st} (h : Allowed false [.file ⟨which, op, [p]⟩] cmd es st) :
    (es = [.opened (normal ⟨which, op, [p]⟩ p) false] ∧ st = 1) ∨ ∃ es', es = .opened (normal ⟨which, op, [p]⟩ p) true :: es' ∧ Runs cmd es' st := by
  cases h with
  | refused h =>
    cases one_redirect h with
    | notOneName hn => exact absurd rfl (hn p)
    | plain hp _ => cases hp; exact .inl ⟨rfl, rfl⟩
    | regular _ hg | missing _ hg | deviceFails _ hg | device _ hg _ => simp [guarded] at hg
  | ran h r =>
    cases one_redirect h with
    | plain hp _ => cases hp; exact .inr ⟨_, rfl, r⟩
    | missing _ hg | device _ hg _ => simp [guarded] at hg

theorem r1_refuses_everything (keep which op p cmd st) : ¬ Allowed keep [.file ⟨which, op, [p]⟩] cmd [] st := by
  intro h
  generalize he : ([] : List Event) = es at h
  cases h with
  | refused h =>
    subst he
    cases one_redirect h with
    | notOneName hn => exact hn p rfl
  | ran h r =>
    cases one_redirect h <;> simp at he

theorem r2_empties_then_never_runs (p out) :
    ¬ Allowed false [.file ⟨.out, .replace, [p]⟩] (.builtin [(.out, out)] 0) [.opened (normal ⟨.out, .replace, [p]⟩ p) true] 1 := by
  intro h
  rcases plain_shape h with ⟨h, _⟩ | ⟨_, h, r⟩
  · simp at h
  · cases h; cases r

theorem r3_program_never_runs_but_succeeds (p) :
    ¬ Allowed false [.file ⟨.out, .replace, [p]⟩] (.program 0) [.opened (normal ⟨.out, .replace, [p]⟩ p) true] 0 := by
  intro h
  rcases plain_shape h with ⟨h, _⟩ | ⟨_, h, r⟩
  · simp at h
  · cases h; cases r

theorem writes_only {s left es ok} (h : Writes s left es ok) : ∀ e ∈ es, ∃ b t, e = .wrote s b t := by
  induction h with
  | done => simp
  | fails _ => simp
  | part _ _ _ ih => simpa using ih

theorem r4_empties_again_after_writing (p out o ok st) :
    ¬ Allowed false [.file ⟨.out, .replace, [p]⟩] (.builtin [(.out, out)] 0)
      [.opened (normal ⟨.out, .replace, [p]⟩ p) true, .started, .wrote .out out (some out.length), .opened o ok] st := by
  intro h
  rcases plain_shape h with ⟨h, _⟩ | ⟨_, h, r⟩
  · simp at h
  · cases h
    generalize he : [Event.started, .wrote .out out (some out.length), .opened o ok] = es at r
    cases r with
    | builtin hq =>
      obtain ⟨_, hw, _⟩ := says_single hq
      obtain ⟨_, _, h⟩ := writes_only hw (.opened o ok) (by rw [← (List.cons.inj he).2]; simp)
      cases h

theorem full_write {s out tail ok} (h : Writes s out (.wrote s out (some out.length) :: tail) ok) : tail = [] ∧ ok = true := by
  cases h with
  | part _ _ h =>
    rw [List.drop_length] at h
    cases h with
    | done => exact ⟨rfl, rfl⟩
    | fails h => exact absurd rfl h
    | part h1 h2 _ => simp at h2; omega

theorem r5_writes_twice (p out st) :
    ¬ Allowed false [.file ⟨.out, .append, [p]⟩] (.builtin [(.out, out)] 0)
      [.opened (normal ⟨.out, .append, [p]⟩ p) true, .started, .wrote .out out (some out.length), .wrote .out out (some out.length)] st := by
  intro h
  rcases plain_shape h with ⟨h, _⟩ | ⟨_, h, r⟩
  · simp at h
  · cases h
    generalize he : [Event.started, .wrote .out out (some out.length), .wrote .out out (some out.length)] = es at r
    cases r with
    | builtin hq =>
      obtain ⟨_, hw, _⟩ := says_single hq
      rw [← (List.cons.inj he).2] at hw
      exact absurd (full_write hw).1 (by simp)

theorem r6_good_command_reported_failed (p out st) (hst : st ≠ 0) :
    ¬ Allowed false [.file ⟨.out, .replace, [p]⟩] (.builtin [(.out, out)] 0)
      [.opened (normal ⟨.out, .replace, [p]⟩ p) true, .started, .wrote .out out (some out.length)] st := by
  intro h
  rcases plain_shape h with ⟨h, _⟩ | ⟨_, h, r⟩
  · simp at h
  · cases h
    generalize he : [Event.started, .wrote .out out (some out.length)] = es at r
    cases r with
    | builtin hq =>
      obtain ⟨_, hw, hb⟩ := says_single hq
      rw [← (List.cons.inj he).2] at hw
      rw [hb, (full_write hw).2] at hst
      simp at hst

def disk (b : Bytes) : Disk := ⟨fun p => if p = "f" then some 0 else none, fun i => if i = 0 then some b else none⟩

def oneByteAtATime : World where
  look _ _ := .regular
  opens _ _ := true
  again _ := .regular
  joins _ _ _ := true
  write _ _ b := if b = [] then none else some 1
  some_but_not_too_many := by
    intro _ _ b n h
    rcases b with _ | ⟨x, b⟩
    · simp at h
    · simp at h; subst h; simp

theorem writes_disk (b x) : WriteEffect 0 [x] (disk b) (disk (b ++ [x])) :=
  ⟨fun _ _ h => h, fun j hj => by simp [disk, hj], fun c h => by simp only [disk, ite_true, Option.some.injEq] at h ⊢; rw [h]⟩

def mixed : Pieces := [(.out, [104]), (.err, [33]), (.out, [105])]

theorem append_example : ∃ es rt, Allowed false [.file ⟨.out, .append, ["f"]⟩, .join .err .out] (.builtin mixed 0) es 0 ∧
    oneByteAtATime.Fits [] es ∧ Happens .start (disk [1, 2]) es rt (disk [1, 2, 104, 33, 105]) := by
  refine ⟨[.opened (normal ⟨.out, .append, ["f"]⟩ "f") true, .joined .err .out true, .started, .wrote .out [104] (some 1),
    .wrote .err [33] (some 1), .wrote .out [105] (some 1)],
    (Routes.start.opened (normal ⟨.out, .append, ["f"]⟩ "f") (disk [1, 2])).joined .err .out, ?_, ?_, ?_⟩
  · have w : ∀ s x, Writes s [x] [.wrote s [x] (some 1)] true := fun s x => .part (by decide) (by simp) .done
    exact .ran (.next (.file (.plain rfl rfl)) (.next .join .done))
      (.builtin (broken := []) (.next (by simp) (w _ _) (.next (by simp) (w _ _) (.next (by simp) (w _ _) .done))))
  · simp [World.Fits, World.Said, oneByteAtATime]
  · refine .opened (d1 := disk [1, 2]) ⟨nofun, fun _ _ h => h, fun _ _ _ h => h, ?_, ?_, fun _ _ _ _ _ h => h, ?_⟩ (.joined (.started ?_))
    · intro _ h; simp [disk, normal] at h
    · intro _ h; simp [normal] at h
    · intro _ h; simp [normal] at h
    · exact .wrote (i := 0) rfl (writes_disk _ _) (.wrote (i := 0) rfl (writes_disk _ _) (.wrote (i := 0) rfl (writes_disk _ _) .done))

theorem errors_first_example : ∃ es rt, Allowed false [.join .err .out, .file ⟨.out, .replace, ["f"]⟩] (.builtin mixed 0) es 0 ∧
    oneByteAtATime.Fits [] es ∧ Happens .start (disk [1, 2]) es rt (disk [104, 105]) := by
  refine ⟨[.joined .err .out true, .opened (normal ⟨.out, .replace, ["f"]⟩ "f") true, .started, .wrote .out [104] (some 1),
    .wrote .err [33] (some 1), .wrote .out [105] (some 1)],
    (Routes.start.joined .err .out).opened (normal ⟨.out, .replace, ["f"]⟩ "f") (disk []), ?_, ?_, ?_⟩
  · have w : ∀ s x, Writes s [x] [.wrote s [x] (some 1)] true := fun s x => .part (by decide) (by simp) .done
    exact .ran (.next .join (.next (.file (.plain rfl rfl)) .done))
      (.builtin (broken := []) (.next (by simp) (w _ _) (.next (by simp) (w _ _) (.next (by simp) (w _ _) .done))))
  · simp [World.Fits, World.Said, oneByteAtATime]
  · refine .joined (.opened (d1 := disk []) ⟨nofun, fun _ _ h => h, ?_, ?_, ?_, ?_, ?_⟩ (.started ?_))
    · intro i b h1 h2; simp [disk, normal] at h1 h2; omega
    · intro _ h; simp [disk, normal] at h
    · intro _ _ i b h1 _; simp [disk, normal] at h1 ⊢; omega
    · intro _ h; simp [normal] at h
    · intro _ h; simp [normal] at h
    · exact .wrote (i := 0) rfl (writes_disk [] _) (.wroteElsewhere rfl ⟨fun _ _ h => h, fun _ _ => rfl⟩ (.wrote (i := 0) rfl (writes_disk [104] _) .done))

end Leash.FileRules
