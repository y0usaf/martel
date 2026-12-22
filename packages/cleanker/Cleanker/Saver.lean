import Cleanker.Arr
import Cleanker.Save

namespace Cleanker.Save

def sameBytes (a b : ByteArray) : Decidable (a = b) :=
  if hs : a.size ≠ b.size then .isFalse fun h => hs (h ▸ rfl)
  else if ha : a.IsValidUTF8 then
    if hb : b.IsValidUTF8 then decidable_of_iff (String.fromUTF8 a ha = String.fromUTF8 b hb) String.toByteArray_inj.symm
    else .isFalse fun h => hb (h ▸ ha)
  else decidable_of_iff _ (Arr.bytesEq a b).2

def ready (j : Job) (saw : Seen) : Decidable (Ready j saw) :=
  have := sameBytes saw.bytes j.old
  inferInstanceAs (Decidable (_ ∧ _))

def blame (f : Facts) : Option Why :=
  if f.kind = .link then some .link
  else if f.kind ≠ .regular then some .notAFile
  else if f.links ≠ 1 then some .hardLink
  else if f.extras then some .extras
  else if f.rights.mode / 128 % 2 ≠ 1 then some .readOnly
  else none

inductive Made where
  | no (o : Outcome)
  | yes (rights : Rights)

section
variable {α : Type}

def drop (j : Job) (why : Why) (next : Outcome → Prog α) : Prog α := .ask (.remove j.spare) fun
  | .ok _ => next (.failed why false)
  | .error _ => next (.failed why true)

def abandon (j : Job) (why : Why) (next : Outcome → Prog α) : Prog α := .ask .close fun _ => drop j why next

def writeAll : Nat → ByteArray → (Option Nat → Prog α) → Prog α
  | 0, _, next => next none
  | fuel + 1, left, next => if left.size = 0 then next none else .ask (.write left) fun
    | .error e => next (some e)
    | .ok n => if n = left.size then next none else writeAll fuel (left.extract n left.size) next

def check (j : Job) (rights : Rights) (next : Made → Prog α) : Prog α := .ask (.peek j.spare) fun
  | .error e => drop j (.system e) (next ∘ .no)
  | .ok mine => if mine = ⟨.regular, rights, false, 1⟩ then next (.yes rights) else drop j .tempWrong (next ∘ .no)

def shut (j : Job) (rights : Rights) (next : Made → Prog α) : Prog α := .ask .close fun
  | .error e => drop j (.system e) (next ∘ .no)
  | .ok _ => check j rights next

def dress (one : Bool) (j : Job) (rights : Rights) (next : Made → Prog α) : Prog α := .ask (.own rights.owner rights.group) fun
  | .error e => abandon j (.system e) (next ∘ .no)
  | .ok _ => .ask (.mode rights.mode) fun
    | .error e => abandon j (.system e) (next ∘ .no)
    | .ok _ => if one then .ask .fsync fun
        | .error e => abandon j (.flush e) (next ∘ .no)
        | .ok _ => shut j rights next
      else shut j rights next

def make (one : Bool) (j : Job) (next : Made → Prog α) : Prog α := .ask (.peek j.place) fun
  | .error e => next (.no (.failed (.system e) false))
  | .ok f => match blame f with
    | some why => next (.no (.failed why false))
    | none => .ask (.create j.spare true) fun
      | .error e => next (.no (.failed (.system e) false))
      | .ok _ => writeAll j.new.size j.new fun
        | some e => abandon j (.system e) (next ∘ .no)
        | none => dress one j f.rights next

def swap (j : Job) (rights : Rights) (next : Outcome → Prog α) : Prog α := .ask (.look j.place) fun
  | .error e => drop j (.system e) next
  | .ok saw => match ready j saw with
    | .isTrue _ => if saw.rights = rights then .ask (.rename j.spare j.place) fun
        | .ok _ => next .saved
        | .error e => drop j (.system e) next
      else drop j .changed next
    | .isFalse _ => drop j ((blame saw.toFacts).getD .changed) next

def errorFor (v : Nat) (errors : List (Nat × Nat)) : Option Nat := (errors.find? (·.1 = v)).map (·.2)

def homeOf (jobs : List Job) (v : Nat) : Home := ((jobs.map (·.home)).find? (·.drive = v)).getD ⟨v, 0⟩

def openAll (jobs : List Job) : List Nat → List Nat → List (Nat × Nat) → (List Nat → List (Nat × Nat) → Prog α) → Prog α
  | [], opened, errors, next => next opened errors
  | v :: vs, opened, errors, next => .ask (.watch (homeOf jobs v)) fun
    | .ok _ => openAll jobs vs (v :: opened) errors next
    | .error e => openAll jobs vs opened ((v, e) :: errors) next

def makeAll (one : Bool) (errors : List (Nat × Nat)) : List Job → List (Job × Made) → (List (Job × Made) → Prog α) → Prog α
  | [], made, next => next made
  | j :: js, made, next => match errorFor j.home.drive errors with
    | some e => makeAll one errors js ((j, .no (.failed (.system e) false)) :: made) next
    | none => make one j fun m => makeAll one errors js ((j, m) :: made) next

def waits (v : Nat) : Job × Made → Bool
  | (j, .yes _) => j.home.drive = v
  | _ => false

def flushAll (made : List (Job × Made)) : List Nat → List (Nat × Nat) → (List (Nat × Nat) → Prog α) → Prog α
  | [], errors, next => next errors
  | v :: vs, errors, next => if made.any (waits v) then .ask (.syncfs v) fun
      | .ok _ => flushAll made vs errors next
      | .error e => flushAll made vs ((v, e) :: errors) next
    else flushAll made vs errors next

def finish (errors : List (Nat × Nat)) (j : Job) (m : Made) (next : Outcome → Prog α) : Prog α := match m with
  | .no o => next o
  | .yes rights => match errorFor j.home.drive errors with
    | some e => drop j (.flush e) next
    | none => swap j rights next

def finishAll (errors : List (Nat × Nat)) : List (Job × Made) → List Outcome → (List Outcome → Prog α) → Prog α
  | [], out, next => next out
  | (j, m) :: rest, out, next => finish errors j m fun o => finishAll errors rest (o :: out) next

def closeAll : List Nat → Prog α → Prog α
  | [], next => next
  | v :: vs, next => .ask (.unwatch v) fun _ => closeAll vs next
end

def saveWith (one : Bool) (jobs : List Job) : Prog (List Outcome) :=
  openAll jobs (if one then [] else drives jobs) [] [] fun opened shutOut =>
    makeAll one shutOut jobs [] fun made =>
      flushAll made opened [] fun failed =>
        finishAll failed made [] fun out => closeAll opened (.done out)

def Place.key (p : Place) : UInt64 := mixHash (hash p.home.node) (mixHash (hash p.home.drive) (hash p.name.1))

def climbs : List UInt64 → Bool
  | a :: b :: rest => a < b && climbs (b :: rest)
  | _ => true

def allPlaces (jobs : List Job) : List Place := jobs.flatMap fun j => [j.place, j.spare]

theorem climbs_nodup : ∀ {l : List UInt64}, climbs l = true → l.Nodup := by
  intro l h
  have : l.Pairwise (· < ·) := by
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      cases l with
      | nil => simp
      | cons b l =>
        simp only [climbs, Bool.and_eq_true, decide_eq_true_eq] at h
        have t := ih h.2
        refine List.pairwise_cons.2 ⟨fun c hc => ?_, t⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h.1
        · exact UInt64.lt_trans h.1 ((List.pairwise_cons.1 t).1 c hc)
  exact this.imp fun h => UInt64.ne_of_lt h

def apart (jobs : List Job) : Decidable (Distinct jobs) :=
  if h : climbs ((allPlaces jobs).map Place.key |>.mergeSort (· ≤ ·)) = true then
    .isTrue (List.Pairwise.of_map _ (fun _ _ n e => n (e ▸ rfl)) ((List.mergeSort_perm _ _).nodup_iff.1 (climbs_nodup h)))
  else inferInstance

def saver (jobs : List Job) : Prog (List Outcome) := match apart jobs with
  | .isTrue _ => saveWith (jobs.length ≤ fewFiles) jobs
  | .isFalse _ => .done (jobs.map fun _ => .failed .clash false)

section
variable {jobs : List Job} {w : World jobs} {origin : Disk}

def Reaches (Q : List Step → List Outcome → Disk → Prop) (w : World jobs) (tr : List Step) (d : Disk) (p : Prog (List Outcome)) : Prop :=
  Q (tr ++ (p.play w tr.length d).steps) (p.play w tr.length d).result (p.play w tr.length d).last

theorem reaches_ask {Q : List Step → List Outcome → Disk → Prop} {tr d c next}
    (h : ∀ a b e, w.others tr.length d = b → act w tr.length b c = (a, e) → Reaches Q w (tr ++ [⟨c, a, b, e⟩]) e (next a)) :
    Reaches Q w tr d (.ask c next) := by
  have := h _ _ _ rfl rfl
  unfold Reaches at this ⊢
  rw [List.length_append, List.append_assoc] at this
  exact this

theorem fair_sooner {tr ys j} (h : Fair w origin (tr ++ ys) j) : Fair w origin tr j :=
  ⟨h.free, h.ready, h.alone, fun k s hk => h.luck k s (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk)⟩

theorem lucky {tr s j} (h : Fair w origin (tr ++ [s]) j) (ab : About j s) : w.fails tr.length = none ∧ (w.born tr.length).2 = false :=
  h.luck tr.length s (by simp) ab

def Kept (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) : Prop :=
  Fair w origin tr j → ∃ i, d.leads j.place = some i ∧ Ready j (d.file i).toSeen

inductive Stage where
  | fresh
  | held (rights : Rights) (watched flushed : Bool)
  | lost
  | over (o : Outcome)

def tempFile (j : Job) (r : Rights) (extras : Bool) (bytes : ByteArray) (watched shut flushed : Bool) : File :=
  ⟨⟨⟨.regular, r, extras, 1⟩, bytes⟩, j.home.drive, watched, shut, flushed, false⟩

def Only (d : Disk) (n : Place) (i : Nat) : Prop := d.leads n = some i ∧ ∀ m, d.leads m = some i → m = n

structure Own (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) (f : File) : Prop where
  still : ∀ s ∈ tr, ¬ Swaps j s
  kept : Kept w origin j tr d
  free : origin.leads j.spare = none
  fine : ∀ s ∈ tr, ¬ Lost j s.after
  there : ∃ i, Only d j.spare i ∧ d.file i = f

structure Doomed (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) : Prop where
  still : ∀ s ∈ tr, ¬ Swaps j s
  free : origin.leads j.spare = none
  unfair : ¬ Fair w origin tr j
  there : ∃ i, Only d j.spare i

structure Fresh (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) : Prop where
  still : ∀ s ∈ tr, ¬ Swaps j s
  kept : Kept w origin j tr d
  same : d.leads j.spare = origin.leads j.spare
  always : ∀ s ∈ tr, s.after.leads j.spare = origin.leads j.spare

def At (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) : Stage → Prop
  | .fresh => Fresh w origin j tr d
  | .held r a b => Own w origin j tr d (tempFile j r false j.new a true b)
  | .lost => Doomed w origin j tr d
  | .over .saved => (∃ s ∈ tr, Swaps j s) ∧ (∀ s ∈ tr, ¬ Lost j s.after) ∧ d.leads j.spare = none ∧ origin.leads j.spare = none
  | .over (.failed _ left) => (∀ s ∈ tr, ¬ Swaps j s) ∧ ¬ Fair w origin tr j ∧
    if left then d.leads j.spare ≠ origin.leads j.spare ∧ ∃ s ∈ tr, s.call = .remove j.spare ∧ s.ok = false
    else d.leads j.spare = origin.leads j.spare

structure Quiet (j : Job) (a b : Disk) : Prop where
  spare : b.leads j.spare = a.leads j.spare
  place : b.leads j.place = a.leads j.place
  text : ∀ i, a.leads j.place = some i → (a.file i).links = 1 → (b.file i).toSeen = (a.file i).toSeen
  rights : ∀ i, a.leads j.spare = some i → (b.file i).rights = (a.file i).rights
  temp : ∀ i, Only a j.spare i → Only b j.spare i ∧ b.file i = a.file i

theorem kept_on {j tr a b s} (h : Kept w origin j tr a) (place : b.leads j.place = a.leads j.place)
    (text : ∀ i, a.leads j.place = some i → (a.file i).links = 1 → (b.file i).toSeen = (a.file i).toSeen) :
    Kept w origin j (tr ++ [s]) b := fun f => by
  obtain ⟨i, hi, r⟩ := h (fair_sooner f)
  exact ⟨i, place ▸ hi, text i hi r.2.1 ▸ r⟩

theorem all_snoc {P : Step → Prop} {tr : List Step} {s : Step} (h : ∀ t ∈ tr, P t) (g : P s) : ∀ t ∈ tr ++ [s], P t := by
  simpa [or_imp, forall_and] using ⟨h, g⟩

theorem At.on {j tr s st} (h : At w origin j tr s.before st) (q : Quiet j s.before s.after) (still : ¬ Swaps j s) :
    At w origin j (tr ++ [s]) s.after st := by
  match st, h with
  | .fresh, h => exact ⟨all_snoc h.still still, kept_on h.kept q.place q.text, q.spare.trans h.same, all_snoc h.always (q.spare.trans h.same)⟩
  | .held r a b, h =>
    obtain ⟨i, hi, hf⟩ := h.there
    obtain ⟨o, f⟩ := q.temp i hi
    refine ⟨all_snoc h.still still, kept_on h.kept q.place q.text, h.free, all_snoc h.fine ?_, i, o, f.trans hf⟩
    rintro ⟨x, hx, l⟩
    obtain rfl : i = x := by simpa [o.1] using hx
    simp [f, hf, tempFile] at l
  | .lost, h =>
    obtain ⟨i, hi⟩ := h.there
    exact ⟨all_snoc h.still still, h.free, fun f => h.unfair (fair_sooner f), i, (q.temp i hi).1⟩
  | .over .saved, h =>
    obtain ⟨⟨t, ht, a⟩, b, c, e⟩ := h
    exact ⟨⟨t, by simp [ht], a⟩, all_snoc b (by simp [Lost, q.spare, c]), q.spare.trans c, e⟩
  | .over (.failed _ left), h =>
    refine ⟨all_snoc h.1 still, fun f => h.2.1 (fair_sooner f), ?_⟩
    have := h.2.2
    split <;> simp_all only [ite_true, ite_false, Bool.false_eq_true]
    · obtain ⟨a, t, ht, b⟩ := this
      exact ⟨by rw [q.spare]; exact a, t, by simp [ht], b⟩
    · exact q.spare.trans this

theorem only_later {j d i} (mem : j ∈ jobs) (k : Nat) (h : Only d j.spare i) :
    Only (w.others k d) j.spare i ∧ (w.others k d).file i = d.file i := by
  have l := w.law k d
  obtain ⟨a, b⟩ := l.ours i (.inl ⟨j, mem, h.1⟩)
  exact ⟨⟨(l.spot j mem).trans h.1, fun m hm => h.2 m (b m hm)⟩, a⟩

theorem kept_later {j tr d} (k : Nat) (h : Kept w origin j tr d) : Kept w origin j tr (w.others k d) := fun f => by
  obtain ⟨i, hi, r⟩ := h f
  have a := f.alone k d
  exact ⟨i, a.1.trans hi, (a.2 i hi) ▸ r⟩

theorem Own.later {j tr d f} (mem : j ∈ jobs) (k : Nat) (h : Own w origin j tr d f) : Own w origin j tr (w.others k d) f :=
  have ⟨i, hi, hf⟩ := h.there
  ⟨h.still, kept_later k h.kept, h.free, h.fine, i, (only_later mem k hi).1, (only_later mem k hi).2.trans hf⟩

theorem Doomed.later {j tr d} (mem : j ∈ jobs) (k : Nat) (h : Doomed w origin j tr d) : Doomed w origin j tr (w.others k d) :=
  have ⟨i, hi⟩ := h.there
  ⟨h.still, h.free, h.unfair, i, (only_later mem k hi).1⟩

theorem At.later {j tr d st} (mem : j ∈ jobs) (k : Nat) (h : At w origin j tr d st) : At w origin j tr (w.others k d) st := by
  have l := (w.law k d).spot j mem
  match st, h with
  | .fresh, h => exact ⟨h.still, kept_later k h.kept, l.trans h.same, h.always⟩
  | .held .., h => exact Own.later mem k h
  | .lost, h => exact Doomed.later mem k h
  | .over .saved, h => exact ⟨h.1, h.2.1, l.trans h.2.2.1, h.2.2.2⟩
  | .over (.failed ..), h => simpa only [At, l] using h

structure Proper (jobs : List Job) (origin : Disk) (xs : List Step) (s : Step) : Prop where
  untouched : ∀ n, (¬ ∃ j ∈ jobs, n = j.spare ∧ origin.leads j.spare = none) → (¬ ∃ j ∈ jobs, n = j.place ∧ Swaps j s) →
    Same n s.before s.after
  checked : ∀ j ∈ jobs, Swaps j s → ∃ l saw i, xs.getLast? = some l ∧ l.saw = some (j.place, saw) ∧ Ready j saw ∧
    s.before.leads j.spare = some i ∧ Whole j saw.rights (s.before.file i)
  hidden : ∀ j ∈ jobs, origin.leads j.spare = none → ∀ i, s.after.leads j.spare = some i → Hidden j xs (s.after.file i).rights
  alwaysNew : ∀ n new, s.call = .create n new → new = true
  rightFlush : if jobs.length ≤ fewFiles then ∀ v, s.call ≠ .syncfs v else s.call ≠ .fsync

structure Inv (w : World jobs) (origin : Disk) (rest : List (Job × Stage)) (open_ : List Nat) (n : Nat) (tr : List Step) (d : Disk) : Prop where
  sound : d.Sound
  proper : ∀ xs s ys, tr = xs ++ s :: ys → Proper jobs origin xs s
  count : (tr.filter (·.call.flushes)).length ≤ n
  watch : ∀ v, d.watch v = true ↔ v ∈ open_
  hidden : ∀ j ∈ jobs, origin.leads j.spare = none → ∀ i, d.leads j.spare = some i → Hidden j tr (d.file i).rights
  rest : ∀ x ∈ rest, x.1 ∈ jobs ∧ At w origin x.1 tr d x.2

theorem hidden_on {j xs ys r} (h : Hidden j xs r) : Hidden j (xs ++ ys) r :=
  h.imp id fun ⟨t, ht, e⟩ => ⟨t, by simp [ht], e⟩

variable {rest rest' : List (Job × Stage)} {W W' : List Nat} {n n' : Nat} {tr : List Step}

theorem Inv.later {d} (h : Inv w origin rest W n tr d) (k : Nat) : Inv w origin rest W n tr (w.others k d) where
  sound := (w.law k d).sound h.sound
  proper := h.proper
  count := h.count
  watch := by rw [(w.law k d).watch]; exact h.watch
  hidden := fun j mem free i hi => by
    rw [(w.law k d).spot j mem] at hi
    rw [((w.law k d).ours i (.inl ⟨j, mem, hi⟩)).1]
    exact h.hidden j mem free i hi
  rest := fun x hx => ⟨(h.rest x hx).1, (h.rest x hx).2.later (h.rest x hx).1 k⟩

theorem Inv.on {s} (h : Inv w origin rest W n tr s.before) (sound : s.after.Sound) (ok : Proper jobs origin tr s)
    (count : n + (if s.call.flushes then 1 else 0) ≤ n') (watch : ∀ v, s.after.watch v = true ↔ v ∈ W')
    (rest : ∀ x ∈ rest', x.1 ∈ jobs ∧ At w origin x.1 (tr ++ [s]) s.after x.2) : Inv w origin rest' W' n' (tr ++ [s]) s.after where
  sound
  proper := fun xs t ys e => by
    rcases List.eq_nil_or_concat ys with rfl | ⟨zs, z, rfl⟩
    · obtain ⟨a, b⟩ := List.append_inj' e rfl
      cases b
      exact a ▸ ok
    · refine h.proper xs t zs ?_
      have : tr ++ [s] = (xs ++ t :: zs) ++ [z] := by simpa using e
      exact (List.append_inj' this rfl).1
  count := by
    have := h.count
    simp only [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    split at count <;> simp_all <;> omega
  watch
  hidden := fun j mem free i hi => hidden_on (ok.hidden j mem free i hi)
  rest

def Near (n : Place) (a b : Disk) : Prop :=
  (∀ m, m ≠ n → b.leads m = a.leads m) ∧ ∃ t, (∀ i, i ≠ t → b.file i = a.file i) ∧ (∀ m, a.leads m = some t → m = n) ∧
    (b.leads n = a.leads n ∨ b.leads n = none ∨ b.leads n = some t)

theorem near_idle {n a b} (h : a.Sound) (l : b.leads = a.leads) (f : b.file = a.file) : Near n a b :=
  ⟨fun _ _ => by rw [l], a.next, fun _ _ => by rw [f], fun m e => absurd (h.1 m _ e) (Nat.lt_irrefl _), .inl (by rw [l])⟩

theorem near_change {n a i g hand} (h : Only a n i) : Near n a { a.change i g with hand } :=
  ⟨fun _ _ => rfl, i, fun k ne => by simp [Disk.change, ne], h.2, .inl rfl⟩

theorem near_same {n a b m} (h : Near n a b) (ne : m ≠ n) : Same m a b := by
  obtain ⟨l, t, f, o, _⟩ := h
  exact ⟨l m ne, fun i hi => by rw [f i fun e => ne (o m (e ▸ hi))]⟩

theorem near_quiet {j n a b} (h : Near n a b) (p : j.place ≠ n) (s : j.spare ≠ n) : Quiet j a b := by
  obtain ⟨l, t, f, o, c⟩ := h
  have off : ∀ {m i}, m ≠ n → a.leads m = some i → i ≠ t := fun ne hi e => ne (o _ (e ▸ hi))
  refine ⟨l _ s, l _ p, fun i hi _ => by rw [f i (off p hi)], fun i hi => by rw [f i (off s hi)], fun i hi => ⟨⟨(l _ s).trans hi.1, fun m hm => ?_⟩, f i (off s hi.1)⟩⟩
  by_cases e : m = n
  · subst e
    rcases c with c | c | c
    · exact hi.2 m (c ▸ hm)
    · simp [c] at hm
    · exact absurd (by simpa [c] using hm.symm) (off s hi.1)
  · exact hi.2 m (l m e ▸ hm)

def Calm (jobs : List Job) (c : Call) : Prop :=
  (∀ a b, c ≠ .rename a b) ∧ (∀ n new, c = .create n new → new = true) ∧ if jobs.length ≤ fewFiles then ∀ v, c ≠ .syncfs v else c ≠ .fsync

theorem calm_still {c a b e j} (h : Calm jobs c) : ¬ Swaps j ⟨c, a, b, e⟩ := fun g => h.1 _ _ g.1

theorem Inv.near {j b c a e} (h : Inv w origin rest W n tr b) (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j)
    (he : act w tr.length b c = (a, e)) (near : Near j.spare b e) (watch : e.watch = b.watch)
    (mine : origin.leads j.spare = none ∨ Same j.spare b e) (calm : Calm jobs c) (count : n + (if c.flushes then 1 else 0) ≤ n')
    (hid : origin.leads j.spare = none → ∀ i, e.leads j.spare = some i → Hidden j tr (e.file i).rights) :
    Inv w origin rest W n' (tr ++ [⟨c, a, b, e⟩]) e := by
  have far : ∀ x ∈ jobs, x ≠ j → Quiet x b e := fun x hx ne =>
    near_quiet near ((distinct_places dis).2 x hx j mem).1 fun g => ne (((distinct_places dis).2 x hx j mem).2.2 g)
  refine Inv.on (s := ⟨c, a, b, e⟩) h ?_ ⟨fun m no _ => ?_, fun _ _ g => absurd g (calm_still calm), fun x hx free i hi => ?_, calm.2.1, calm.2.2⟩
    count (by simpa only [watch] using h.watch) fun x hx => ?_
  · have := every_call_stays_sound w tr.length b c h.sound
    rwa [he] at this
  · by_cases g : m = j.spare
    · subst g
      exact mine.resolve_left fun free => no ⟨j, mem, rfl, free⟩
    · exact near_same near g
  · by_cases g : x = j
    · subst g; exact hid free i hi
    · have q := far x hx g
      have hi := q.spare ▸ hi
      exact q.rights i hi ▸ h.hidden x hx free i hi
  · have g := h.rest x hx
    exact ⟨g.1, g.2.on (s := ⟨c, a, b, e⟩) (far x.1 g.1 (away x hx)) (calm_still calm)⟩

theorem unlucky {c a b e j x} (hf : w.fails tr.length = some x) (ab : About j ⟨c, a, b, e⟩) : ¬ Fair w origin (tr ++ [⟨c, a, b, e⟩]) j :=
  fun f => nomatch hf.symm.trans (lucky f ab).1

theorem Own.doom {j s f} (own : Own w origin j tr s.before f) (same : s.after.leads = s.before.leads) (still : ¬ Swaps j s)
    (bad : ¬ Fair w origin (tr ++ [s]) j) : Doomed w origin j (tr ++ [s]) s.after :=
  have ⟨i, hi, _⟩ := own.there
  ⟨all_snoc own.still still, own.free, bad, i, by simpa only [Only, same] using hi⟩

theorem Inv.hold {j b c a f g hand i} (h : Inv w origin rest W n tr b) (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j)
    (own : Own w origin j tr b f) (hi : Only b j.spare i) (he : act w tr.length b c = (a, { b.change i g with hand })) (calm : Calm jobs c)
    (count : n + (if c.flushes then 1 else 0) ≤ n') (hid : Hidden j tr (g f).rights) :
    Inv w origin rest W n' (tr ++ [⟨c, a, b, { b.change i g with hand }⟩]) { b.change i g with hand } ∧
      ((g f).lost = false → Own w origin j (tr ++ [⟨c, a, b, { b.change i g with hand }⟩]) { b.change i g with hand } (g f)) := by
  obtain ⟨k, hk, hf⟩ := own.there
  obtain rfl : k = i := by simpa [hk.1] using hi.1
  refine ⟨h.near dis mem away he (near_change hi) rfl (.inl own.free) calm count fun _ x hx => ?_, fun ok => ?_⟩
  · obtain rfl : k = x := by simpa [Disk.change, hk.1] using hx
    simpa [Disk.change, hf] using hid
  · refine ⟨all_snoc own.still (calm_still calm), kept_on own.kept rfl fun x hx _ => ?_, own.free, all_snoc own.fine ?_, k, hk, by simp [Disk.change, hf]⟩
    · have : x ≠ k := fun e => ((distinct_places dis).2 j mem j mem).1 (hk.2 _ (e ▸ hx))
      simp [Disk.change, this]
    · rintro ⟨x, hx, l⟩
      obtain rfl : k = x := by simpa [Disk.change, hk.1] using hx
      simp [Disk.change, hf, ok] at l

theorem Inv.idle {j b c a hand} (h : Inv w origin rest W n tr b) (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j)
    (he : act w tr.length b c = (a, { b with hand })) (calm : Calm jobs c) (quiet : c.flushes = false) :
    Inv w origin rest W n (tr ++ [⟨c, a, b, { b with hand }⟩]) { b with hand } :=
  h.near dis mem away he (near_idle h.sound rfl rfl) rfl (.inr ⟨rfl, fun _ _ => rfl⟩) calm (by simp [quiet]) (h.hidden j mem)

def Ends (Q : List Step → List Outcome → Disk → Prop) (w : World jobs) (origin : Disk) (rest : List (Job × Stage)) (W : List Nat) (n : Nat) (j : Job)
    (tr : List Step) (st : Stage) (p : Prog (List Outcome)) : Prop :=
  ∀ tr' d', tr <+: tr' → Inv w origin rest W n tr' d' → d'.hand = none → At w origin j tr' d' st → Reaches Q w tr' d' p

variable {Q : List Step → List Outcome → Disk → Prop} {d : Disk} {j : Job}

theorem Ends.after {st p} {tr' : List Step} (h : Ends Q w origin rest W n j tr st p) (ext : tr <+: tr') : Ends Q w origin rest W n j tr' st p :=
  fun _ _ a => h _ _ (ext.trans a)

theorem drop_ok {why next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (dm : Doomed w origin j tr d) (hand : d.hand = none) (k : ∀ o, Ends Q w origin rest W n j tr (.over o) (next o)) :
    Reaches Q w tr d (drop j why next) := by
  refine reaches_ask fun a b e hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have dm := hb ▸ dm.later mem tr.length
  have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
  obtain ⟨i, hi⟩ := dm.there
  have calm : Calm jobs (.remove j.spare) := by simp [Calm]
  have still := fun e => calm_still (j := j) (a := a) (b := b) (e := e) calm
  cases hf : w.fails tr.length with
  | some x =>
    simp only [act, hf, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine k _ _ _ (List.prefix_append _ _) (inv.idle dis mem away (by simp only [act, hf]) calm rfl) hand ⟨all_snoc dm.still (still _), fun f => dm.unfair (fair_sooner f), ?_⟩
    exact ⟨by simp [hi.1, dm.free], _, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
  | none =>
    have he' := he
    simp only [act, hf, hi.1, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine k _ _ _ (List.prefix_append _ _) (inv.near dis mem away he' ?_ rfl (.inl dm.free) calm (by simp [Call.flushes]) ?_) hand
      ⟨all_snoc dm.still (still _), fun f => dm.unfair (fair_sooner f), by simp [Disk.change, Disk.point, dm.free]⟩
    · exact ⟨fun m ne => by simp [Disk.change, Disk.point, ne], i, fun x ne => by simp [Disk.change, Disk.point, ne], hi.2,
        .inr (.inl (by simp [Disk.change, Disk.point]))⟩
    · intro _ x hx
      simp [Disk.change, Disk.point] at hx

theorem grip_later {i} (mem : j ∈ jobs) (hi : Only (w.others tr.length d) j.spare i) (grip : d.hand = d.leads j.spare) : (w.others tr.length d).hand = some i := by
  rw [(w.law _ d).hand, grip, ← (w.law tr.length d).spot j mem, hi.1]

theorem abandon_ok {why next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (dm : Doomed w origin j tr d) (grip : d.hand = d.leads j.spare) (k : ∀ o, Ends Q w origin rest W n j tr (.over o) (next o)) :
    Reaches Q w tr d (abandon j why next) := by
  refine reaches_ask fun a b e hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have dm := hb ▸ dm.later mem tr.length
  obtain ⟨i, hi⟩ := dm.there
  have hand : b.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
  have calm : Calm jobs .close := by simp [Calm]
  cases hf : w.fails tr.length with
  | some x =>
    have he' := he
    simp only [act, hf, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact drop_ok dis mem away (inv.idle dis mem away he' calm rfl)
      ⟨all_snoc dm.still (calm_still calm), dm.free, fun f => dm.unfair (fair_sooner f), i, hi⟩ rfl fun o => (k o).after (List.prefix_append _ _)
  | none =>
    have he' := he
    simp only [act, hf, hand, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine drop_ok dis mem away (inv.near dis mem away he' (near_change hi) rfl (.inl dm.free) calm (by simp [Call.flushes]) fun free x hx => ?_)
      ⟨all_snoc dm.still (calm_still calm), dm.free, fun f => dm.unfair (fair_sooner f), i, hi⟩ rfl fun o => (k o).after (List.prefix_append _ _)
    have := inv.hidden j mem free x hx
    simp only [Disk.change]
    split <;> exact this

end

end Cleanker.Save
