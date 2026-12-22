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

def rightsOf (d : Disk) (j : Job) : Option Rights := (d.leads j.place).map fun i => (d.file i).rights

def Kept (w : World jobs) (origin : Disk) (j : Job) (tr : List Step) (d : Disk) : Prop :=
  Fair w origin tr j → ∃ i, d.leads j.place = some i ∧ Ready j (d.file i).toSeen ∧ rightsOf origin j = some (d.file i).rights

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
  | .held r a b => Own w origin j tr d (tempFile j r false j.new a true b) ∧ (Fair w origin tr j → rightsOf origin j = some r)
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
  obtain ⟨i, hi, r, q⟩ := h (fair_sooner f)
  have t := text i hi r.2.1
  exact ⟨i, place ▸ hi, t ▸ r, t ▸ q⟩

theorem all_snoc {P : Step → Prop} {tr : List Step} {s : Step} (h : ∀ t ∈ tr, P t) (g : P s) : ∀ t ∈ tr ++ [s], P t := by
  simpa [or_imp, forall_and] using ⟨h, g⟩

theorem At.on {j tr s st} (h : At w origin j tr s.before st) (q : Quiet j s.before s.after) (still : ¬ Swaps j s) :
    At w origin j (tr ++ [s]) s.after st := by
  match st, h with
  | .fresh, h => exact ⟨all_snoc h.still still, kept_on h.kept q.place q.text, q.spare.trans h.same, all_snoc h.always (q.spare.trans h.same)⟩
  | .held r a b, ⟨h, agree⟩ =>
    obtain ⟨i, hi, hf⟩ := h.there
    obtain ⟨o, f⟩ := q.temp i hi
    refine ⟨⟨all_snoc h.still still, kept_on h.kept q.place q.text, h.free, all_snoc h.fine ?_, i, o, f.trans hf⟩, fun g => agree (fair_sooner g)⟩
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
  | .held .., h => exact ⟨Own.later mem k h.1, h.2⟩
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

theorem Inv.keep {j b c a f g i} (h : Inv w origin rest W n tr b) (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j)
    (own : Own w origin j tr b f) (hi : Only b j.spare i) (he : act w tr.length b c = (a, b.change i g)) (calm : Calm jobs c)
    (count : n + (if c.flushes then 1 else 0) ≤ n') (hid : Hidden j tr (g f).rights) :
    Inv w origin rest W n' (tr ++ [⟨c, a, b, b.change i g⟩]) (b.change i g) ∧
      ((g f).lost = false → Own w origin j (tr ++ [⟨c, a, b, b.change i g⟩]) (b.change i g) (g f)) :=
  h.hold (hand := b.hand) dis mem away own hi he calm count hid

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

def Private (r : Rights) : Prop := r.mode &&& privateMode = r.mode

theorem private_mod {r : Rights} (h : Private r) : { r with mode := r.mode % 1024 } = r := by
  have : r.mode ≤ privateMode := h ▸ Nat.and_le_right
  have : r.mode % 1024 = r.mode := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt this (by decide))
  rw [this]

theorem act_fails {k x b c a e} (hf : w.fails k = some x) (he : act w k b c = (a, e))
    (plain : c ≠ .close ∧ c ≠ .fsync ∧ (∀ v, c ≠ .syncfs v) ∧ ∀ v, c ≠ .unwatch v) : a = .error x ∧ e = b := by
  cases c <;> simp_all [act]

theorem fails_on_hand {b c a e x i} (inv : Inv w origin rest W n tr b) (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j)
    {f : File} (own : Own w origin j tr b f) (hi : Only b j.spare i) (hand : b.hand = some i) (he : act w tr.length b c = (a, e))
    (hf : w.fails tr.length = some x) (plain : c ≠ .close ∧ c ≠ .fsync ∧ (∀ v, c ≠ .syncfs v) ∧ ∀ v, c ≠ .unwatch v) (calm : Calm jobs c)
    (on : c.onHand = true) : a = .error x ∧ e = b ∧ Inv w origin rest W n (tr ++ [⟨c, a, b, e⟩]) e ∧ Doomed w origin j (tr ++ [⟨c, a, b, e⟩]) e := by
  obtain ⟨rfl, rfl⟩ := act_fails hf he plain
  refine ⟨rfl, rfl, inv.idle dis mem away he calm ?_, own.doom rfl (calm_still calm) (unlucky hf (.inr (.inr (.inr ⟨on, by simp [hand], hand.trans hi.1.symm⟩))))⟩
  cases c <;> simp_all [Call.flushes, Call.onHand]

def madeStage (one : Bool) : Made → Stage
  | .no o => .over o
  | .yes r => .held r (!one) one

theorem check_ok {one r e next f} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (hf : f = tempFile j r e j.new (!one) true one) (own : Own w origin j tr d f) (hand : d.hand = none) (fair : Fair w origin tr j → e = false ∧ rightsOf origin j = some r)
    (k : ∀ m, Ends Q w origin rest W n j tr (madeStage one m) (next m)) : Reaches Q w tr d (check j r next) := by
  refine reaches_ask fun a b e' hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have own := hb ▸ own.later mem tr.length
  have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
  have calm : Calm jobs (.peek j.spare) := by simp [Calm]
  obtain ⟨i, hi, hfile⟩ := own.there
  cases hfail : w.fails tr.length with
  | some x =>
    obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
    exact drop_ok dis mem away (inv.idle dis mem away he calm rfl) (own.doom rfl (calm_still calm) (unlucky hfail (.inr (.inl (by simp [Call.places])))))
      hand fun o => (k (.no o)).after (List.prefix_append _ _)
  | none =>
    have he' := he
    simp only [act, hfail, hi.1, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have inv := inv.idle dis mem away he' calm rfl
    simp only
    split
    · next same =>
      have : e = false := by simpa [hfile, hf, tempFile] using same
      subst this
      subst hf
      exact k (.yes r) _ _ (List.prefix_append _ _) inv hand ((At.on (s := ⟨_, _, b, b⟩) (st := .held r (!one) one) ⟨own, fun g => (fair g).2⟩
        ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩⟩ (calm_still calm)))
    · next other =>
      refine drop_ok dis mem away inv (own.doom rfl (calm_still calm) fun g => other ?_) hand fun o => (k (.no o)).after (List.prefix_append _ _)
      simp [hfile, hf, tempFile, (fair (fair_sooner g)).1]

theorem shut_ok {one r e next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (own : Own w origin j tr d (tempFile j r e j.new (!one) false one)) (grip : d.hand = d.leads j.spare) (fair : Fair w origin tr j → e = false ∧ rightsOf origin j = some r)
    (told : Hidden j tr r) (k : ∀ m, Ends Q w origin rest W n j tr (madeStage one m) (next m)) : Reaches Q w tr d (shut j r next) := by
  refine reaches_ask fun a b e' hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have own := hb ▸ own.later mem tr.length
  have calm : Calm jobs .close := by simp [Calm]
  obtain ⟨i, hi, _⟩ := own.there
  have hand : b.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
  cases hfail : w.fails tr.length with
  | some x =>
    have he' := he
    simp only [act, hfail, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact drop_ok dis mem away (inv.idle dis mem away he' calm rfl)
      (own.doom rfl (calm_still calm) (unlucky hfail (.inr (.inr (.inr ⟨rfl, by simp [hand], hand.trans hi.1.symm⟩))))) rfl
      fun o => (k (.no o)).after (List.prefix_append _ _)
  | none =>
    have he' := he
    simp only [act, hfail, hand, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have next := inv.hold (n' := n) dis mem away own hi he' calm (by simp [Call.flushes]) told
    exact check_ok dis mem away next.1 rfl (next.2 rfl) rfl (fun g => fair (fair_sooner g)) fun m => (k m).after (List.prefix_append _ _)

theorem dress_ok {one r r0 e next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (right : one = decide (jobs.length ≤ fewFiles)) (own : Own w origin j tr d (tempFile j r0 e j.new (!one) false false)) (grip : d.hand = d.leads j.spare)
    (fair : Fair w origin tr j → e = false ∧ rightsOf origin j = some r) (hid : Private r0) (told : ∃ t ∈ tr, t.told = some (j.place, r))
    (k : ∀ m, Ends Q w origin rest W (n + if one then 1 else 0) j tr (madeStage one m) (next m)) : Reaches Q w tr d (dress one j r next) := by
  have more {tr' d'} (h : Inv w origin rest W n tr' d') : Inv w origin rest W (n + if one then 1 else 0) tr' d' := { h with count := Nat.le_add_right_of_le h.count }
  refine reaches_ask fun a b e' hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have own := hb ▸ own.later mem tr.length
  have calm : Calm jobs (.own r.owner r.group) := by simp [Calm]
  obtain ⟨i, hi, hfile⟩ := own.there
  have hand : b.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
  cases hfail : w.fails tr.length with
  | some x =>
    obtain ⟨rfl, rfl, inv, dm⟩ := fails_on_hand inv dis mem away own hi hand he hfail (by simp) calm rfl
    exact abandon_ok dis mem away (more inv) dm (hand.trans hi.1.symm) fun o => (k (.no o)).after (List.prefix_append _ _)
  | none =>
    have he' := he
    simp only [act, hfail, hand, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hid2 : Private ⟨r.owner, r.group, r0.mode % 1024⟩ := by
      have := congrArg Rights.mode (private_mod hid)
      simp only at this
      simpa only [Private, this] using hid
    have next := inv.keep (n' := n) dis mem away own hi he' calm (by simp [Call.flushes]) (.inl hid2)
    refine reaches_ask fun a b2 e2 hb he => ?_
    generalize hs : tr ++ [(⟨.own r.owner r.group, _, b, _⟩ : Step)] = tr2 at *
    have ext : tr <+: tr2 := hs ▸ List.prefix_append _ _
    have inv := hb ▸ next.1.later tr2.length
    have own := hb ▸ (next.2 rfl).later mem tr2.length
    have fair : Fair w origin tr2 j → e = false ∧ rightsOf origin j = some r := fun g => fair (fair_sooner (hs ▸ g))
    have told : ∃ t ∈ tr2, t.told = some (j.place, r) := told.imp fun t h => ⟨ext.subset h.1, h.2⟩
    have grip : b.hand = b.leads j.spare := hand.trans hi.1.symm
    clear next hs he' hid2 hfile
    have calm : Calm jobs (.mode r.mode) := by simp [Calm]
    obtain ⟨i, hi, hfile⟩ := own.there
    have hand : b2.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
    cases hfail : w.fails tr2.length with
    | some x =>
      obtain ⟨rfl, rfl, inv, dm⟩ := fails_on_hand inv dis mem away own hi hand he hfail (by simp) calm rfl
      exact abandon_ok dis mem away (more inv) dm (hand.trans hi.1.symm) fun o => (k (.no o)).after (ext.trans (List.prefix_append _ _))
    | none =>
      have he' := he
      simp only [act, hfail, hand, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have next := inv.keep (n' := n) dis mem away own hi he' calm (by simp [Call.flushes]) (.inr told)
      have own : Own w origin j _ _ (tempFile j r e j.new (!one) false false) := next.2 rfl
      have inv := next.1
      generalize hs : tr2 ++ [(⟨.mode r.mode, _, b2, _⟩ : Step)] = tr3 at *
      have ext : tr <+: tr3 := ext.trans (hs ▸ List.prefix_append _ _)
      have fair : Fair w origin tr3 j → e = false ∧ rightsOf origin j = some r := fun g => fair (fair_sooner (hs ▸ g))
      have told : ∃ t ∈ tr3, t.told = some (j.place, r) := told.imp fun t h => ⟨hs ▸ List.mem_append_left _ h.1, h.2⟩
      have grip : b2.hand = b2.leads j.spare := hand.trans hi.1.symm
      cases one with
      | false => exact shut_ok (one := false) dis mem away (more inv) own grip fair (.inr told) fun m => (k m).after ext
      | true =>
        clear next hs he' hfile
        refine reaches_ask fun a b3 e3 hb he => ?_
        have inv := hb ▸ inv.later tr3.length
        have own := hb ▸ own.later mem tr3.length
        have calm : Calm jobs .fsync := by simp_all [Calm]
        obtain ⟨i, hi, _⟩ := own.there
        have hand : b3.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
        have he' := he
        cases hfail : w.fails tr3.length with
        | some x =>
          simp only [act, hfail, hand, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have next := inv.keep dis mem away own hi he' calm (Nat.le_refl _) (.inr told)
          exact abandon_ok dis mem away next.1 (own.doom rfl (calm_still calm) (unlucky hfail (.inr (.inr (.inr ⟨rfl, by simp [hand], hand.trans hi.1.symm⟩)))))
            (hand.trans hi.1.symm) fun o => (k (.no o)).after (ext.trans (List.prefix_append _ _))
        | none =>
          simp only [act, hfail, hand, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          have next := inv.keep dis mem away own hi he' calm (Nat.le_refl _) (.inr told)
          exact shut_ok (one := true) dis mem away next.1 (next.2 rfl) (hand.trans hi.1.symm) (fun g => fair (fair_sooner g))
            (hidden_on (.inr told)) fun m => (k m).after (ext.trans (List.prefix_append _ _))

theorem write_ok {r e wt next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (hid : Private r) (fuel : Nat) :
    ∀ {tr d left bytes}, Inv w origin rest W n tr d → Own w origin j tr d (tempFile j r e bytes wt false false) → d.hand = d.leads j.spare →
      bytes ++ left = j.new → left.size ≤ fuel →
      (∀ tr' d', tr <+: tr' → Inv w origin rest W n tr' d' → Own w origin j tr' d' (tempFile j r e j.new wt false false) → d'.hand = d'.leads j.spare →
        Reaches Q w tr' d' (next none)) →
      (∀ x tr' d', tr <+: tr' → Inv w origin rest W n tr' d' → Doomed w origin j tr' d' → d'.hand = d'.leads j.spare → Reaches Q w tr' d' (next (some x))) →
      Reaches Q w tr d (writeAll fuel left next) := by
  have done {bytes left : ByteArray} (h : bytes ++ left = j.new) (z : left.size = 0) : bytes = j.new := by
    rw [ByteArray.size_eq_zero_iff.1 z, ByteArray.append_empty] at h; exact h
  induction fuel with
  | zero => exact fun inv own grip all small good _ => good _ _ List.prefix_rfl inv (done all (Nat.le_zero.1 small) ▸ own) grip
  | succ fuel ih =>
    intro tr d left bytes inv own grip all small good bad
    unfold writeAll
    split
    · next z => exact good _ _ List.prefix_rfl inv (done all z ▸ own) grip
    · next z =>
      refine reaches_ask fun a b e' hb he => ?_
      have inv := hb ▸ inv.later tr.length
      have own := hb ▸ own.later mem tr.length
      have calm : Calm jobs (.write left) := by simp [Calm]
      obtain ⟨i, hi, _⟩ := own.there
      have hand : b.hand = some i := hb ▸ grip_later mem (hb ▸ hi) grip
      cases hfail : w.fails tr.length with
      | some x =>
        obtain ⟨rfl, rfl, inv, dm⟩ := fails_on_hand inv dis mem away own hi hand he hfail (by simp) calm rfl
        exact bad _ _ _ (List.prefix_append _ _) inv dm (hand.trans hi.1.symm)
      | none =>
        have he' := he
        simp only [act, hfail, hand, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have more := inv.keep (n' := n) dis mem away own hi he' calm (by simp [Call.flushes]) (.inl (by
          have := congrArg Rights.mode (private_mod hid)
          simp only at this
          simpa only [plainMode, tempFile, this, Private] using hid))
        have own := more.2 rfl
        have grip : b.hand = b.leads j.spare := hand.trans hi.1.symm
        generalize hm : min (max 1 (w.takes tr.length)) left.size = m at *
        have low : 1 ≤ m := by omega
        have clean : { plainMode (tempFile j r e bytes wt false false) with bytes := bytes ++ left.extract 0 m } =
            tempFile j r e (bytes ++ left.extract 0 m) wt false false := by
          simp only [plainMode, tempFile]
          rw [private_mod hid]
        have own := (congrArg (Own w origin j _ _) clean).mp own
        have all' : (bytes ++ left.extract 0 m) ++ left.extract m left.size = j.new := by
          rw [ByteArray.append_assoc, ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le _), Nat.max_eq_right (by omega),
            ByteArray.extract_zero_size, all]
        simp only
        split
        · next full => exact good _ _ (List.prefix_append _ _) more.1 (done all' (by simp [full]) ▸ own) grip
        · exact ih more.1 own grip all' (by rw [ByteArray.size_extract]; omega) (fun _ _ x => good _ _ ((List.prefix_append _ _).trans x))
            fun _ _ _ x => bad _ _ _ ((List.prefix_append _ _).trans x)

theorem ready_blameless {saw : Seen} (h : Ready j saw) : blame saw.toFacts = none := by
  simp [blame, h.1, h.2.1, h.2.2.1, h.2.2.2.1]

theorem Fresh.fails {why} (h : Fresh w origin j tr d) (bad : ¬ Fair w origin tr j) : At w origin j tr d (.over (.failed why false)) :=
  ⟨h.still, bad, by simp [h.same]⟩

theorem Fresh.idle {c a b} (h : Fresh w origin j tr b) (calm : Calm jobs c) : Fresh w origin j (tr ++ [⟨c, a, b, b⟩]) b :=
  At.on (s := ⟨c, a, b, b⟩) (st := .fresh) h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩⟩ (calm_still calm)

theorem Fresh.create {a b} {file : File} (dis : Distinct jobs) (mem : j ∈ jobs) (h : Fresh w origin j tr b) (sound : b.Sound) (empty : b.leads j.spare = none)
    (ok : file.lost = false) {e : Disk} (he : e = { (b.point j.spare (some b.next)).change b.next (fun _ => file) with hand := some b.next, next := b.next + 1 }) :
    Own w origin j (tr ++ [⟨.create j.spare true, a, b, e⟩]) e file ∧ Near j.spare b e ∧ e.hand = e.leads j.spare := by
  subst he
  have free : origin.leads j.spare = none := h.same ▸ empty
  have ne := ((distinct_places dis).2 j mem j mem).1
  have old : ∀ m, b.leads m ≠ some b.next := fun m e => Nat.lt_irrefl _ (sound.1 m _ e)
  refine ⟨⟨all_snoc h.still (by simp [Swaps]), kept_on h.kept (by simp [Disk.change, Disk.point, ne]) fun x hx _ => ?_, free, all_snoc (fun s hs => ?_) ?_,
    b.next, ⟨by simp [Disk.change, Disk.point], fun m hm => ?_⟩, by simp [Disk.change, Disk.point]⟩,
    ⟨fun m ne => by simp [Disk.change, Disk.point, ne], b.next, fun x ne => by simp [Disk.change, Disk.point, ne], fun m hm => absurd hm (old m),
      .inr (.inr (by simp [Disk.change, Disk.point]))⟩, by simp [Disk.change, Disk.point]⟩
  · have : x ≠ b.next := fun e => old _ (e ▸ hx)
    simp [Disk.change, Disk.point, this]
  · simp [Lost, h.always s hs, free]
  · rintro ⟨x, hx, l⟩
    obtain rfl : b.next = x := by simpa [Disk.change, Disk.point] using hx
    simp [Disk.change, ok] at l
  · by_cases g : m = j.spare
    · exact g
    · simp only [Disk.change, Disk.point, g, ite_false] at hm
      exact absurd hm (old m)

theorem make_ok {one next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (right : one = decide (jobs.length ≤ fewFiles)) (fr : Fresh w origin j tr d) (hand : d.hand = none) (open_ : j.home.drive ∈ W ↔ one = false)
    (k : ∀ m, Ends Q w origin rest W (n + if one then 1 else 0) j tr (madeStage one m) (next m)) : Reaches Q w tr d (make one j next) := by
  have more {tr' d'} (h : Inv w origin rest W n tr' d') : Inv w origin rest W (n + if one then 1 else 0) tr' d' := { h with count := Nat.le_add_right_of_le h.count }
  refine reaches_ask fun a b e' hb he => ?_
  have inv := hb ▸ inv.later tr.length
  have fr : Fresh w origin j tr b := hb ▸ At.later (st := .fresh) mem tr.length fr
  have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
  have calm : Calm jobs (.peek j.place) := by simp [Calm]
  have step := fun (a : Answer (.peek j.place)) he => inv.idle (a := a) (hand := b.hand) dis mem away he calm rfl
  cases hfail : w.fails tr.length with
  | some x =>
    obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
    exact k (.no _) _ _ (List.prefix_append _ _) (more (step _ he)) hand ((fr.idle calm).fails (unlucky hfail (.inl (by simp [Call.places]))))
  | none =>
    have he' := he
    cases hp : b.leads j.place with
    | none =>
      simp only [act, hfail, hp, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact k (.no _) _ _ (List.prefix_append _ _) (more (step _ he')) hand ((fr.idle calm).fails fun g => by
        obtain ⟨i, hi, _⟩ := fr.kept (fair_sooner g)
        simp [hp] at hi)
    | some i =>
      simp only [act, hfail, hp, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have inv := step _ he'
      have fr' := fr.idle (a := .ok (b.file i).toFacts) calm
      simp only
      split
      · next why hw =>
        exact k (.no _) _ _ (List.prefix_append _ _) (more inv) hand (fr'.fails fun g => by
          obtain ⟨x, hx, r, _⟩ := fr.kept (fair_sooner g)
          obtain rfl : i = x := by simpa [hp] using hx
          simp [ready_blameless r] at hw)
      · refine reaches_ask fun a b2 e2 hb he => ?_
        have told : ∃ t ∈ tr ++ [(⟨.peek j.place, .ok (b.file i).toFacts, b, b⟩ : Step)], t.told = some (j.place, (b.file i).rights) :=
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
        generalize hx : tr ++ [(⟨.peek j.place, .ok (b.file i).toFacts, b, b⟩ : Step)] = tr2 at *
        have fr0 := fr
        have ext : tr <+: tr2 := hx ▸ List.prefix_append _ _
        have inv := hb ▸ inv.later tr2.length
        have fr : Fresh w origin j tr2 b2 := hb ▸ At.later (st := .fresh) mem tr2.length fr'
        have hand : b2.hand = none := by rw [← hb, (w.law _ b).hand, hand]
        have calm : Calm jobs (.create j.spare true) := by simp [Calm]
        have about : ∀ {a}, About j ⟨.create j.spare true, a, b2, e2⟩ := .inr (.inl (by simp [Call.places]))
        cases hfail : w.fails tr2.length with
        | some x =>
          obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
          exact k (.no _) _ _ (ext.trans (List.prefix_append _ _)) (more (inv.idle dis mem away he calm rfl)) hand ((fr.idle calm).fails (unlucky hfail about))
        | none =>
          have he' := he
          cases hs : b2.leads j.spare with
          | some x =>
            simp only [act, hfail, hand, hs, ite_true, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact k (.no _) _ _ (ext.trans (List.prefix_append _ _)) (more (inv.idle dis mem away he' calm rfl)) hand ((fr.idle calm).fails fun g => by
              exact nomatch (hs.symm.trans fr.same).trans g.free)
          | none =>
            simp only [act, hfail, hand, hs, Prod.mk.injEq] at he
            obtain ⟨rfl, he⟩ := he
            have inv0 := inv
            obtain ⟨own, near, grip⟩ := fr.create (a := .ok ()) dis mem inv.sound hs rfl he.symm
            have hidden : Private { (w.born tr2.length).1 with mode := (w.born tr2.length).1.mode &&& privateMode } := by
              simp [Private, Nat.and_assoc]
            have inv := inv.near (n' := n) dis mem away he' near (by simp [← he, Disk.change, Disk.point]) (.inl own.free) calm (by simp [Call.flushes])
              fun _ x hx => by
                obtain ⟨y, hy, hf⟩ := own.there
                obtain rfl : y = x := by simpa [hy.1] using hx
                exact .inl (hf ▸ hidden)
            have watched : b2.watch j.spare.home.drive = !one := by
              have := (inv0.watch j.home.drive).trans open_
              rw [Bool.eq_iff_iff, Bool.not_eq_true']
              exact this
            have fair : Fair w origin (tr2 ++ [⟨.create j.spare true, .ok (), b2, e2⟩]) j →
                (w.born tr2.length).2 = false ∧ rightsOf origin j = some (b.file i).rights := fun g => ⟨(lucky g about).2, by
              obtain ⟨x, hx, _, q⟩ := fr0.kept (fair_sooner (hx ▸ fair_sooner g))
              obtain rfl : i = x := by simpa [hp] using hx
              exact q⟩
            generalize hx2 : tr2 ++ [(⟨.create j.spare true, .ok (), b2, e2⟩ : Step)] = tr3 at *
            have ext : tr <+: tr3 := ext.trans (hx2 ▸ List.prefix_append _ _)
            refine write_ok (bytes := .empty) (wt := !one) dis mem away hidden _ inv (watched ▸ own) grip (by simp) (Nat.le_refl _) ?_ ?_
            · intro tr4 d4 ext4 inv own grip
              exact dress_ok dis mem away inv right own grip (fun g => fair (by obtain ⟨_, rfl⟩ := ext4; exact fair_sooner g)) hidden
                (told.imp fun t h => ⟨ext4.subset (hx2 ▸ List.mem_append_left _ h.1), h.2⟩) fun m => (k m).after (ext.trans ext4)
            · intro x tr4 d4 ext4 inv dm grip
              exact abandon_ok dis mem away (more inv) dm grip fun o => (k (.no o)).after (ext.trans ext4)

theorem act_rename {k b i} (hf : w.fails k = none) (dis : Distinct jobs) (mem : j ∈ jobs) (hi : Only b j.spare i) :
    ∃ e, act w k b (.rename j.spare j.place) = (.ok (), e) ∧
      (∀ m, e.leads m = if m = j.place then some i else if m = j.spare then none else b.leads m) ∧ e.hand = b.hand ∧ e.watch = b.watch ∧
      ∀ x, (e.file x).what = (b.file x).what ∧ (b.leads j.place ≠ some x → e.file x = b.file x) := by
  have ne := ((distinct_places dis).2 j mem j mem).1
  have no : b.leads j.place ≠ some i := fun h => ne (hi.2 _ h)
  have same : j.spare.home.drive = j.place.home.drive := rfl
  simp only [act, hf, hi.1, no, same, ne_eq, not_true_eq_false, ite_false]
  refine ⟨_, rfl, ?_⟩
  split
  · exact ⟨fun m => rfl, rfl, rfl, fun x => ⟨rfl, fun _ => rfl⟩⟩
  · next y hy =>
    refine ⟨fun m => rfl, rfl, rfl, fun x => ⟨?_, fun h => ?_⟩⟩
    · simp only [Disk.change, Disk.point]; split <;> rfl
    · have : x ≠ y := fun e => h (e ▸ hy)
      simp [Disk.change, Disk.point, this]

theorem what_eq {f g : File} (h : f.what = g.what) : f.rights = g.rights := congrArg (·.2.1) h

theorem swap_ok {r wt next} (dis : Distinct jobs) (mem : j ∈ jobs) (away : ∀ x ∈ rest, x.1 ≠ j) (inv : Inv w origin rest W n tr d)
    (held : At w origin j tr d (.held r wt true)) (hand : d.hand = none) (k : ∀ o, Ends Q w origin rest W n j tr (.over o) (next o)) :
    Reaches Q w tr d (swap j r next) := by
  refine reaches_ask fun a b e' hb he => ?_
  have inv := hb ▸ inv.later tr.length
  obtain ⟨own, agree⟩ := (hb ▸ held.later mem tr.length : At w origin j tr b (.held r wt true))
  have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
  have calm : Calm jobs (.look j.place) := by simp [Calm]
  have step := fun (a : Answer (.look j.place)) he => inv.idle (a := a) (hand := b.hand) dis mem away he calm rfl
  have quit {a : Answer (.look j.place)} {why} (he : act w tr.length b (.look j.place) = (a, b)) (bad : ¬ Fair w origin (tr ++ [⟨.look j.place, a, b, b⟩]) j) :
      Reaches Q w (tr ++ [⟨.look j.place, a, b, b⟩]) b (drop j why next) :=
    drop_ok dis mem away (step _ he) (own.doom rfl (calm_still calm) bad) hand fun o => (k o).after (List.prefix_append _ _)
  cases hfail : w.fails tr.length with
  | some x =>
    obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
    exact quit he (unlucky hfail (.inl (by simp [Call.places])))
  | none =>
    have he' := he
    cases hp : b.leads j.place with
    | none =>
      simp only [act, hfail, hp, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact quit he' fun g => by
        obtain ⟨i, hi, _⟩ := own.kept (fair_sooner g)
        simp [hp] at hi
    | some i =>
      have truth {tr'} (g : Fair w origin (tr ++ tr') j) : Ready j (b.file i).toSeen ∧ (b.file i).rights = r := by
        obtain ⟨x, hx, r, q⟩ := own.kept (fair_sooner g)
        obtain rfl : i = x := by simpa [hp] using hx
        exact ⟨r, by simpa [q] using agree (fair_sooner g)⟩
      simp only [act, hfail, hp] at he
      split at he
      · next link =>
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact quit he' fun g => nomatch link.symm.trans (truth g).1.1
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp only
        split
        · next rd _ =>
          split
          · next same =>
            have inv := step _ he'
            have own : Own w origin j (tr ++ [⟨.look j.place, .ok (b.file i).toSeen, b, b⟩]) b _ :=
              (At.on (s := ⟨.look j.place, .ok (b.file i).toSeen, b, b⟩) (st := .held r wt true) ⟨own, agree⟩
                ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩⟩ (calm_still calm)).1
            have last : (tr ++ [(⟨.look j.place, .ok (b.file i).toSeen, b, b⟩ : Step)]).getLast? = some ⟨.look j.place, .ok (b.file i).toSeen, b, b⟩ := by simp
            generalize hx : tr ++ [(⟨.look j.place, .ok (b.file i).toSeen, b, b⟩ : Step)] = tr2 at *
            have ext : tr <+: tr2 := hx ▸ List.prefix_append _ _
            refine reaches_ask fun a2 b2 e2 hb he => ?_
            have inv := hb ▸ inv.later tr2.length
            have own := hb ▸ own.later mem tr2.length
            have hand : b2.hand = none := by rw [← hb, (w.law _ b).hand, hand]
            obtain ⟨t, ht, hfile⟩ := own.there
            cases hfail : w.fails tr2.length with
            | some x =>
              obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
              have still : ¬ Swaps j ⟨.rename j.spare j.place, .error x, e2, e2⟩ := by simp [Swaps, Step.ok]
              refine drop_ok dis mem away (inv.on (s := ⟨.rename j.spare j.place, .error x, e2, e2⟩) inv.sound ⟨fun _ _ _ => ⟨rfl, fun _ _ => rfl⟩,
                fun _ _ g => by simp [Swaps, Step.ok] at g, inv.hidden, by simp, by simp⟩ (by simp [Call.flushes]) inv.watch fun x hx =>
                  ⟨(inv.rest x hx).1, (inv.rest x hx).2.on (s := ⟨.rename j.spare j.place, .error _, e2, e2⟩)
                    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => ⟨h, rfl⟩⟩ (by simp [Swaps, Step.ok])⟩)
                (own.doom rfl still (unlucky hfail (.inl (by simp [Call.places])))) hand fun o => (k o).after (ext.trans (List.prefix_append _ _))
            | none =>
              obtain ⟨e3, act3, leads, hand3, watch3, files⟩ := act_rename hfail dis mem ht
              have he' := he
              rw [act3, Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              have ne := ((distinct_places dis).2 j mem j mem).1
              have done : Swaps j ⟨.rename j.spare j.place, .ok (), b2, e3⟩ := ⟨rfl, rfl⟩
              have only : ∀ x ∈ jobs, Swaps x ⟨.rename j.spare j.place, .ok (), b2, e3⟩ → x = j := fun x hx g => by
                have := g.1
                simp only [Call.rename.injEq] at this
                exact (((distinct_places dis).2 j mem x hx).2.1 this.2).symm
              have far : ∀ x ∈ jobs, x ≠ j → x.place ≠ j.place ∧ x.place ≠ j.spare ∧ x.spare ≠ j.place ∧ x.spare ≠ j.spare := fun x hx ne =>
                have a := (distinct_places dis).2 x hx j mem
                ⟨fun e => ne (a.2.1 e), a.1, fun e => ((distinct_places dis).2 j mem x hx).1 e.symm, fun e => ne (a.2.2 e)⟩
              have gone : e3.leads j.spare = none := by simp [leads, ne.symm]
              refine k .saved _ _ (ext.trans (List.prefix_append _ _)) (inv.on (s := ⟨.rename j.spare j.place, .ok (), b2, e3⟩) ?_ ⟨fun m no1 no2 => ?_, fun x hx g => ?_, fun x hx free y hy => ?_, by simp, by simp⟩
                (by simp [Call.flushes]) (by simpa only [watch3] using inv.watch) fun x hx => ?_) (hand3.trans hand)
                ⟨⟨_, List.mem_append_right _ (List.mem_singleton_self _), done⟩, all_snoc own.fine (by simp [Lost, gone]), gone, own.free⟩
              · have := every_call_stays_sound w tr2.length b2 (.rename j.spare j.place) inv.sound
                rwa [act3] at this
              · have a : m ≠ j.place := fun e => no2 ⟨j, mem, e, done⟩
                have c : m ≠ j.spare := fun e => no1 ⟨j, mem, e, own.free⟩
                exact ⟨by simp [leads, a, c], fun x _ => (files x).1⟩
              · obtain rfl := only x hx g
                exact ⟨_, _, t, last, rfl, rd, ht.1, by simp [hfile, tempFile, same], by simp [hfile, tempFile], by simp [hfile, tempFile]⟩
              · by_cases g : x = j
                · subst g; simp [gone] at hy
                · have f := far x hx g
                  rw [leads, ite_eq_right f.2.2.1, ite_eq_right f.2.2.2] at hy
                  exact what_eq (files y).1 ▸ inv.hidden x hx free y hy
              · obtain ⟨hx1, hx2⟩ := inv.rest x hx
                have f := far x.1 hx1 (away x hx)
                refine ⟨hx1, hx2.on (s := ⟨.rename j.spare j.place, .ok (), b2, e3⟩) ⟨by simp [leads, f], by simp [leads, f], fun y hy one => ?_, fun y _ => what_eq (files y).1, fun y hy => ?_⟩
                  fun g => away x hx (only _ hx1 g)⟩
                · rw [(files y).2 fun g => ?_]
                  have hy : b2.leads x.1.place = some y := hy
                  have one : (b2.file y).links = 1 := one
                  have := inv.sound.2 y [x.1.place, j.place] (by simp [f.1]) (by simp [hy, g])
                  simp [one] at this
                · have hy : Only b2 x.1.spare y := hy
                  refine ⟨⟨by simp [leads, f, hy.1], fun m hm => ?_⟩, (files y).2 fun g => f.2.2.1 (hy.2 _ g).symm⟩
                  rw [leads] at hm
                  split at hm
                  · cases hm; exact absurd (hy.2 _ ht.1).symm f.2.2.2
                  · split at hm
                    · cases hm
                    · exact hy.2 m hm
          · next other => exact quit he' fun g => other (truth g).2
        · next no _ => exact quit he' fun g => no (truth g).1

theorem Inv.part (h : Inv w origin rest W n tr d) (sub : ∀ x ∈ rest', x ∈ rest) : Inv w origin rest' W n tr d :=
  { h with rest := fun x hx => h.rest x (sub x hx) }

theorem Inv.join {st} (h : Inv w origin rest W n tr d) (mem : j ∈ jobs) (at_ : At w origin j tr d st) (sub : ∀ x ∈ rest', x = (j, st) ∨ x ∈ rest) :
    Inv w origin rest' W n tr d :=
  { h with rest := fun x hx => (sub x hx).elim (fun e => e ▸ ⟨mem, at_⟩) (h.rest x) }

theorem Inv.wide {b c a e} (h : Inv w origin rest W n tr b) (he : act w tr.length b c = (a, e)) (calm : Calm jobs c) (leads : e.leads = b.leads)
    (text : ∀ i, (e.file i).toSeen = (b.file i).toSeen) (watch : ∀ v, e.watch v = true ↔ v ∈ W') (count : n + (if c.flushes then 1 else 0) ≤ n')
    (rest : ∀ x ∈ rest', x.1 ∈ jobs ∧ At w origin x.1 (tr ++ [⟨c, a, b, e⟩]) e x.2) : Inv w origin rest' W' n' (tr ++ [⟨c, a, b, e⟩]) e := by
  refine Inv.on (s := ⟨c, a, b, e⟩) h ?_ ⟨fun m _ _ => ⟨by simp only [leads], fun i _ => by simp only [File.what, text]⟩,
    fun _ _ g => absurd g (calm_still calm), fun x hx free i hi => ?_, calm.2.1, calm.2.2⟩ count watch rest
  · have := every_call_stays_sound w tr.length b c h.sound
    rwa [he] at this
  · simp only [leads] at hi
    simpa only [text] using h.hidden x hx free i hi

theorem home_drive (jobs : List Job) (v : Nat) : (homeOf jobs v).drive = v := by
  unfold homeOf
  cases h : (jobs.map (·.home)).find? (·.drive = v) with
  | none => rfl
  | some x => simpa using List.find?_some h

theorem error_cons (u v e : Nat) (errors : List (Nat × Nat)) : errorFor u ((v, e) :: errors) = if v = u then some e else errorFor u errors := by
  unfold errorFor
  by_cases h : v = u <;> simp [h]

def Barred (w : World jobs) (origin : Disk) (errors : List (Nat × Nat)) (tr : List Step) : Prop :=
  ∀ j ∈ jobs, (errorFor j.home.drive errors).isSome = true → ¬ Fair w origin tr j

theorem Barred.on {errors} {tr' : List Step} (h : Barred w origin errors tr) (ext : tr <+: tr') : Barred w origin errors tr' :=
  fun j mem e f => h j mem e (by obtain ⟨_, rfl⟩ := ext; exact fair_sooner f)

theorem Barred.more {errors v x c a b e y} (h : Barred w origin errors tr) (hf : w.fails tr.length = some x) (dr : c.drive = some v) :
    Barred w origin ((v, y) :: errors) (tr ++ [⟨c, a, b, e⟩]) := fun j mem g => by
  rw [error_cons] at g
  split at g
  · next same => exact unlucky hf (.inr (.inr (.inl (same ▸ dr))))
  · exact h.on (List.prefix_append _ _) j mem g

def fresh (js : List Job) : List (Job × Stage) := js.map fun j => (j, .fresh)

theorem openAll_ok {all : List Nat} {next} (vs : List Nat) : ∀ {opened errors tr d}, Inv w origin (fresh jobs) opened 0 tr d → d.hand = none → Barred w origin errors tr →
    (∀ v ∈ all, v ∈ vs ∨ v ∈ opened ∨ (errorFor v errors).isSome = true) →
    (∀ opened' errors' tr' d', Inv w origin (fresh jobs) opened' 0 tr' d' → d'.hand = none → Barred w origin errors' tr' →
      (∀ v ∈ all, v ∈ opened' ∨ (errorFor v errors').isSome = true) → opened'.length ≤ opened.length + vs.length → (vs = [] → opened' = opened) →
      Reaches Q w tr' d' (next opened' errors')) → Reaches Q w tr d (openAll jobs vs opened errors next) := by
  induction vs with
  | nil => exact fun inv hand bar cover k => k _ _ _ _ inv hand bar (by simpa using cover) (Nat.le_refl _) fun _ => rfl
  | cons v vs ih =>
    intro opened errors tr d inv hand bar cover k
    refine reaches_ask fun a b e hb he => ?_
    have inv := hb ▸ inv.later tr.length
    have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
    have calm : Calm jobs (.watch (homeOf jobs v)) := by simp [Calm]
    have stay {a e} (leads : e.leads = b.leads) (file : e.file = b.file) : ∀ x ∈ fresh jobs, x.1 ∈ jobs ∧ At w origin x.1 (tr ++ [⟨.watch (homeOf jobs v), a, b, e⟩]) e x.2 :=
      fun x hx => ⟨(inv.rest x hx).1, (inv.rest x hx).2.on (s := ⟨.watch (homeOf jobs v), a, b, e⟩) ⟨by simp only [leads], by simp only [leads], by simp [file], by simp [file],
        fun i h => ⟨by simpa only [Only, leads] using h, by simp [file]⟩⟩ (calm_still calm)⟩
    cases hfail : w.fails tr.length with
    | some x =>
      obtain ⟨rfl, rfl⟩ := act_fails hfail he (by simp)
      refine ih (inv.wide he calm rfl (fun _ => rfl) inv.watch (by simp [Call.flushes]) (stay rfl rfl)) hand (bar.more hfail (by simp [Call.drive, home_drive])) ?_
        fun o er t d i h b c l _ => k o er t d i h b c (by simp only [List.length_cons]; omega) (by simp)
      intro u hu
      rw [error_cons]
      rcases cover u hu with h | h | h
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact .inl h
      · exact .inr (.inl h)
      · split <;> simp [h]
    | none =>
      have he' := he
      simp only [act, hfail, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ih (inv.wide (W' := v :: opened) he' calm rfl (fun _ => rfl) (fun u => ?_) (by simp [Call.flushes]) (stay rfl rfl)) hand (bar.on (List.prefix_append _ _)) ?_
        fun o er t d i h b c l _ => k o er t d i h b c (by simp only [List.length_cons] at l ⊢; omega) (by simp)
      · simp [home_drive, inv.watch u]
      · intro u hu
        rcases cover u hu with h | h | h
        · rcases List.mem_cons.1 h with rfl | h
          · simp
          · exact .inl h
        · exact .inr (.inl (List.mem_cons_of_mem _ h))
        · exact .inr (.inr h)

def staged (one : Bool) (x : Job × Made) : Job × Stage := (x.1, madeStage one x.2)

theorem makeAll_ok {one errors next} (dis : Distinct jobs) (right : one = decide (jobs.length ≤ fewFiles))
    (open_ : ∀ j ∈ jobs, errorFor j.home.drive errors = none → (j.home.drive ∈ W ↔ one = false)) (js : List Job) : ∀ {made tr d n},
    made.reverse.map (·.1) ++ js = jobs → Inv w origin (made.map (staged one) ++ fresh js) W n tr d → d.hand = none → Barred w origin errors tr →
    (∀ x ∈ made, ∀ r, x.2 = .yes r → errorFor x.1.home.drive errors = none) →
    (∀ made' tr' d', made'.reverse.map (·.1) = jobs → Inv w origin (made'.map (staged one)) W (n + if one then js.length else 0) tr' d' → d'.hand = none →
      (∀ x ∈ made', ∀ r, x.2 = .yes r → errorFor x.1.home.drive errors = none) → Reaches Q w tr' d' (next made')) →
    Reaches Q w tr d (makeAll one errors js made next) := by
  induction js with
  | nil => exact fun all inv hand _ yes k => k _ _ _ (by simpa using all) (by simpa [fresh] using inv) hand yes
  | cons j js ih =>
    intro made tr d n all inv hand bar yes k
    have mem : j ∈ jobs := all ▸ by simp
    have now := (inv.rest (j, .fresh) (by simp [fresh])).2
    have away : ∀ x ∈ made.map (staged one) ++ fresh js, x.1 ≠ j := by
      have nd := (distinct_places dis).1
      rw [← all, List.nodup_append, List.nodup_cons] at nd
      intro x hx e
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact nd.2.2 y.1 (List.mem_map.2 ⟨y, by simpa using hy, rfl⟩) j (by simp) e
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact nd.2.1.1 (e ▸ hy)
    have others := inv.part (rest' := made.map (staged one) ++ fresh js) fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
    have join {m tr' d' n'} (inv : Inv w origin (made.map (staged one) ++ fresh js) W n' tr' d') (at_ : At w origin j tr' d' (madeStage one m)) :
        Inv w origin (((j, m) :: made).map (staged one) ++ fresh js) W n' tr' d' := inv.join mem at_ fun x hx =>
      List.mem_cons.1 (show x ∈ (j, madeStage one m) :: (made.map (staged one) ++ fresh js) from hx)
    have all' {m} : ((j, m) :: made).reverse.map (·.1) ++ js = jobs := by simpa using all
    unfold makeAll
    split
    · next e he =>
      refine ih all' (join others (Fresh.fails now (bar j mem (by simp [he])))) hand bar (by simpa using yes) fun made' tr' d' a i h y => k made' tr' d' a ?_ h y
      exact { i with count := Nat.le_trans i.count (by cases one <;> simp) }
    · next he =>
      refine make_ok dis mem away others right now hand (open_ j mem he) fun m tr' d' ext i h at_ => ih all' (join i at_) h (bar.on ext) (fun x hx r hr => ?_)
        fun made' tr' d' a i h y => k made' tr' d' a ?_ h y
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact he
        · exact yes x hx r hr
      · exact { i with count := Nat.le_trans i.count (by cases one <;> simp; omega) }

def flushed (done : List Nat) (errors : List (Nat × Nat)) (x : Job × Made) : Job × Stage := (x.1, match x.2 with
  | .no o => .over o
  | .yes r => if (errorFor x.1.home.drive errors).isSome then .lost else .held r true (done.contains x.1.home.drive))

theorem At.over_on {s o} (h : At w origin j tr s.before (.over o)) (same : s.after.leads = s.before.leads) (still : ¬ Swaps j s) :
    At w origin j (tr ++ [s]) s.after (.over o) := by
  match o, h with
  | .saved, ⟨⟨t, ht, a⟩, b, c, e⟩ => exact ⟨⟨t, by simp [ht], a⟩, all_snoc b (by simp [Lost, same, c]), by rw [same]; exact c, e⟩
  | .failed _ left, ⟨a, b, c⟩ =>
    refine ⟨all_snoc a still, fun f => b (fair_sooner f), ?_⟩
    rw [same]
    split <;> simp_all only [ite_true, ite_false, Bool.false_eq_true]
    · obtain ⟨c, t, ht, e⟩ := c
      exact ⟨c, t, by simp [ht], e⟩

theorem Own.sync {s f g} (h : Own w origin j tr s.before f) (leads : s.after.leads = s.before.leads) (file : ∀ i, s.before.file i = f → s.after.file i = g)
    (text : ∀ i, (s.after.file i).toSeen = (s.before.file i).toSeen) (still : ¬ Swaps j s) (ok : g.lost = false) : Own w origin j (tr ++ [s]) s.after g := by
  obtain ⟨i, hi, hf⟩ := h.there
  refine ⟨all_snoc h.still still, kept_on h.kept (by rw [leads]) fun i _ _ => text i, h.free, all_snoc h.fine ?_, i, by simpa only [Only, leads] using hi, file i hf⟩
  rintro ⟨x, hx, l⟩
  obtain rfl : i = x := by simpa [leads, hi.1] using hx
  simp [file i hf, ok] at l

theorem flushAll_ok {made next} (big : ¬ jobs.length ≤ fewFiles) (vs : List Nat) : ∀ {done : List Nat} {errors tr d n},
    Inv w origin (made.map (flushed done errors)) W n tr d → d.hand = none → (∀ v ∈ vs, v ∈ W) →
    (∀ (done' : List Nat) errors' tr' d', Inv w origin (made.map (flushed done' errors')) W (n + vs.length) tr' d' → d'.hand = none → (∀ v, v ∈ vs ∨ v ∈ done → v ∈ done') →
      Reaches Q w tr' d' (next errors')) → Reaches Q w tr d (flushAll made vs errors next) := by
  induction vs with
  | nil => exact fun inv hand _ k => k _ _ _ _ inv hand fun v h => by simpa using h
  | cons v vs ih =>
    intro done errors tr d n inv hand sub k
    have cover {done' : List Nat} (h : ∀ u, u ∈ vs ∨ u ∈ v :: done → u ∈ done') : ∀ u, u ∈ v :: vs ∨ u ∈ done → u ∈ done' := fun u hu => h u (by
      simp only [List.mem_cons] at hu ⊢; rcases hu with (h | h) | h <;> simp [h])
    unfold flushAll
    split
    · refine reaches_ask fun a b e hb he => ?_
      have inv := hb ▸ inv.later tr.length
      have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
      have calm : Calm jobs (.syncfs v) := by simp [Calm, big]
      have still {x : Job} {a e} := calm_still (jobs := jobs) (j := x) (a := a) (b := b) (e := e) calm
      cases hfail : w.fails tr.length with
      | some y =>
        have he' := he
        simp only [act, hfail, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have text : ∀ i, ((b.onDrive v File.lose).file i).toSeen = (b.file i).toSeen := fun i => by
          simp only [Disk.onDrive, File.lose]; repeat' split
          all_goals rfl
        refine ih (n := n + 1) (done := v :: done) (inv.wide he' calm rfl text inv.watch (Nat.le_refl _) fun x hx => ?_) hand (fun u hu => sub u (List.mem_cons_of_mem _ hu))
          fun done' er tr' d' i h c => k done' er tr' d' { i with count := Nat.le_trans i.count (by simp only [List.length_cons]; omega) } h (cover c)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨mem, at_⟩ := inv.rest _ (List.mem_map.2 ⟨z, hz, rfl⟩)
        refine ⟨mem, ?_⟩
        obtain ⟨x, m⟩ := z
        cases m with
        | no o => exact At.over_on (s := ⟨.syncfs v, _, b, _⟩) at_ rfl still
        | yes r =>
          simp only [flushed, error_cons] at at_ ⊢
          by_cases dr : v = x.home.drive
          · simp only [dr, ite_true, Option.isSome_some]
            have bad := unlucky (w := w) (origin := origin) (tr := tr) (j := x) (c := .syncfs v) (a := .error y) (b := b) (e := b.onDrive v File.lose) hfail (.inr (.inr (.inl (congrArg some dr))))
            split at at_
            · obtain ⟨i, hi⟩ := at_.there
              exact dr ▸ ⟨all_snoc at_.still still, at_.free, fun f => at_.unfair (fair_sooner f), i, hi⟩
            · exact dr ▸ at_.1.doom (s := ⟨.syncfs v, .error y, b, b.onDrive v File.lose⟩) rfl still bad
          · simp only [dr, ite_false]
            split at at_
            · next lost =>
              obtain ⟨i, hi⟩ := at_.there
              simp only [lost, ite_true]
              exact ⟨all_snoc at_.still still, at_.free, fun f => at_.unfair (fair_sooner f), i, hi⟩
            · next fine =>
              have : (v :: done).contains x.home.drive = done.contains x.home.drive := by simp [Ne.symm dr]
              simp only [fine, this]
              refine ⟨at_.1.sync (s := ⟨.syncfs v, .error y, b, _⟩) rfl (fun i (hi : b.file i = _) => ?_) text still rfl, fun g => at_.2 (fair_sooner g)⟩
              have : (b.file i).drive ≠ v := by rw [hi]; exact Ne.symm dr
              exact (show (b.onDrive v File.lose).file i = b.file i by simp [Disk.onDrive, this]).trans hi
      | none =>
        have he' := he
        have on : b.watch v = true := (inv.watch v).2 (sub v (List.mem_cons_self ..))
        simp only [act, hfail, on, ite_true, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have text : ∀ i, ((b.onDrive v File.settle).file i).toSeen = (b.file i).toSeen := fun i => by
          simp only [Disk.onDrive, File.settle]; repeat' split
          all_goals rfl
        refine ih (n := n + 1) (done := v :: done) (inv.wide he' calm rfl text inv.watch (Nat.le_refl _) fun x hx => ?_) hand (fun u hu => sub u (List.mem_cons_of_mem _ hu))
          fun done' er tr' d' i h c => k done' er tr' d' { i with count := Nat.le_trans i.count (by simp only [List.length_cons]; omega) } h (cover c)
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
        obtain ⟨mem, at_⟩ := inv.rest _ (List.mem_map.2 ⟨z, hz, rfl⟩)
        refine ⟨mem, ?_⟩
        obtain ⟨x, m⟩ := z
        cases m with
        | no o => exact At.over_on (s := ⟨.syncfs v, _, b, _⟩) at_ rfl still
        | yes r =>
          simp only [flushed] at at_ ⊢
          split at at_
          · next lost =>
            obtain ⟨i, hi⟩ := at_.there
            simp only [lost, ite_true]
            exact ⟨all_snoc at_.still still, at_.free, fun f => at_.unfair (fair_sooner f), i, hi⟩
          · next fine =>
            simp only [fine]
            refine ⟨at_.1.sync (s := ⟨.syncfs v, .ok (), b, _⟩) rfl (fun i (hi : b.file i = _) => ?_) text still rfl, fun g => at_.2 (fair_sooner g)⟩
            by_cases dr : v = x.home.drive
            · simp [Disk.onDrive, hi, tempFile, dr, File.settle]
            · have : (b.file i).drive ≠ v := by rw [hi]; exact Ne.symm dr
              refine ((show (b.onDrive v File.settle).file i = b.file i by simp [Disk.onDrive, this]).trans hi).trans ?_
              simp [Ne.symm dr]
    · next none_ =>
      have same : made.map (flushed (v :: done) errors) = made.map (flushed done errors) := List.map_congr_left fun x hx => by
        obtain ⟨x, m⟩ := x
        cases m with
        | no o => rfl
        | yes r =>
          have : x.home.drive ≠ v := fun e => none_ (List.any_eq_true.2 ⟨_, hx, by simp [waits, e]⟩)
          simp [flushed, this]
      refine ih (done := v :: done) (same ▸ inv) hand (fun u hu => sub u (List.mem_cons_of_mem _ hu))
        fun done' er tr' d' i h c => k done' er tr' d' { i with count := Nat.le_trans i.count (by simp only [List.length_cons]; omega) } h (cover c)

def ended (outs : List (Job × Outcome)) : List (Job × Stage) := outs.map fun x => (x.1, .over x.2)

theorem finishAll_ok {errors next} {st : Job × Made → Job × Stage} (dis : Distinct jobs) (name : ∀ x, (st x).1 = x.1) (no : ∀ j o, st (j, .no o) = (j, .over o))
    (left : List (Job × Made)) : ∀ {outs tr d}, (∀ x ∈ left, ∀ r, x.2 = .yes r → st x = (x.1, .lost) ∧ (errorFor x.1.home.drive errors).isSome = true ∨
        errorFor x.1.home.drive errors = none ∧ ∃ wt, st x = (x.1, .held r wt true)) →
    left.reverse.map (·.1) ++ outs.map (·.1) = jobs → Inv w origin (left.map st ++ ended outs) W n tr d → d.hand = none →
    (∀ outs' tr' d', outs'.map (·.1) = jobs → Inv w origin (ended outs') W n tr' d' → d'.hand = none → Reaches Q w tr' d' (next (outs'.map (·.2)))) →
    Reaches Q w tr d (finishAll errors left (outs.map (·.2)) next) := by
  induction left with
  | nil => exact fun _ all inv hand k => k _ _ _ (by simpa using all) (by simpa using inv) hand
  | cons x left ih =>
    obtain ⟨j, m⟩ := x
    intro outs tr d kind all inv hand k
    have mem : j ∈ jobs := all ▸ by simp
    have now := (inv.rest (st (j, m)) (by simp)).2
    have away : ∀ x ∈ left.map st ++ ended outs, x.1 ≠ j := by
      have nd := (distinct_places dis).1
      rw [← all] at nd
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.nodup_append, List.nodup_cons] at nd
      intro x hx e
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact nd.2.2 y.1 (List.mem_map.2 ⟨y, by simpa using hy, rfl⟩) j (by simp) ((name y).symm.trans e)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact nd.2.1.1 (List.mem_map.2 ⟨y, hy, e⟩)
    have others := inv.part (rest' := left.map st ++ ended outs) fun x hx => List.mem_cons_of_mem _ hx
    have go (o : Outcome) : Ends Q w origin (left.map st ++ ended outs) W n j tr (.over o) (finishAll errors left (o :: outs.map (·.2)) next) := fun tr' d' _ inv hand at_ =>
      ih (outs := (j, o) :: outs) (fun x hx => kind x (List.mem_cons_of_mem _ hx)) (by simpa using all) (inv.join mem at_ fun x hx => by
        simp only [ended, List.map_cons, List.mem_append, List.mem_cons] at hx ⊢
        rcases hx with h | h | h <;> simp [h]) hand k
    cases m with
    | no o => exact go o _ _ List.prefix_rfl others hand (by rw [no] at now; exact now)
    | yes r =>
      unfold finishAll finish
      rcases kind _ (List.mem_cons_self ..) r rfl with ⟨a, b⟩ | ⟨a, wt, b⟩
      · obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 b
        simp only at he
        simp only [he]
        exact drop_ok dis mem away others (by rw [a] at now; exact now) hand go
      · simp only at a
        simp only [a]
        exact swap_ok dis mem away others (by rw [b] at now; exact now) hand go

theorem closeAll_ok {outs next} (vs : List Nat) : ∀ {W tr d}, (∀ v ∈ W, v ∈ vs) → Inv w origin (ended outs) W n tr d → d.hand = none →
    (∀ tr' d', Inv w origin (ended outs) [] n tr' d' → d'.hand = none → Reaches Q w tr' d' next) → Reaches Q w tr d (closeAll vs next) := by
  induction vs with
  | nil =>
    intro W tr d sub inv hand k
    obtain rfl : W = [] := List.eq_nil_iff_forall_not_mem.2 fun v h => nomatch sub v h
    exact k _ _ inv hand
  | cons v vs ih =>
    intro W tr d sub inv hand k
    refine reaches_ask fun a b e hb he => ?_
    have inv := hb ▸ inv.later tr.length
    have hand : b.hand = none := by rw [← hb, (w.law _ d).hand, hand]
    have calm : Calm jobs (.unwatch v) := by simp [Calm]
    have shape : e.leads = b.leads ∧ e.hand = b.hand ∧ (∀ i, (e.file i).toSeen = (b.file i).toSeen) ∧ ∀ u, e.watch u = true ↔ u ≠ v ∧ b.watch u = true := by
      have off : ∀ i, ((b.onDrive v (fun f => { f with watched := false })).file i).toSeen = (b.file i).toSeen := fun i => by
        simp only [Disk.onDrive]; split <;> rfl
      cases hfail : w.fails tr.length with
      | some x =>
        simp only [act, hfail, Prod.mk.injEq] at he
        obtain ⟨_, rfl⟩ := he
        exact ⟨rfl, rfl, off, fun u => by simp⟩
      | none =>
        simp only [act, hfail] at he
        split at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨_, rfl⟩ := he
        · exact ⟨rfl, rfl, off, fun u => by simp⟩
        · next no _ => exact ⟨rfl, rfl, fun _ => rfl, fun u => ⟨fun h => ⟨fun e => no (e ▸ h), h⟩, fun h => h.2⟩⟩
    refine ih (W := W.filter (· ≠ v)) (fun u hu => ?_) (inv.wide he calm shape.1 shape.2.2.1 (fun u => ?_) (by simp [Call.flushes]) fun x hx => ?_) (shape.2.1.trans hand) k
    · simp only [List.mem_filter, decide_eq_true_eq] at hu
      exact (List.mem_cons.1 (sub u hu.1)).resolve_left hu.2
    · rw [shape.2.2.2, inv.watch]; simp [and_comm]
    · obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx
      exact ⟨(inv.rest _ hx).1, (inv.rest _ hx).2.over_on (s := ⟨.unwatch v, a, b, e⟩) shape.1 (calm_still calm)⟩

structure Kept.All (w : World jobs) (origin : Disk) (steps : List Step) (outs : List (Job × Outcome)) (last : Disk) : Prop where
  names : outs.map (·.1) = jobs
  inv : ∃ n, Inv w origin (ended outs) [] n steps last ∧ n ≤ if jobs.length ≤ fewFiles then jobs.length else (drives jobs).length
  hand : last.hand = none

theorem saveWith_ok (dis : Distinct jobs) (start : Start origin) :
    Reaches (fun steps result last => ∃ outs, result = outs.map (·.2) ∧ Kept.All w origin steps outs last) w [] origin (saveWith (jobs.length ≤ fewFiles) jobs) := by
  have first : Inv w origin (fresh jobs) [] 0 [] origin := ⟨start.1, fun xs s ys e => by simp at e, Nat.le_refl _, fun v => by simp [start.2.2],
    fun j _ free i hi => by simp [free] at hi, fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact ⟨hj, by simp, fun f => by
        obtain ⟨i, hi, r⟩ := f.ready
        exact ⟨i, hi, r, by simp [rightsOf, hi]⟩, rfl, by simp⟩⟩
  unfold saveWith
  refine openAll_ok (all := if decide (jobs.length ≤ fewFiles) then [] else drives jobs) _ first start.2.1 (fun _ _ h => by simp [errorFor] at h) (fun v h => .inl h) ?_
  intro opened errors tr d inv hand bar cover size none_
  have ending {n tr d left errors'} {st : Job × Made → Job × Stage} (bound : n ≤ if jobs.length ≤ fewFiles then jobs.length else (drives jobs).length)
      (name : ∀ x, (st x).1 = x.1) (no : ∀ j o, st (j, .no o) = (j, .over o)) (kind : ∀ x ∈ left, ∀ r, x.2 = .yes r → st x = (x.1, .lost) ∧
        (errorFor x.1.home.drive errors').isSome = true ∨ errorFor x.1.home.drive errors' = none ∧ ∃ wt, st x = (x.1, .held r wt true))
      (all : left.reverse.map (·.1) = jobs) (inv : Inv w origin (left.map st) opened n tr d) (hand : d.hand = none) :
      Reaches (fun steps result last => ∃ outs, result = outs.map (·.2) ∧ Kept.All w origin steps outs last) w tr d
        (finishAll errors' left [] fun out => closeAll opened (.done out)) :=
    finishAll_ok (outs := []) dis name no left kind (by simpa using all) (by simpa [ended] using inv) hand fun outs tr d all inv hand =>
      closeAll_ok opened (fun _ h => h) inv hand fun tr d inv hand => by
        refine ⟨outs, rfl, all, ⟨n, ?_, bound⟩, ?_⟩
        · simpa [Prog.play] using inv.later tr.length
        · simpa [Prog.play, (w.law tr.length d).hand] using hand
  have held : ∀ j ∈ jobs, errorFor j.home.drive errors = none → (j.home.drive ∈ opened ↔ decide (jobs.length ≤ fewFiles) = false) := fun j mem e => by
    by_cases few : jobs.length ≤ fewFiles
    · simp [none_ (by simp [few]), few]
    · have : j.home.drive ∈ drives jobs := by simp only [drives, List.mem_eraseDups]; exact List.mem_map.2 ⟨j, mem, rfl⟩
      simpa [few, e] using cover j.home.drive (by simpa [few] using this)
  refine makeAll_ok (made := []) dis rfl held jobs rfl (by simpa using inv) hand bar (by simp) fun made tr d all inv hand yes => ?_
  by_cases few : jobs.length ≤ fewFiles
  · obtain rfl := none_ (by simp [few])
    simp only [few, decide_true, ite_true, Nat.zero_add] at inv
    refine ending (by simp [few]) (fun _ => rfl) (fun _ _ => rfl) (fun x _ r hr => .inr ⟨rfl, false, by simp [staged, hr, madeStage]⟩) all inv hand
  · simp only [few, decide_false, ite_false, Bool.false_eq_true, Nat.zero_add] at inv size
    have same : made.map (staged false) = made.map (flushed [] []) := List.map_congr_left fun x _ => by
      obtain ⟨x, m⟩ := x
      cases m <;> rfl
    refine flushAll_ok (done := []) few opened (same ▸ inv) hand (fun _ h => h) fun done errors' tr d inv hand cover => ?_
    refine ending (by simpa [few] using size) (fun _ => rfl) (fun _ _ => rfl) (fun x hx r hr => ?_) all inv hand
    cases e : errorFor x.1.home.drive errors' with
    | some v => exact .inl ⟨by simp [flushed, hr, e], rfl⟩
    | none =>
      have mem : x.1 ∈ jobs := all ▸ List.mem_map.2 ⟨x, by simpa using hx, rfl⟩
      have := cover _ (.inl ((held x.1 mem (yes x hx r hr)).2 (by simp [few])))
      exact .inr ⟨rfl, true, by simp [flushed, hr, e, this]⟩

theorem saveWith_keeps (dis : Distinct jobs) : Keeps jobs (saveWith (jobs.length ≤ fewFiles) jobs) := by
  have all (w : World jobs) d (s : Start d) := saveWith_ok (w := w) dis s
  simp only [Reaches, List.nil_append, List.length_nil] at all
  have pairs {w : World jobs} {d steps result last} {outs : List (Job × Outcome)} (r : result = outs.map (·.2)) (a : Kept.All w d steps outs last) :
      jobs.zip result = outs := by
    rw [r, ← a.names, List.zip_map']; simp
  have each {w : World jobs} {d steps last x} {outs : List (Job × Outcome)} (a : Kept.All w d steps outs last) (hx : x ∈ outs) : At w d x.1 steps last (.over x.2) := by
    obtain ⟨n, inv, _⟩ := a.inv
    exact (inv.rest _ (List.mem_map.2 ⟨x, hx, rfl⟩)).2
  constructor
  · intro w d s x hx n a b
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    obtain ⟨xs, ys, e⟩ := List.append_of_mem hx
    exact (inv.proper xs x ys e).untouched n a b
  · intro w d s xs x ys e
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    exact (inv.proper xs x ys e).checked
  · intro w d s
    obtain ⟨_, r, k⟩ := all w d s
    rw [r, List.length_map, ← List.length_map (f := (·.1)), k.names]
  · intro w d s x hx
    obtain ⟨_, r, k⟩ := all w d s
    have at_ := each k (pairs r k ▸ hx)
    obtain ⟨x, o⟩ := x
    match o, at_ with
    | .saved, at_ => simpa using at_.1
    | .failed .., at_ => simpa using at_.1
  · intro w d s x hx t ht lost e
    obtain ⟨_, r, k⟩ := all w d s
    exact (e ▸ each k (pairs r k ▸ hx) : At w d x.1 _ _ (.over .saved)).2.1 t ht lost
  · intro w d s
    obtain ⟨_, r, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    refine ⟨k.hand, fun v => by simpa using inv.watch v, fun x hx => ?_⟩
    have at_ := each k (pairs r k ▸ hx)
    obtain ⟨x, o⟩ := x
    match o, at_ with
    | .saved, at_ => simpa [Outcome.tempLeft] using at_.2.2.1.trans at_.2.2.2.symm
    | .failed _ left, at_ => exact at_.2.2
  · intro w d s x hx f
    obtain ⟨_, r, k⟩ := all w d s
    have at_ := each k (pairs r k ▸ hx)
    obtain ⟨x, o⟩ := x
    match o, at_ with
    | .saved, _ => rfl
    | .failed .., at_ => exact absurd f at_.2.1
  · intro w d s
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, le⟩ := k.inv
    exact Nat.le_trans inv.count le
  · intro w d s xs x ys e
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    exact (inv.proper xs x ys e).hidden
  · intro w d s x hx
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    obtain ⟨xs, ys, e⟩ := List.append_of_mem hx
    exact (inv.proper xs x ys e).alwaysNew
  · intro w d s x hx
    obtain ⟨_, _, k⟩ := all w d s
    obtain ⟨_, inv, _⟩ := k.inv
    obtain ⟨xs, ys, e⟩ := List.append_of_mem hx
    exact (inv.proper xs x ys e).rightFlush
end

def saver : Saver := fun jobs => match apart jobs with
  | .isTrue dis => ⟨saveWith (jobs.length ≤ fewFiles) jobs, fun _ => saveWith_keeps dis, fun no => absurd dis no⟩
  | .isFalse no => ⟨.done (jobs.map fun _ => .failed .clash false), fun dis => absurd dis no, fun _ => rfl⟩

end Cleanker.Save
