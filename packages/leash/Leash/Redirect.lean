import Leash.FileRules

namespace Leash.FileRules

abbrev Ask := { o : Open // o.mode = readWriteForAll }

abbrev Text := { b : ByteArray // 0 < b.size }

abbrev Took (b : Text) := { n : Nat // 0 < n ∧ n ≤ b.1.size }

class Opener (m : Type → Type) (ε τ : Type) where
  look : String → m Kind
  opens : τ → Ask → m (Except ε Unit)
  again : τ → Which → m Kind
  join : Stream → Stream → m (Except ε Unit)
  why : τ → Redir → Option String → ε

abbrev Writer (m : Type → Type) (ε : Type) := Stream → (b : Text) → m (Except ε (Took b))

def modeFor (o : Open) : Option IO.FS.Mode :=
  if o.create then some (if o.mustBeNew then .writeNew else if o.empty then .write else .append) else none

inductive Item (ε τ : Type) where
  | step (s : Step) (to : τ)
  | settled (r : Except ε Unit)

section
variable {m : Type → Type} [Monad m] {ε τ σ α β : Type}

@[specialize k] def openOne (k : Opener m ε τ) (keep : Bool) (r : Redir) (to : τ) : m (Except ε Unit) :=
  match r.words with
  | [p] =>
    if guarded keep r then do
      match ← k.look p with
      | .regular => pure (.error (k.why to r (some p)))
      | .missing => k.opens to ⟨onlyNew r p, rfl⟩
      | .other =>
        match ← k.opens to ⟨asItIs r p, rfl⟩ with
        | .error e => pure (.error e)
        | .ok () =>
          match ← k.again to r.which with
          | .regular => pure (.error (k.why to r (some p)))
          | _ => pure (.ok ())
    else k.opens to ⟨normal r p, rfl⟩
  | _ => pure (.error (k.why to r none))

@[specialize k ready] def openAll (k : Opener m ε τ) (keep : Bool) (ready : σ → α → m (σ × Item ε τ)) (s : σ) : List α → m (σ × Except ε Unit)
  | [] => pure (s, .ok ())
  | a :: as => do
    let (s, item) ← ready s a
    let r ← match item with
      | .step (.file r) to => openOne k keep r to
      | .step (.join from_ to) _ => k.join from_ to
      | .settled r => pure r
    match r with
    | .error e => pure (s, .error e)
    | .ok () => openAll k keep ready s as

@[specialize] def writeAll (write : Writer m ε) (s : Stream) (left : ByteArray) : m (Except ε Unit) :=
  if h : 0 < left.size then do
    match ← write s ⟨left, h⟩ with
    | .error e => pure (.error e)
    | .ok n => if n.1 = left.size then pure (.ok ()) else writeAll write s (left.extract n.1 left.size)
  else pure (.ok ())
termination_by left.size
decreasing_by have := n.2; simp only [ByteArray.size_extract]; omega

@[specialize] def sayAll (write : Writer m ε) : List (Stream × ε) → List (Stream × ByteArray) → m (List (Stream × ε))
  | broken, [] => pure broken
  | broken, (s, b) :: ps => do
    if broken.any (·.1 == s) then sayAll write broken ps
    else match ← writeAll write s b with
      | .ok () => sayAll write broken ps
      | .error e => sayAll write ((s, e) :: broken) ps

def failCode (name : String) : Int :=
  match name with
  | "command" | "complete" | "help" | "jobs" | "kill" | "popd" | "pushd" => 0
  | "env" => 125
  | "expr" => 3
  | "grep" | "ls" => 2
  | _ => 1

@[inline] def emit (write : Writer m ε) (name : String) (code : Int) (ps : List (Stream × ByteArray)) : m (Int × Option ε) := do
  match (← sayAll write [] ps).find? (·.1 == .out) with
  | some (_, e) => pure (if code = 0 then failCode name else code, some e)
  | none => pure (code, none)

@[inline] def run (status : β → Int) (excused : σ → ε → Bool) (opening : m (σ × Except ε Unit))
    (refuse : (s : σ) → (e : ε) → m { b : β // excused s e = false → status b = 1 }) (go : σ → m β) : m β := do
  let (s, r) ← opening
  match r with
  | .error e => return (← refuse s e).1
  | .ok () => go s
end

def others : List String := ["command", "complete", "help", "jobs", "kill", "popd", "pushd", "env", "expr", "grep", "ls"]

theorem failCode_one {name : String} (h : name ∉ others) : failCode name = 1 := by
  unfold failCode
  split <;> first | rfl | simp [others] at h

def Asks (o : Open) : Option IO.FS.Mode → Prop
  | some .write => o.create ∧ ¬o.mustBeNew ∧ o.empty ∧ ¬o.append
  | some .writeNew => o.create ∧ o.mustBeNew ∧ ¬o.empty ∧ ¬o.append
  | some .append => o.create ∧ ¬o.mustBeNew ∧ ¬o.empty ∧ o.append
  | some _ => False
  | none => ¬o.create ∧ ¬o.mustBeNew ∧ ¬o.empty ∧ ¬o.append

theorem modeFor_asks (r : Redir) (p : String) :
    Asks (normal r p) (modeFor (normal r p)) ∧ Asks (onlyNew r p) (modeFor (onlyNew r p)) ∧ Asks (asItIs r p) (modeFor (asItIs r p)) := by
  rcases r with ⟨_, _ | _ | _, _⟩ <;> simp [Asks, modeFor, normal, onlyNew, asItIs]

def answer {ε : Type} (e : ε) (ok : Bool) : Except ε Unit := if ok then .ok () else .error e

@[reducible] def opener {ε τ : Type} (w : World) (e : ε) : Opener (StateM (List Event)) ε τ where
  look p := fun l => (w.look l p, l ++ [.looked p (w.look l p)])
  opens _ o := fun l => (answer e (w.opens l o), l ++ [.opened o (w.opens l o)])
  again _ _ := fun l => (w.again l, l ++ [.lookedAgain (w.again l)])
  join s to := fun l => (answer e (w.joins l s to), l ++ [.joined s to (w.joins l s to)])
  why _ _ _ := e

def raw (b : ByteArray) : Bytes := b.data.toList

def writer {ε : Type} (w : World) (e : ε) : Writer (StateM (List Event)) ε := fun s b l =>
  (match h : w.write l s (raw b.1) with
    | none => .error e
    | some n => .ok ⟨n, w.some_but_not_too_many _ _ _ _ h⟩, l ++ [.wrote s (raw b.1) (w.write l s (raw b.1))])

theorem run_bind {σ α β : Type} (x : StateM σ α) (g : α → StateM σ β) (s : σ) : (x >>= g) s = g (x s).1 (x s).2 := rfl

theorem run_pure {σ α : Type} (a : α) (s : σ) : (pure a : StateM σ α) s = (a, s) := rfl

variable {ε τ σ α β : Type} {w : World} {e : ε}

theorem logged_look (p l) : (opener (τ := τ) w e).look p l = (w.look l p, l ++ [.looked p (w.look l p)]) := rfl

theorem logged_opens (to : τ) (o l) : (opener w e).opens to o l = (answer e (w.opens l o.1), l ++ [.opened o.1 (w.opens l o.1)]) := rfl

theorem logged_again (to : τ) (x l) : (opener w e).again to x l = (w.again l, l ++ [.lookedAgain (w.again l)]) := rfl

theorem logged_join (x y l) : (opener (τ := τ) w e).join x y l = (answer e (w.joins l x y), l ++ [.joined x y (w.joins l x y)]) := rfl

theorem logged_why (to : τ) (r x) : (opener w e).why to r x = e := rfl

theorem openOne_opens (keep r) (to : τ) (past) :
    ∃ es ok, (openOne (opener w e) keep r to past).2 = past ++ es ∧ w.Fits past es ∧ Opens keep r es ok ∧
      ((openOne (opener w e) keep r to past).1 = .ok () ↔ ok = true) := by
  have many : (∀ p, r.words ≠ [p]) → openOne (opener w e) keep r to = pure (.error e) := by
    intro h; unfold openOne; split
    · rename_i p hp; exact absurd hp (h p)
    · rfl
  rcases hp : r.words with _ | ⟨p, _ | ⟨q, t⟩⟩
  · exact ⟨[], false, by rw [many (by simp [hp])]; simp [run_pure], trivial, .notOneName (by simp [hp]), by rw [many (by simp [hp])]; simp [run_pure]⟩
  · rcases hg : guarded keep r with _ | _
    · refine ⟨[.opened (normal r p) (w.opens past (normal r p))], _, ?_, ⟨rfl, trivial⟩, .plain hp hg, ?_⟩ <;> simp only [openOne, hp, hg]
      · rfl
      · cases h : w.opens past (normal r p) <;> simp [logged_opens, answer, h]
    · rcases hl : w.look past p with _ | _ | _
      · refine ⟨[Event.looked p .missing, .opened (onlyNew r p) (w.opens (past ++ [Event.looked p .missing]) (onlyNew r p))], _, ?_,
          ⟨hl, rfl, trivial⟩, .missing hp hg, ?_⟩ <;> simp only [openOne, hp, hg, ite_true, run_bind, logged_look, logged_opens, logged_why, hl]
        · simp
        · cases h : w.opens (past ++ [Event.looked p .missing]) (onlyNew r p) <;> simp [answer]
      · refine ⟨[.looked p .regular], false, ?_, ⟨hl, trivial⟩, .regular hp hg, ?_⟩ <;>
          simp [openOne, hp, hg, run_bind, logged_look, logged_why, hl, run_pure]
      · rcases ho : w.opens (past ++ [.looked p .other]) (asItIs r p) with _ | _
        · refine ⟨[.looked p .other, .opened (asItIs r p) false], false, ?_, ⟨hl, ho, trivial⟩, .deviceFails hp hg, ?_⟩ <;>
            simp [openOne, hp, hg, run_bind, logged_look, logged_opens, logged_why, hl, ho, answer, run_pure]
        · have ha : ∀ saw, w.again (past ++ [Event.looked p .other] ++ [Event.opened (asItIs r p) true]) = saw →
              w.Fits past [.looked p .other, .opened (asItIs r p) true, .lookedAgain saw] := fun _ h => ⟨hl, ho, h, trivial⟩
          rcases h : w.again (past ++ [Event.looked p .other] ++ [Event.opened (asItIs r p) true]) with _ | _ | _ <;>
            refine ⟨_, _, ?_, ha _ h, .device hp hg rfl, ?_⟩ <;>
            simp only [openOne, hp, hg, ite_true, run_bind, logged_look, logged_opens, logged_again, logged_why, hl, ho, answer, h, run_pure] <;> simp
  · exact ⟨[], false, by rw [many (by simp [hp])]; simp [run_pure], trivial, .notOneName (by simp [hp]), by rw [many (by simp [hp])]; simp [run_pure]⟩

theorem openAll_opens {ready : σ → α → StateM (List Event) (σ × Item ε τ)} {g : σ → α → σ} {f : α → Step} {to : α → τ}
    (hr : ∀ s a, ready s a = pure (g s a, .step (f a) (to a))) (keep) : ∀ as s past,
    ∃ es ok, (openAll (opener w e) keep ready s as past).2 = past ++ es ∧ w.Fits past es ∧ OpensAll keep (as.map f) es ok ∧
      ((openAll (opener w e) keep ready s as past).1.2 = .ok () ↔ ok = true)
  | [], s, past => ⟨[], true, by simp [openAll, run_pure], trivial, .done, by simp [openAll, run_pure]⟩
  | a :: as, s, past => by
    have one : ∃ act : StateM (List Event) (Except ε Unit), (openAll (opener w e) keep ready s (a :: as) = act >>= fun r =>
        match r with | .error x => pure (g s a, .error x) | .ok () => openAll (opener w e) keep ready (g s a) as) ∧
        ∃ es ok, (act past).2 = past ++ es ∧ w.Fits past es ∧ Takes keep (f a) es ok ∧ ((act past).1 = .ok () ↔ ok = true) := by
      simp only [openAll, hr]
      cases f a with
      | file r =>
        obtain ⟨es, ok, h1, h2, h3, h4⟩ := openOne_opens (w := w) (e := e) keep r (to a) past
        exact ⟨_, rfl, es, ok, h1, h2, .file h3, h4⟩
      | join x y =>
        refine ⟨(opener (τ := τ) w e).join x y, rfl, [.joined x y (w.joins past x y)], _, rfl, ⟨rfl, trivial⟩, .join, ?_⟩
        cases h : w.joins past x y <;> simp [logged_join, answer, h]
    obtain ⟨act, ha, es, ok, h1, h2, h3, h4⟩ := one
    simp only [ha, run_bind, h1]
    rcases hx : (act past).1 with x | ⟨⟩
    · obtain rfl : ok = false := by simpa [hx] using h4
      exact ⟨es, false, rfl, h2, .fails h3, by simp [run_pure]⟩
    · obtain rfl := h4.mp hx
      obtain ⟨es', ok', g1, g2, g3, g4⟩ := openAll_opens hr keep as (g s a) (past ++ es)
      exact ⟨es ++ es', ok', by rw [g1, List.append_assoc], fits_append.mpr ⟨h2, g2⟩, .next h3 g3, g4⟩

theorem writeAll_writes (s) (left : ByteArray) (past) :
    ∃ es ok, (writeAll (writer w e) s left past).2 = past ++ es ∧ w.Fits past es ∧ Writes s (raw left) es ok ∧
      (writeAll (writer w e) s left past).1 = answer e ok := by
  have size : (raw left).length = left.size := rfl
  rw [writeAll]
  split
  · rename_i h
    simp only [run_bind]
    rcases hw : w.write past s (raw left) with _ | n
    · refine ⟨[.wrote s (raw left) none], false, ?_, ⟨hw, trivial⟩, .fails (by intro h'; simp [h'] at size; omega), ?_⟩ <;>
        (simp only [writer]; split <;> simp_all [run_pure, answer])
    · have hn := w.some_but_not_too_many _ _ _ _ hw
      have hd : raw (left.extract n left.size) = (raw left).drop n := by
        rw [raw, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.take_of_length_le (by rw [List.length_drop]; exact Nat.le_refl _)]; rfl
      by_cases hall : n = left.size
      · refine ⟨[.wrote s (raw left) (some n)], true, ?_, ⟨hw, trivial⟩, .part hn.1 hn.2 ?_, ?_⟩
        · simp only [writer]; split <;> simp_all [run_pure]
        · rw [List.drop_of_length_le (by omega)]; exact .done
        · simp only [writer]; split <;> simp_all [run_pure, answer]
      · obtain ⟨es, ok, g1, g2, g3, g4⟩ := writeAll_writes s (left.extract n left.size) (past ++ [.wrote s (raw left) (some n)])
        refine ⟨.wrote s (raw left) (some n) :: es, ok, ?_, ⟨hw, g2⟩, .part hn.1 hn.2 (hd ▸ g3), ?_⟩ <;>
          (simp only [writer]; split <;> simp_all)
  · exact ⟨[], true, by simp [run_pure], trivial, by rw [List.length_eq_zero_iff.mp (by omega : (raw left).length = 0)]; exact .done, rfl⟩
termination_by left.size
decreasing_by simp only [ByteArray.size_extract]; omega

def plain (ps : List (Stream × ByteArray)) : Pieces := ps.map fun p => (p.1, raw p.2)

theorem sayAll_says : ∀ ps (broken : List (Stream × ε)) past,
    ∃ es, (sayAll (writer w e) broken ps past).2 = past ++ es ∧ w.Fits past es ∧
      Says (broken.map (·.1)) (plain ps) es ((sayAll (writer w e) broken ps past).1.map (·.1))
  | [], broken, past => ⟨[], by simp [sayAll, run_pure], trivial, .done⟩
  | (s, b) :: ps, broken, past => by
    unfold sayAll
    split
    · rename_i hs
      obtain ⟨es, h1, h2, h3⟩ := sayAll_says ps broken past
      exact ⟨es, h1, h2, .skip (by simpa using hs) h3⟩
    · rename_i hs
      obtain ⟨es, ok, h1, h2, h3, h4⟩ := writeAll_writes (w := w) (e := e) s b past
      simp only [run_bind, h1, h4]
      cases ok with
      | true =>
        obtain ⟨es', g1, g2, g3⟩ := sayAll_says ps broken (past ++ es)
        exact ⟨es ++ es', by simp only [answer, ite_true]; rw [g1, List.append_assoc], fits_append.mpr ⟨h2, g2⟩, .next (by simpa using hs) h3 g3⟩
      | false =>
        obtain ⟨es', g1, g2, g3⟩ := sayAll_says ps ((s, e) :: broken) (past ++ es)
        exact ⟨es ++ es', by simp only [answer]; rw [← List.append_assoc]; exact g1, fits_append.mpr ⟨h2, g2⟩, .next (by simpa using hs) h3 g3⟩

theorem emit_runs {name} (hn : name ∉ others) (code : Nat) (ps past) :
    ∃ es status, (emit (writer w e) name code ps past).2 = past ++ es ∧ w.Fits past es ∧
      Runs (.builtin (plain ps) code) (.started :: es) status ∧ (emit (writer w e) name code ps past).1.1 = Int.ofNat status := by
  obtain ⟨es, h1, h2, h3⟩ := sayAll_says (w := w) (e := e) ps [] past
  rcases hx : (sayAll (writer w e) [] ps past).1.find? (·.1 == .out) with _ | ⟨_, x⟩
  · have : Stream.out ∉ (sayAll (writer w e) [] ps past).1.map (·.1) := by
      intro h; obtain ⟨y, hy, hy'⟩ := List.mem_map.mp h
      exact absurd (List.find?_eq_none.mp hx y hy) (by simp [hy'])
    exact ⟨es, _, by simp [emit, run_bind, hx, run_pure, h1], h2, .builtin h3, by simp [emit, run_bind, hx, run_pure, this]⟩
  · have : Stream.out ∈ (sayAll (writer w e) [] ps past).1.map (·.1) :=
      List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hx, by simpa using List.find?_some hx⟩
    refine ⟨es, _, by simp [emit, run_bind, hx, run_pure, h1], h2, .builtin h3, ?_⟩
    by_cases hc : code = 0 <;> simp [emit, run_bind, hx, run_pure, this, hc, failCode_one hn]

theorem run_allowed {status : β → Int} {excused : σ → ε → Bool} {refuse} {go : σ → StateM (List Event) β}
    {ready : σ → α → StateM (List Event) (σ × Item ε τ)} {g : σ → α → σ} {f : α → Step} {to : α → τ} {cmd : Cmd}
    (hr : ∀ s a, ready s a = pure (g s a, .step (f a) (to a))) (hx : ∀ s e, excused s e = false)
    (hq : ∀ s e past, (refuse s e past).2 = past)
    (hg : ∀ s past, ∃ es st, (go s past).2 = past ++ es ∧ w.Fits past es ∧ Runs cmd es st ∧ status (go s past).1 = Int.ofNat st)
    (keep as s) : ∃ es st, (run status excused (openAll (opener w e) keep ready s as) refuse go []).2 = es ∧ w.Fits [] es ∧
      Allowed keep (as.map f) cmd es st ∧ status (run status excused (openAll (opener w e) keep ready s as) refuse go []).1 = Int.ofNat st := by
  obtain ⟨es, ok, h1, h2, h3, h4⟩ := openAll_opens (w := w) (e := e) hr keep as s []
  simp only [List.nil_append] at h1
  unfold run
  simp only [run_bind, h1]
  rcases hx' : (openAll (opener w e) keep ready s as []).1.2 with x | ⟨⟩
  · obtain rfl : ok = false := by simpa [hx'] using h4
    exact ⟨es, 1, by simp only [run_bind, run_pure, hq], h2, .refused h3, (refuse _ x _).1.2 (hx _ x)⟩
  · obtain rfl := h4.mp hx'
    obtain ⟨es', st, g1, g2, g3, g4⟩ := hg (openAll (opener w e) keep ready s as []).1.1 es
    exact ⟨es ++ es', st, g1, fits_append.mpr ⟨h2, by simpa using g2⟩, .ran h3 g3, g4⟩

def started : StateM (List Event) Unit := fun l => ((), l ++ [.started])

def does (w : World) : Cmd → StateM (List Event) Int
  | .builtin ps code => do started; return (← emit (writer w ()) "echo" code (ps.map fun p => (p.1, ⟨p.2.toArray⟩))).1
  | .program code | .group code => do started; pure code
  | .nothing code => pure code

theorem does_runs (cmd past) : ∃ es st, (does w cmd past).2 = past ++ es ∧ w.Fits past es ∧ Runs cmd es st ∧ (does w cmd past).1 = Int.ofNat st := by
  cases cmd with
  | builtin ps code =>
    obtain ⟨es, st, h1, h2, h3, h4⟩ := emit_runs (w := w) (e := ()) (name := "echo") (by decide) code (ps.map fun p => (p.1, ⟨p.2.toArray⟩)) (past ++ [.started])
    have : plain (ps.map fun p => (p.1, ⟨p.2.toArray⟩)) = ps := by simp [plain, raw, Function.comp_def]
    exact ⟨.started :: es, st, h1.trans (by simp), ⟨trivial, h2⟩, this ▸ h3, h4⟩
  | program code => exact ⟨[.started], code, rfl, ⟨trivial, trivial⟩, .program, rfl⟩
  | group code => exact ⟨[.started], code, rfl, ⟨trivial, trivial⟩, .group, rfl⟩
  | nothing code => exact ⟨[], code, by simp [does, run_pure], trivial, .nothing, rfl⟩

theorem exactly_one (w : World) (keep rs cmd) :
    ∃ es status, (w.Fits [] es ∧ Allowed keep rs cmd es status) ∧
      ∀ es' status', w.Fits [] es' → Allowed keep rs cmd es' status' → es' = es ∧ status' = status := by
  obtain ⟨es, st, _, h1, h2, _⟩ := run_allowed (w := w) (e := ()) (status := id) (excused := fun _ _ => false) (refuse := fun _ _ => pure ⟨1, fun _ => rfl⟩)
    (ready := fun s a => pure (s, .step a ())) (g := fun s _ => s) (f := id) (go := fun _ => does w cmd)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => does_runs cmd) keep rs ()
  rw [List.map_id] at h2
  exact ⟨es, st, ⟨h1, h2⟩, fun _ _ f h => one_outcome h f h2 h1⟩

end Leash.FileRules
