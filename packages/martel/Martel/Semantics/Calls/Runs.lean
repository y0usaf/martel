import Martel.Semantics.Calls.Words

namespace Martel.Semantics

open Martel.Ir

namespace System

variable {S : Type} (sys : System S) (ok : Choice → Prop)

def EndsIn (allowed : Outcome → Prop) : Nat → Reached S → Prop
  | _, .halt outcome => allowed outcome
  | _, .impossible => True
  | _, .wait .. => False
  | 0, .next _ => False
  | n + 1, .next s => ∀ c, ok c → EndsIn allowed n (sys.step c s)

def follow (c : Choice) : Nat → Reached S → Option Outcome
  | _, .halt outcome => some outcome
  | n + 1, .next s => follow c n (sys.step c s)
  | _, _ => none

variable {sys ok}

theorem steps_endsIn {allowed : Outcome → Prop} {s t : S} {events last : List Event} {outcome : Outcome}
    (steps : sys.Steps ok s events t) (halts : sys.Halts ok t last outcome) :
    ∀ n, sys.EndsIn ok allowed n (.next s) → events ++ last = [] ∧ allowed outcome := by
  induction steps with
  | refl =>
    intro n h
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases halts with
      | @silent c _ _ fair e =>
        have h := h c fair
        rw [e] at h
        cases n <;> exact ⟨rfl, h⟩
      | @event c _ _ _ _ _ _ fair _ e _ =>
        have h := h c fair
        rw [e] at h
        cases n <;> exact h.elim
  | cons first _ ih =>
    intro n h
    cases n with
    | zero => exact h.elim
    | succ n =>
      cases first with
      | @silent c _ _ fair e =>
        have h := h c fair
        rw [e] at h
        exact ih halts n h
      | @event c _ _ _ _ _ _ fair _ e _ =>
        have h := h c fair
        rw [e] at h
        cases n <;> exact h.elim

theorem runs_not_endsIn {allowed : Outcome → Prop} (n : Nat) : ∀ (s : Nat → S) (events : Nat → Option Event),
    (∀ i, sys.Step ok (s i) (events i) (s (i + 1))) → ¬ sys.EndsIn ok allowed n (.next (s 0)) := by
  induction n with
  | zero => exact fun _ _ _ h => h
  | succ n ih =>
    intro s events steps h
    have first := steps 0
    generalize events 0 = event at first
    cases first with
    | @silent c _ _ fair e =>
      have h := h c fair
      rw [e] at h
      exact ih (fun i => s (i + 1)) (fun i => events (i + 1)) (fun i => steps (i + 1)) h
    | @event c _ _ _ _ _ _ fair _ e _ =>
      have h := h c fair
      rw [e] at h
      cases n <;> exact h.elim

theorem behaves_endsIn {allowed : Outcome → Prop} {n : Nat} (ends : ∀ c, ok c → sys.EndsIn ok allowed n (sys.start c))
    {b : Behaviour} (h : sys.Behaves ok b) : ∃ outcome, b = .stops [] outcome ∧ allowed outcome := by
  cases h with
  | @fails c outcome fair e =>
    have h := ends c fair
    rw [e] at h
    cases n <;> exact ⟨outcome, rfl, h⟩
  | @stops c _ _ _ _ outcome fair e steps halts =>
    have h := ends c fair
    rw [e] at h
    have ⟨silent, allowed⟩ := steps_endsIn steps halts n h
    exact ⟨outcome, by rw [silent], allowed⟩
  | @runs c s events fair e steps =>
    have h := ends c fair
    rw [e] at h
    exact (runs_not_endsIn n s events steps h).elim

theorem follow_halts {c : Choice} (fair : ok c) {outcome : Outcome} : ∀ (n : Nat) (s : S),
    sys.follow c n (.next s) = some outcome → ∃ t, sys.Steps ok s [] t ∧ sys.Halts ok t [] outcome := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    have h : sys.follow c n (sys.step c s) = some outcome := h
    cases e : sys.step c s with
    | next t =>
      rw [e] at h
      have ⟨u, steps, halts⟩ := ih t h
      exact ⟨u, .cons (.silent fair e) steps, halts⟩
    | halt last =>
      rw [e] at h
      have same : last = outcome := by cases n <;> exact Option.some.inj h
      exact ⟨s, .refl, .silent fair (same ▸ e)⟩
    | wait _ _ => rw [e] at h; cases n <;> cases h
    | impossible => rw [e] at h; cases n <;> cases h

theorem follow_behaves {c : Choice} (fair : ok c) {outcome : Outcome} (n : Nat)
    (h : sys.follow c n (sys.start c) = some outcome) : sys.Behaves ok (.stops [] outcome) := by
  cases e : sys.start c with
  | next s =>
    rw [e] at h
    have ⟨_, steps, halts⟩ := follow_halts fair n s h
    exact .stops (events := []) (last := []) fair e steps halts
  | halt last =>
    rw [e] at h
    have same : last = outcome := by cases n <;> exact Option.some.inj h
    exact .fails fair (same ▸ e)
  | wait _ _ => rw [e] at h; cases n <;> cases h
  | impossible => rw [e] at h; cases n <;> cases h

end System

def Reached.map {S T : Type} (f : S → T) : Reached S → Reached T
  | .next s => .next (f s)
  | .wait request s => .wait request (f s)
  | .halt outcome => .halt outcome
  | .impossible => .impossible

def Frame.flat (frame : Frame Virtual) : Frame Virtual := { frame with stackBase := 0, stackTop := 0 }

def State.flat (s : State Virtual) : State Virtual := ⟨s.memory, ⟨s.thread.current.flat, s.thread.callers.map Frame.flat⟩⟩

def quietChoice : Choice :=
  { junk := { gpr := .replicate 16 0, vec := .replicate 32 default, mask := .replicate 8 0, slot := fun _ => 0 }
    stack := fun _ _ => none, stale := fun _ => 0 }

def Program.flat (p : Program) : Bool :=
  p.funcs.all fun func => func.stackBytes == 0 && func.insts.all fun
    | .stackAddr .. => false
    | _ => true

section
variable (p : Program)

def flatEnter (m : Memory) (callee : FnId) (callers : List (Frame Virtual)) (args : Array Word) : Reached (State Virtual) :=
  if callee.toNat < p.funcs.size then
    if args.size < (p.func callee).params.size then .halt (.stuck .badOperand) else
    match Virtual.enter (p.func callee) args with
    | .ok regs => .next ⟨m, ⟨⟨callee, 0, 0, 0, regs⟩, callers⟩⟩
    | .error e => .halt (.stuck e)
  else .halt (.stuck .badFunction)

def flatStep (s : State Virtual) : Reached (State Virtual) :=
  let ⟨m, ⟨⟨f, pc, _, _, regs⟩, callers⟩⟩ := s
  let func := p.func f
  if h : pc < func.insts.size then
    let inst := func.insts[pc]
    match eval p m 0 func.callArgs regs.read inst with
    | .ok (.enter callee args) =>
      if lockedCountFull p m inst args then .halt (.stuck .badOperand) else flatEnter p m callee (⟨f, pc, 0, 0, regs⟩ :: callers) args
    | .ok (.tail callee args) => flatEnter p m callee callers args
    | .ok action => (perform p (virtualFiles p) quietChoice m f inst pc 0 0 regs callers action).reached
    | .error e => .halt (.stuck e)
  else .halt (.stuck .endOfFunction)

def flatRun : Nat → Reached (State Virtual) → Option Outcome
  | _, .halt outcome => some outcome
  | n + 1, .next s => flatRun n (flatStep p s)
  | _, _ => none

variable {p}

theorem flat_size (flat : p.flat = true) (f : FnId) : p.stackSize f = 0 := by
  unfold Program.stackSize Program.func arrGetD
  split
  next h =>
    have all := (Array.all_eq_true.mp flat) f.toNat h
    simp only [Bool.and_eq_true, beq_iff_eq] at all
    rw [all.1]; rfl
  · rfl

theorem flat_eval (flat : p.flat = true) (m : Memory) (base : Nat) (read : ReadReg) (f : FnId) (pc : Nat)
    (h : pc < (p.func f).insts.size) (args : CallArgs) :
    eval p m base args read (p.func f).insts[pc] = eval p m 0 args read (p.func f).insts[pc] := by
  have no : ∀ d off, (p.func f).insts[pc] ≠ .stackAddr d off := by
    intro d off e
    unfold Program.func arrGetD at h e
    split at h
    next inside =>
      have all := (Array.all_eq_true.mp flat) f.toNat inside
      simp only [Bool.and_eq_true] at all
      have one := (Array.all_eq_true.mp all.2) pc h
      simp only [inside, ↓reduceDIte] at e
      rw [e] at one
      cases one
    · exact absurd h (Nat.not_lt_zero _)
  generalize (p.func f).insts[pc] = inst at no
  cases inst with
  | stackAddr d off => exact absurd rfl (no d off)
  | ret value => cases value <;> rfl
  | _ => rfl

theorem flat_perform (c : Choice) (m : Memory) (f : FnId) (inst : Inst) (pc base top : Nat)
    (regs : Virtual) (callers : List (Frame Virtual)) (action : Action)
    (noEnter : ∀ g args, action ≠ .enter g args) (noTail : ∀ g args, action ≠ .tail g args) :
    (perform p (virtualFiles p) c m f inst pc base top regs callers action).reached.map State.flat =
      (perform p (virtualFiles p) quietChoice m f inst pc 0 0 regs (callers.map Frame.flat) action).reached := by
  cases action with
  | enter g args => exact absurd rfl (noEnter g args)
  | tail g args => exact absurd rfl (noTail g args)
  | leave value =>
    cases callers with
    | nil => rfl
    | cons g rest =>
      simp only [perform, leaveFrame, List.map_cons, Frame.flat, virtualFiles]
      split
      · split <;> rfl
      · rfl
  | goto target =>
    simp only [perform]
    split
    · split <;> rfl
    · rfl
  | write dst value =>
    simp only [perform, virtualFiles]
    split <;> rfl
  | store a n w =>
    simp only [perform, virtualFiles]
    split <;> rfl
  | exchangeAdd a w dst =>
    simp only [perform, virtualFiles]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | next => rfl
  | wait request => rfl
  | halt outcome => rfl

def Above (bound : Nat) (s : State Virtual) : Prop :=
  bound ≤ s.thread.current.stackBase ∧ bound ≤ s.thread.current.stackTop ∧
    ∀ frame ∈ s.thread.callers, bound ≤ frame.stackBase ∧ bound ≤ frame.stackTop

theorem Above.lower {a b : Nat} {s : State Virtual} (h : Above b s) (le : a ≤ b) : Above a s :=
  ⟨Nat.le_trans le h.1, Nat.le_trans le h.2.1, fun frame mem =>
    ⟨Nat.le_trans le (h.2.2 frame mem).1, Nat.le_trans le (h.2.2 frame mem).2⟩⟩

theorem perform_above {bound : Nat} (c : Choice) (m : Memory) (f : FnId) (inst : Inst) (pc base top : Nat)
    (regs : Virtual) (callers : List (Frame Virtual)) (action : Action)
    (noEnter : ∀ g args, action ≠ .enter g args) (noTail : ∀ g args, action ≠ .tail g args)
    (above : Above bound ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩) {t : State Virtual}
    (e : (perform p (virtualFiles p) c m f inst pc base top regs callers action).reached = .next t) : Above bound t := by
  cases action with
  | enter g args => exact absurd rfl (noEnter g args)
  | tail g args => exact absurd rfl (noTail g args)
  | leave value =>
    cases callers with
    | nil => cases e
    | cons g rest =>
      have below : ∀ frame ∈ rest, bound ≤ frame.stackBase ∧ bound ≤ frame.stackTop :=
        fun frame mem => above.2.2 frame (List.mem_cons_of_mem _ mem)
      have here := above.2.2 g List.mem_cons_self
      simp only [perform, leaveFrame] at e
      split at e
      · split at e <;> cases e
        exact ⟨here.1, here.2, below⟩
      · cases e; exact ⟨here.1, here.2, below⟩
  | goto target =>
    simp only [perform] at e
    split at e
    · split at e <;> cases e
      exact above
    · cases e
  | write dst value =>
    simp only [perform] at e
    split at e <;> cases e
    exact above
  | store a n w =>
    simp only [perform] at e
    split at e <;> cases e
    exact above
  | exchangeAdd a w dst =>
    simp only [perform] at e
    split at e
    · cases e
    · split at e
      · cases e
      · split at e <;> cases e
        exact above
  | next => cases e; exact above
  | wait request => cases e
  | halt outcome => cases e

def FlatFollows (bound : Nat) (r : Reached (State Virtual)) (flat : Reached (State Virtual)) : Prop :=
  r = .impossible ∨ (r.map State.flat = flat ∧ ∀ t, r = .next t → Above bound t)

theorem flat_enter {align : Nat} {l : Launch} {room bound : Nat} (flat : p.flat = true)
    (rooms : ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room) (enough : l.memory.stackLow ≤ bound)
    {c : Choice} (fair : FairStack p l c) (m : Memory) (callee : FnId) (top : Nat) (callers : List (Frame Virtual))
    (args : Array Word) (high : bound + room ≤ top)
    (above : ∀ frame ∈ callers, bound ≤ frame.stackBase ∧ bound ≤ frame.stackTop) :
    FlatFollows bound (enterAligned align p c m callee top callers args) (flatEnter p m callee (callers.map Frame.flat) args) := by
  unfold enterAligned flatEnter
  split
  next known =>
    have small := rooms callee known
    split
    · exact .inr ⟨rfl, fun _ e => by cases e⟩
    cases e : c.stack top callee with
    | none => have := fair.full top callee e; omega
    | some base =>
      have near := fair.near top callee base e
      dsimp only
      split
      · rw [flat_size flat]
        cases Virtual.enter (p.func callee) args with
        | error e => exact .inr ⟨rfl, fun _ e => by cases e⟩
        | ok regs =>
          refine .inr ⟨rfl, fun t e => ?_⟩
          cases e
          exact ⟨by show bound ≤ base; omega, by show bound ≤ top; omega, above⟩
      · exact .inl rfl
  · exact .inr ⟨rfl, fun _ e => by cases e⟩

theorem flat_step {align : Nat} {l : Launch} {room bound : Nat} (flat : p.flat = true)
    (rooms : ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room) (enough : l.memory.stackLow ≤ bound)
    {c : Choice} (fair : FairStack p l c) {s : State Virtual} (above : Above (bound + room) s) :
    FlatFollows bound (meaningStep align p c s) (flatStep p s.flat) := by
  obtain ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩ := s
  have lower := above.lower (Nat.le_add_right bound room)
  by_cases inside : pc < (p.func f).insts.size
  · have left : flatStep p (State.flat ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩) = _ := dite_eq_left inside
    have right : meaningStep align p c ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩ = _ := dite_eq_left inside
    rw [left, right]
    dsimp only
    rw [flat_eval flat m base _ f pc inside]
    cases eval p m 0 (p.func f).callArgs regs.read (p.func f).insts[pc] with
    | error e => exact .inr ⟨rfl, fun _ e => by cases e⟩
    | ok action =>
      have other (noEnter : ∀ g args, action ≠ .enter g args) (noTail : ∀ g args, action ≠ .tail g args) :
          FlatFollows bound (perform p (virtualFiles p) c m f (p.func f).insts[pc] pc base top regs callers action).reached
            (perform p (virtualFiles p) quietChoice m f (p.func f).insts[pc] pc 0 0 regs (callers.map Frame.flat) action).reached :=
        .inr ⟨flat_perform c m f _ pc base top regs callers action noEnter noTail, fun _ e =>
          perform_above c m f _ pc base top regs callers action noEnter noTail lower e⟩
      cases action with
      | enter g args =>
        dsimp only [State.flat, Frame.flat]
        split
        · exact .inr ⟨rfl, fun _ e => by cases e⟩
        refine flat_enter flat rooms enough fair m g base (⟨f, pc, base, top, regs⟩ :: callers) args above.1 ?_
        intro frame mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨lower.1, lower.2.1⟩
        · exact lower.2.2 frame mem
      | tail g args =>
        simp only [flat_size flat]
        exact flat_enter flat rooms enough fair m g top callers args above.2.1 lower.2.2
      | _ => exact other nofun nofun
  · have left : flatStep p (State.flat ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩) = _ := dite_eq_right inside
    have right : meaningStep align p c ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩ = _ := dite_eq_right inside
    rw [left, right]
    exact .inr ⟨rfl, fun _ e => by cases e⟩

theorem flat_follows {align : Nat} {l : Launch} {room : Nat} (flat : p.flat = true)
    (rooms : ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room) {outcome : Outcome} : ∀ (n : Nat) (r r' : Reached (State Virtual)),
    FlatFollows (l.memory.stackLow + n * room) r r' → flatRun p n r' = some outcome →
      (meaning align p l).EndsIn (FairStack p l) (· = outcome) n r := by
  intro n
  induction n with
  | zero =>
    intro r r' follows ends
    rcases follows with rfl | ⟨rfl, _⟩
    · trivial
    · cases r with
      | halt last => exact Option.some.inj ends
      | impossible => trivial
      | next _ => cases ends
      | wait _ _ => cases ends
  | succ n ih =>
    intro r r' follows ends
    rcases follows with rfl | ⟨rfl, above⟩
    · trivial
    · cases r with
      | halt last => exact Option.some.inj ends
      | impossible => trivial
      | wait _ _ => cases ends
      | next s =>
        intro c fair
        have high : Above (l.memory.stackLow + n * room + room) s := (above s rfl).lower (by rw [Nat.succ_mul]; omega)
        exact ih _ _ (flat_step flat rooms (Nat.le_add_right _ _) fair high) ends

theorem flat_behaves {align : Nat} {l : Launch} {room n : Nat} {outcome : Outcome} (flat : p.flat = true)
    (rooms : ∀ f : FnId, f.toNat < p.funcs.size → frameRoom p f ≤ room)
    (high : l.memory.stackLow + n * room + room ≤ l.stackTop)
    (ends : flatRun p n (flatEnter p l.memory l.main [] l.args) = some outcome) {b : Behaviour}
    (h : (meaning align p l).Behaves (FairStack p l) b) : b = .stops [] outcome := by
  have ⟨last, e, same⟩ := System.behaves_endsIn (allowed := (· = outcome)) (n := n) (fun c fair =>
    flat_follows flat rooms n _ _
      (flat_enter flat rooms (Nat.le_add_right _ _) fair l.memory l.main l.stackTop [] l.args high (by intro _ mem; cases mem))
      ends) h
  rw [e, same]

end

def Launch.wholePages (l : Launch) : Bool :=
  l.memory.regions.all fun r => r.pages.all fun page => page.size == 0 || page.size == pageBytes

def Launch.separateRegions (l : Launch) : Bool :=
  (List.range l.memory.regions.size).all fun i => (List.range i).all fun j =>
    let r := arrGetD l.memory.regions i default
    !(arrGetD l.memory.regions j default).overlaps r.base r.size

theorem Region.overlaps_comm (r s : Region) : r.overlaps s.base s.size = s.overlaps r.base r.size := by
  unfold Region.overlaps
  exact Bool.and_comm _ _

theorem wholePages_iff {l : Launch} :
    l.wholePages = true ↔ ∀ r ∈ l.memory.regions, ∀ page ∈ r.pages, page.size = 0 ∨ page.size = pageBytes := by
  simp only [Launch.wholePages, Array.all_eq_true_iff_forall_mem, Bool.or_eq_true, beq_iff_eq]

theorem separateRegions_iff {l : Launch} :
    l.separateRegions = true ↔ ∀ i j, ∀ hi : i < l.memory.regions.size, ∀ hj : j < l.memory.regions.size, i ≠ j →
      l.memory.regions[i].overlaps l.memory.regions[j].base l.memory.regions[j].size = false := by
  constructor
  · intro h
    have one : ∀ i j, ∀ hi : i < l.memory.regions.size, ∀ hj : j < l.memory.regions.size, j < i →
        l.memory.regions[j].overlaps l.memory.regions[i].base l.memory.regions[i].size = false := fun i j hi hj lt => by
      have := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)) j (List.mem_range.mpr lt)
      simpa [arrGetD, hi, hj] using this
    intro i j hi hj ne
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact one j i hj hi lt
    · exact (Region.overlaps_comm _ _).trans (one i j hi hj gt)
  · intro h
    refine List.all_eq_true.mpr fun i mi => List.all_eq_true.mpr fun j mj => ?_
    have hi := List.mem_range.mp mi
    have lt := List.mem_range.mp mj
    have hj := Nat.lt_trans lt hi
    simpa [arrGetD, hi, hj] using h j i hj hi (Nat.ne_of_lt lt)

theorem unpacked_size (rc : Option RtStubs) (target : FnId) (xs : Array Word) :
    (unpackCtorArgs rc target xs).size = packedArguments rc target xs.size := by
  unfold unpackCtorArgs packedArguments
  cases rc with
  | none => rfl
  | some stubs => dsimp only; split <;> rfl

end Martel.Semantics
