import Martel.Semantics.Calls.Refused

namespace Martel.Semantics

open Martel.Ir

theorem reaches_nothing (b : Behaviour) : b.Reaches [] := by
  cases b with
  | stops events outcome => exact ⟨[], ⟨events, rfl⟩, trivial⟩
  | runs events => exact ⟨[], ⟨0, rfl⟩, trivial⟩

def wideChoice : Choice := { exampleChoice with stack := fun top _ => some top }

theorem wideChoice_fair (p : Program) (l : Launch) : FairStack p l wideChoice where
  full _ _ e := by cases e
  near top _ base e := by cases e; exact Nat.le_add_right _ _

def UndefinedAtOnce (p : Program) : Prop :=
  ∀ l, GoodLaunch l → ∃ why, (meaning 8 p l).Behaves (FairStack p l) (.stops [] (.stuck why))

theorem UndefinedAtOnce.preserved {p : Program} (h : UndefinedAtOnce p) (supported : Supported p) : PreservedFor 8 martelCalls p :=
  ⟨_, rfl, fun main => ⟨placeWords, martelCalls_words_distinct supported.small rfl main⟩, fun _ l _ good b _ =>
    have ⟨why, means⟩ := h l good
    .inr ⟨[], why, means, reaches_nothing b⟩⟩

theorem too_few_arguments {align : Nat} {p : Program} {c : Choice} {m : Memory} {f : FnId} {top : Nat} {callers : List (Frame Virtual)}
    {args : Array Word} (few : args.size < (p.func f).params.size) :
    ∃ why, enterAligned align p c m f top callers args = .halt (.stuck why) := by
  unfold enterAligned
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

def mainWithSeven : Program := exampleProgram #[
  { params := paramList 7, retTy := .i64, vregClasses := .replicate 7 .gpr
    insts := #[.ret (some (⟨0⟩, .gpr))] }]

def calleeWithEight : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 4 .gpr
    callArgs := argList [0]
    insts := #[.call ⟨3⟩ .gpr 1 0 1, .ret (some (⟨3⟩, .gpr))] },
  { params := paramList 8, retTy := .i64, vregClasses := .replicate 8 .gpr
    insts := #[.ret (some (⟨0⟩, .gpr))] }]

def closureWithEight : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 5 .gpr
    callArgs := argList [0]
    insts := #[.leaFunc ⟨3⟩ 1, .indirectCall ⟨4⟩ .gpr ⟨3⟩ 0 1, .ret (some (⟨4⟩, .gpr))] },
  { params := paramList 8, retTy := .i64, vregClasses := .replicate 8 .gpr
    insts := #[.ret (some (⟨0⟩, .gpr))] }]

theorem mainWithSeven_supported : Supported mainWithSeven := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
theorem calleeWithEight_supported : Supported calleeWithEight := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
theorem closureWithEight_supported : Supported closureWithEight := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem unknown_function {align : Nat} {p : Program} {c : Choice} {m : Memory} {f : FnId} {top : Nat} {callers : List (Frame Virtual)}
    {args : Array Word} (unknown : ¬ f.toNat < p.funcs.size) :
    enterAligned align p c m f top callers args = .halt (.stuck .badFunction) := ite_eq_right unknown

theorem undefined_when_stuck_from {p : Program} {l : Launch} (n : Nat) (h : ∃ why,
    (meaning 8 p l).follow wideChoice n ((meaning 8 p l).start wideChoice) = some (.stuck why)) :
    ∃ why, (meaning 8 p l).Behaves (FairStack p l) (.stops [] (.stuck why)) :=
  have ⟨why, e⟩ := h
  ⟨why, System.follow_behaves (wideChoice_fair p l) n e⟩

theorem main_with_seven_undefined : UndefinedAtOnce mainWithSeven := by
  intro l good
  have few : ∃ why, enterAligned 8 mainWithSeven wideChoice l.memory l.main l.stackTop [] l.args = .halt (.stuck why) := by
    by_cases known : l.main.toNat < mainWithSeven.funcs.size
    · have zero : l.main = 0 := UInt32.toNat_inj.mp (Nat.lt_one_iff.mp known)
      rw [zero]
      exact too_few_arguments (Nat.lt_succ_of_le good.arguments)
    · exact ⟨_, unknown_function known⟩
  obtain ⟨why, e⟩ := few
  exact ⟨why, .fails (wideChoice_fair _ l) e⟩

theorem mainWithSeven_preserved : PreservedFor 8 martelCalls mainWithSeven :=
  main_with_seven_undefined.preserved mainWithSeven_supported

def StuckWithin {S : Type} (sys : System S) (c : Choice) (n : Nat) (r : Reached S) : Prop := ∃ why, sys.follow c n r = some (.stuck why)

theorem StuckWithin.halt {S : Type} {sys : System S} {c : Choice} {n : Nat} {r : Reached S} (h : ∃ why, r = .halt (.stuck why)) :
    StuckWithin sys c n r := by
  obtain ⟨why, rfl⟩ := h
  exact ⟨why, by cases n <;> rfl⟩

theorem enters_or_stuck {p : Program} {l : Launch} (good : GoodLaunch l) (f : FnId) (args : Array Word) (none' : p.stackSize f = 0) :
    (∃ why, enterAligned 8 p wideChoice l.memory f l.stackTop [] args = .halt (.stuck why)) ∨
      ∃ regs, enterAligned 8 p wideChoice l.memory f l.stackTop [] args = .next ⟨l.memory, ⟨⟨f, 0, l.stackTop, l.stackTop, regs⟩, []⟩⟩ := by
  unfold enterAligned
  split
  · split
    · exact .inl ⟨_, rfl⟩
    · dsimp only [wideChoice]
      have fits : (l.stackTop % 8 == 0 && decide (l.memory.stackLow ≤ l.stackTop) && decide (l.stackTop + p.stackSize f ≤ l.stackTop) &&
          decide (l.stackTop ≤ l.memory.stackHigh)) = true := by
        have := good.top
        simp only [none', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      rw [ite_eq_left fits]
      cases Virtual.enter (p.func f) args with
      | error e => exact .inl ⟨e, rfl⟩
      | ok regs => exact .inr ⟨regs, by simp only [none', Memory.openFrame]; rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem reads_one (read : ReadReg) (args : CallArgs) (start : Nat) :
    (∃ why, readArgs read args start 1 #[] = .error why) ∨ ∃ w, readArgs read args start 1 #[] = .ok #[w] := by
  unfold readArgs
  split
  · cases e : readWord read args[start].1 with
    | error why => exact .inl ⟨why, by simp only [bind, Except.bind]⟩
    | ok w => exact .inr ⟨w, by simp only [bind, Except.bind, readArgs]; rfl⟩
  · exact .inl ⟨_, rfl⟩

theorem call_with_one_undefined {p : Program} (noRc : p.rc = none) (wide : ∀ f : FnId, f.toNat < p.funcs.size → 1 < (p.func f).params.size)
    {c : Choice} {s : State Virtual} {d v : VReg} {cls : RegClass} {g : FnId} {start : UInt32}
    (inside : s.thread.current.pc < (p.func s.thread.current.func).insts.size)
    (here : (p.func s.thread.current.func).insts[s.thread.current.pc] = .call d cls g start 1 ∨
      (p.func s.thread.current.func).insts[s.thread.current.pc] = .indirectCall d cls v start 1) :
    ∃ why, meaningStep 8 p c s = .halt (.stuck why) := by
  obtain ⟨m, ⟨⟨f, pc, base, top, regs⟩, callers⟩⟩ := s
  dsimp only at inside here
  have stuck (callee : FnId) (w : Word) :
      ∃ why, enterAligned 8 p c m callee base (⟨f, pc, base, top, regs⟩ :: callers) #[w] = .halt (.stuck why) := by
    by_cases known : callee.toNat < p.funcs.size
    · exact too_few_arguments (wide callee known)
    · exact ⟨_, unknown_function known⟩
  unfold meaningStep
  dsimp only
  rw [dite_eq_left inside]
  rcases here with here | here <;> rw [here]
  · rcases reads_one regs.read (p.func f).callArgs start.toNat with ⟨why, e⟩ | ⟨w, e⟩
    · exact ⟨why, by simp only [eval, show (1 : UInt8).toNat = 1 from rfl, e, bind, Except.bind]⟩
    · obtain ⟨why, h⟩ := stuck g w
      exact ⟨why, by
        simp only [eval, show (1 : UInt8).toNat = 1 from rfl, e, bind, Except.bind, noRc, rcCallArgs, isRcCall, unpackCtorArgs, lockedCountFull, pure,
          Except.pure, Bool.false_eq_true, ↓reduceIte, h]⟩
  · cases target : readWord regs.read v with
    | error why => exact ⟨why, by simp only [eval, target, bind, Except.bind]⟩
    | ok a =>
      rcases reads_one regs.read (p.func f).callArgs start.toNat with ⟨why, e⟩ | ⟨w, e⟩
      · exact ⟨why, by simp only [eval, target, show (1 : UInt8).toNat = 1 from rfl, e, bind, Except.bind]⟩
      · cases found : p.functionAt a with
        | none => exact ⟨.badFunction, by
            simp only [eval, target, show (1 : UInt8).toNat = 1 from rfl, e, bind, Except.bind, found, throw, throwThe, MonadExceptOf.throw]⟩
        | some g =>
          obtain ⟨why, h⟩ := stuck g w
          exact ⟨why, by simp only [eval, target, show (1 : UInt8).toNat = 1 from rfl, e, bind, Except.bind, found, pure, Except.pure, h,
            lockedCountFull, noRc, Bool.false_eq_true, ↓reduceIte]⟩

theorem starts_in_main {p : Program} {n : Nat} (size : p.funcs.size = 2) (small : ∀ f, p.stackSize f = 0) (wide : 6 < (p.func 1).params.size)
    (body : ∀ l regs, StuckWithin (meaning 8 p l) wideChoice n (.next ⟨l.memory, ⟨⟨0, 0, l.stackTop, l.stackTop, regs⟩, []⟩⟩)) :
    UndefinedAtOnce p := by
  intro l good
  refine undefined_when_stuck_from n ?_
  show StuckWithin _ wideChoice n (enterAligned 8 p wideChoice l.memory l.main l.stackTop [] l.args)
  by_cases zero : l.main = 0
  · rw [zero]
    rcases enters_or_stuck good (p := p) 0 l.args (small 0) with stuck | ⟨regs, e⟩
    · exact .halt stuck
    · rw [e]
      exact body l regs
  · refine .halt ?_
    by_cases known : l.main.toNat < p.funcs.size
    · have one : l.main = 1 := UInt32.toNat_inj.mp (by
        have : l.main.toNat ≠ 0 := fun h => zero (UInt32.toNat_inj.mp h)
        show l.main.toNat = 1
        omega)
      rw [one]
      exact too_few_arguments (Nat.lt_of_le_of_lt good.arguments wide)
    · exact ⟨_, unknown_function known⟩

theorem both_functions {q : IrFunc → Prop} {f g : IrFunc} (hf : q f) (hg : q g) (n : FnId)
    (known : n.toNat < (exampleProgram #[f, g]).funcs.size) : q ((exampleProgram #[f, g]).func n) := by
  have few : n.toNat < 2 := known
  have cases_ : n = 0 ∨ n = 1 := by
    rcases (by omega : n.toNat = 0 ∨ n.toNat = 1) with h | h
    · exact .inl (UInt32.toNat_inj.mp h)
    · exact .inr (UInt32.toNat_inj.mp h)
  rcases cases_ with rfl | rfl
  · exact hf
  · exact hg

theorem calleeWithEight_wide (f : FnId) (known : f.toNat < calleeWithEight.funcs.size) : 1 < (calleeWithEight.func f).params.size :=
  both_functions (q := fun f => 1 < f.params.size) (f := calleeWithEight.func 0) (g := calleeWithEight.func 1) (by decide) (by decide) f known

theorem closureWithEight_wide (f : FnId) (known : f.toNat < closureWithEight.funcs.size) : 1 < (closureWithEight.func f).params.size :=
  both_functions (q := fun f => 1 < f.params.size) (f := closureWithEight.func 0) (g := closureWithEight.func 1) (by decide) (by decide) f known

theorem StuckWithin.step {p : Program} {l : Launch} {n : Nat} {s : State Virtual}
    (h : StuckWithin (meaning 8 p l) wideChoice n (meaningStep 8 p wideChoice s)) : StuckWithin (meaning 8 p l) wideChoice (n + 1) (.next s) := h

theorem callee_with_eight_undefined : UndefinedAtOnce calleeWithEight :=
  starts_in_main (n := 1) rfl (flat_size (by decide +kernel)) (by decide) fun l regs =>
    .step (.halt (call_with_one_undefined (s := ⟨l.memory, ⟨⟨0, 0, l.stackTop, l.stackTop, regs⟩, []⟩⟩) (v := ⟨0⟩) rfl calleeWithEight_wide
      (Nat.zero_lt_succ 1) (.inl rfl)))

theorem calleeWithEight_preserved : PreservedFor 8 martelCalls calleeWithEight :=
  callee_with_eight_undefined.preserved calleeWithEight_supported

theorem closureWithEight_first (c : Choice) (m : Memory) (base top : Nat) (regs : Virtual) :
    meaningStep 8 closureWithEight c ⟨m, ⟨⟨0, 0, base, top, regs⟩, []⟩⟩ =
      match Virtual.write (closureWithEight.func 0) regs ⟨3⟩ (some (.word (closureWithEight.functionAddress 1))) with
      | .ok regs => .next ⟨m, ⟨⟨0, 1, base, top, regs⟩, []⟩⟩
      | .error e => .halt (.stuck e) := by
  have value : eval closureWithEight m base (closureWithEight.func 0).callArgs regs.read (closureWithEight.func 0).insts[0] =
      .ok (.write ⟨3⟩ (.word (closureWithEight.functionAddress 1))) := rfl
  unfold meaningStep
  dsimp only
  rw [dite_eq_left (show 0 < (closureWithEight.func 0).insts.size from Nat.zero_lt_succ 2), value]
  simp only [perform, virtualFiles]
  cases Virtual.write (closureWithEight.func 0) regs ⟨3⟩ (some (.word (closureWithEight.functionAddress 1))) <;> rfl

theorem closure_with_eight_undefined : UndefinedAtOnce closureWithEight :=
  starts_in_main (n := 2) rfl (flat_size (by decide +kernel)) (by decide) fun l regs => .step (by
    rw [closureWithEight_first]
    split
    next regs _ =>
      exact .step (.halt (call_with_one_undefined (s := ⟨l.memory, ⟨⟨0, 1, l.stackTop, l.stackTop, regs⟩, []⟩⟩) (g := 0) rfl
        closureWithEight_wide (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) (.inr rfl)))
    · exact .halt ⟨_, rfl⟩)

theorem closureWithEight_preserved : PreservedFor 8 martelCalls closureWithEight :=
  closure_with_eight_undefined.preserved closureWithEight_supported

def argumentPage : ByteArray := ⟨.replicate 512 7⟩

def argumentsOnPartPage (page : ByteArray) : Launch where
  memory :=
    { regions := #[⟨65536, 41 * 4096, true, (Array.replicate 40 ByteArray.empty).push page⟩], stackLow := 65536, stackHigh := 65536 + 41 * 4096
      frames := [(65536 + 40 * 4096 + 256, 65536 + 41 * 4096)] }
  main := 0
  args := #[2, 65536 + 40 * 4096 + 256, 0]
  stackTop := 65536 + 40 * 4096 + 256

def firstArgument : Program := exampleProgram #[
  { params := paramList 3, retTy := .i64, vregClasses := .replicate 4 .gpr
    insts := #[.load ⟨3⟩ .i64 { base := ⟨1⟩ }, .ret (some (⟨3⟩, .gpr))] }]

theorem firstArgument_supported : Supported firstArgument := ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

theorem part_page_loses_argument : ¬ PreservedAt 8 firstArgument (assemble firstArgument (martelAllocations firstArgument) entryOps (siteOps none))
    placeWords (argumentsOnPartPage argumentPage) := by
  intro holds
  have means : ∀ b, (meaning 8 firstArgument (argumentsOnPartPage argumentPage)).Behaves (FairStack _ _) b → b = .stops [] (.returned (some 0x0707070707070707)) :=
    fun _ => flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel)
  rcases holds _ (System.follow_behaves (c := exampleChoice) (outcome := .returned (some 0)) trivial 200 (by decide +kernel)) with
    ⟨b, m, shows_⟩ | ⟨_, _, m, _⟩
  · cases means b m
    exact absurd (shows_exactly shows_) (by simp)
  · cases means _ m

theorem part_page_is_refused : ¬ GoodLaunch (argumentsOnPartPage argumentPage) := by
  intro good
  obtain ⟨i, inside, _, _, _, _, pages, _⟩ := good.stack
  cases Nat.lt_one_iff.mp inside
  exact absurd (pages argumentPage (Array.mem_push_self)) (by decide +kernel)

def withoutPages : Launch :=
  { exampleLaunch with memory := { exampleLaunch.memory with regions := #[⟨65536, 41 * 4096, true, #[]⟩] } }

def shiftedWords : ReturnWords where
  word place := placeWords.word place + 1
  place w := placeWords.place (w - 1)

theorem shiftedWords_distinct {code : Code} {main : FnId} (h : placeWords.Distinct code main) :
    shiftedWords.Distinct code main := fun block i op at_ returns => by
  show placeWords.place (placeWords.word _ + 1 - 1) = _
  rw [UInt64.add_sub_cancel]
  exact h block i op at_ returns

theorem lost_page_loses_return_address : ¬ PreservedAt 8 crossed (bentCode entryOps id crossed crossedAllocations) shiftedWords withoutPages := by
  intro holds
  have means : ∀ b, (meaning 8 crossed withoutPages).Behaves (FairStack _ _) b → b = .stops [] (.returned (some 88)) :=
    fun _ => flat_behaves (room := 2000) (n := 20) (by decide +kernel) (rooms (by decide +kernel)) (by decide) (by decide +kernel)
  rcases holds _ (System.follow_behaves (c := exampleChoice) (outcome := .stuck .badFunction) trivial 200 (by decide +kernel)) with
    ⟨b, m, shows_⟩ | ⟨_, _, m, _⟩
  · cases means b m
    exact absurd (shows_exactly shows_) (by simp)
  · cases means _ m

theorem lost_page_is_refused : ¬ GoodLaunch withoutPages := by
  intro good
  obtain ⟨i, inside, _, _, _, enough, _⟩ := good.stack
  cases Nat.lt_one_iff.mp inside
  exact absurd enough (by decide : ¬ 41 * 4096 ≤ 0 * pageBytes)

theorem foldl_grows {α : Type} {g : Nat → α → Nat} (grows : ∀ n x, n ≤ g n x) : ∀ (xs : List α) (n : Nat), n ≤ xs.foldl g n
  | [], n => Nat.le_refl n
  | x :: xs, n => Nat.le_trans (grows n x) (foldl_grows grows xs (g n x))

theorem foldl_reaches {α : Type} {g : Nat → α → Nat} (grows : ∀ n x, n ≤ g n x) {k : Nat} {x : α} (reaches : ∀ n, k ≤ g n x) :
    ∀ {xs : List α}, x ∈ xs → ∀ n, k ≤ xs.foldl g n
  | y :: xs, mem, n => by
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_trans (reaches n) (foldl_grows grows xs _)
    · exact foldl_reaches grows reaches mem (g n y)

theorem mostArguments_covers {p : Program} {func : IrFunc} {inst : Inst} {len : UInt8} (known : func ∈ p.funcs) (here : inst ∈ func.insts)
    (call : (∃ d c t s, inst = .call d c t s len) ∨ ∃ d c t s, inst = .indirectCall d c t s len) : len.toNat ≤ mostArguments p := by
  unfold mostArguments
  have grows : ∀ (n : Nat) (inst : Inst), n ≤ (match inst with
      | .call _ _ _ _ len | .indirectCall _ _ _ _ len => max n len.toNat
      | _ => n) := fun n inst => by split <;> omega
  rw [← Array.foldl_toList]
  refine foldl_reaches (fun n func => ?_) (fun n => ?_) (Array.mem_toList_iff.mpr known) 0
  · rw [← Array.foldl_toList]
    exact foldl_grows grows _ _
  · rw [← Array.foldl_toList]
    refine foldl_reaches grows (fun n => ?_) (Array.mem_toList_iff.mpr here) n
    rcases call with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact Nat.le_max_right _ _

theorem frameRoom_covers_calls {p : Program} {f : FnId} {inst : Inst} {len : UInt8} (known : f.toNat < p.funcs.size)
    (here : inst ∈ (p.func f).insts) (call : (∃ d c t s, inst = .call d c t s len) ∨ ∃ d c t s, inst = .indirectCall d c t s len) :
    outgoingBytes len.toNat + (p.func f).stackBytes.toNat + 128 * (p.func f).nVRegs + 400 ≤ frameRoom p f := by
  have same : p.func f = p.funcs[f.toNat] := dite_eq_left known
  have most := mostArguments_covers (p := p) (same ▸ Array.getElem_mem known) here call
  unfold frameRoom outgoingBytes
  omega

def kernelLaunch (pages : Nat) (rest : Array Region) (args : Array Word) (low top : Nat) (frames : List (Nat × Nat)) : Launch where
  memory := { regions := #[⟨low, pages * 4096, true, .replicate pages ByteArray.empty⟩] ++ rest, stackLow := low, stackHigh := low + pages * 4096, frames }
  main := 0
  args
  stackTop := top

theorem kernel_launch_good {pages low top : Nat} {rest : Array Region} {args : Array Word} {frames : List (Nat × Nat)}
    (few : args.size ≤ 6) (page : low % 4096 = 0) (positive : 0 < low) (aligned : top % 16 = 0) (above : low ≤ top)
    (below : top ≤ low + pages * 4096) (small : low + pages * 4096 < 2 ^ 64)
    (live : ∀ frame ∈ frames, top ≤ frame.1 ∧ frame.2 ≤ low + pages * 4096)
    (whole : ∀ r ∈ rest, ∀ page ∈ r.pages, page.size = 0 ∨ page.size = pageBytes)
    (apart : ∀ i j, ∀ hi : i < rest.size, ∀ hj : j < rest.size, i ≠ j → rest[i].overlaps rest[j].base rest[j].size = false)
    (elsewhere : ∀ r ∈ rest, r.overlaps low (pages * 4096) = false) : GoodLaunch (kernelLaunch pages rest args low top frames) where
  arguments := few
  low := ⟨page, positive⟩
  top := ⟨aligned, above, below, small⟩
  frames := live
  pages := by
    intro r mem page here
    simp only [kernelLaunch, Array.mem_append, List.mem_toArray, List.mem_singleton] at mem
    rcases mem with rfl | mem
    · exact .inl (by rw [(Array.mem_replicate.mp here).2]; rfl)
    · exact whole r mem page here
  separate := by
    intro i j hi hj ne
    simp only [kernelLaunch, List.size_toArray, List.length_singleton, Array.size_append] at hi hj
    have next : ∀ (r : Region) k, ∀ h : k + 1 < (#[r] ++ rest).size, (#[r] ++ rest)[k + 1] = rest[k]'(by simp at h; omega) := fun r k h => by
      rw [Array.getElem_append_right (by simp)]
      simp
    have first : ∀ (r : Region) (h : 0 < (#[r] ++ rest).size), (#[r] ++ rest)[0] = r := fun r _ => by simp
    simp only [kernelLaunch]
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl ne
    · rw [next, Region.overlaps_comm, first]
      exact elsewhere _ (Array.getElem_mem (i := j) (by omega))
    · rw [next, first]
      exact elsewhere _ (Array.getElem_mem (i := i) (by omega))
    · rw [next, next]
      exact apart i j (by omega) (by omega) (by omega)
  stack := by
    refine ⟨0, by simp [kernelLaunch]; omega, ?_⟩
    simp only [kernelLaunch]
    refine ⟨by simp, by simp, by simp, by simp [pageBytes], ?_, ?_⟩
    · intro page mem
      simp only [Array.getElem_append_left (show 0 < #[(⟨low, pages * 4096, true, .replicate pages ByteArray.empty⟩ : Region)].size from Nat.one_pos)] at mem
      simp at mem
      exact .inl (by rw [mem.2]; rfl)
    · intro j h ne
      have big : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr ne
      rw [Array.getElem_append_right (by simpa using big)]
      simpa using elsewhere _ (Array.getElem_mem _)

theorem ordinary_launch_good : GoodLaunch (kernelLaunch 2048
    #[⟨0x400000, 5000, true, .replicate 2 ByteArray.empty⟩, ⟨0x500000, 9000, false, .replicate 3 ByteArray.empty⟩]
    #[1, 0x7ffffffde008, 0x7ffffffde018] 0x7fffff7ff000 0x7ffffffde000 [(0x7ffffffde000, 0x7ffffffff000)]) :=
  kernel_launch_good (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) ((separateRegions_iff (l := { exampleLaunch with memory := { exampleLaunch.memory with regions := _ } })).mp (by decide +kernel)) (by decide +kernel)

end Martel.Semantics
