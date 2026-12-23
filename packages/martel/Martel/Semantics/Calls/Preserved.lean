import Martel.Semantics.Calls.CountCalls
import Martel.Semantics.Calls.FrameSize

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

def Hushed (funcs : Array IrFunc) (K : FnId → Prop) (f : FnId) : Prop :=
  (arrGetD funcs f.toNat {}).usesVectors = false ∧ ∀ i ∈ (arrGetD funcs f.toNat {}).insts, callsIndirectly i = false ∧ ∀ g ∈ directCallees #[i], K g

theorem Hushed.mono {funcs : Array IrFunc} {K K' : FnId → Prop} {f : FnId} (h : Hushed funcs K f) (k : ∀ g, K g → K' g) : Hushed funcs K' f :=
  ⟨h.1, fun i mem => ⟨(h.2 i mem).1, fun g mem' => k g ((h.2 i mem).2 g mem')⟩⟩

theorem callee_of {insts : Array Inst} {i : Inst} (mem : i ∈ insts) {g : FnId} (h : g ∈ directCallees #[i]) : g ∈ directCallees insts := by
  unfold directCallees at *
  rw [List.mem_filterMap] at *
  obtain ⟨j, mj, e⟩ := h
  have : j = i := by simpa using mj
  subst this
  exact ⟨j, Array.mem_toList_iff.mpr mem, e⟩

theorem set_known {seen : Array Bool} {i j : Nat} (h : arrGetD seen j false = true) : arrGetD (arrSet seen i true) j false = true := by
  unfold arrSet arrGetD at *
  split at h
  · rename_i lt
    split
    · rw [dite_eq_left (by simpa using lt), Array.getElem_set]
      split
      · rfl
      · exact h
    · exact h
  · cases h

theorem known_set {seen : Array Bool} {i j : Nat} (h : arrGetD (arrSet seen i true) j false = true) : i = j ∨ arrGetD seen j false = true := by
  by_cases same : i = j
  · exact .inl same
  refine .inr ?_
  unfold arrSet at h
  split at h
  · unfold arrGetD at *
    split at h
    · rename_i lt
      rw [Array.getElem_set, ite_eq_right same] at h
      rw [dite_eq_left (by simpa using lt)]
      exact h
    · cases h
  · exact h

theorem keeps_closed (funcs : Array IrFunc) : ∀ (fuel : Nat) (todo : List FnId) (seen : Array Bool), keepsVectorsGo funcs fuel todo seen = true →
    ∃ K : FnId → Prop, (∀ f ∈ todo, K f) ∧ (∀ f : FnId, arrGetD seen f.toNat false = true → K f) ∧ ∀ f, K f → arrGetD seen f.toNat false = true ∨ Hushed funcs K f
  | 0, _, _, h => nomatch h
  | _fuel + 1, [], seen, _ => ⟨fun f => arrGetD seen f.toNat false = true, fun _ h => absurd h List.not_mem_nil, fun _ h => h, fun _ h => .inl h⟩
  | fuel + 1, f :: rest, seen, h => by
    unfold keepsVectorsGo at h
    split at h
    · rename_i known
      obtain ⟨K, a, b, c⟩ := keeps_closed funcs fuel rest seen h
      refine ⟨K, fun g mem => ?_, b, c⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact b _ known
      · exact a g mem
    · dsimp only at h
      split at h
      · cases h
      · rename_i calm
        obtain ⟨K, a, b, c⟩ := keeps_closed funcs fuel _ _ h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at calm
        refine ⟨fun g => K g ∨ g = f, fun g mem => ?_, fun g known => .inl (b g ?_), ?_⟩
        · rcases List.mem_cons.mp mem with rfl | mem
          · exact .inr rfl
          · exact .inl (a g (List.mem_append_right _ mem))
        · exact set_known known
        · have own : Hushed funcs (fun g => K g ∨ g = f) f := by
            refine ⟨calm.1, fun i mem => ⟨?_, fun g mem' => .inl (a g (List.mem_append_left _ (callee_of mem mem')))⟩⟩
            have := Array.any_eq_false'.mp calm.2 i mem
            simp at this
            exact this.1
          rintro g (known | rfl)
          · rcases c g known with seen' | hushed
            · rcases known_set seen' with same | seen'
              · rw [← UInt32.toNat_inj.mp same]
                exact .inr own
              · exact .inl seen'
            · exact .inr (hushed.mono fun _ h => .inl h)
          · exact .inr own

theorem rc_closed {funcs : Array IrFunc} {rc : Option RtStubs} (h : rcKeepsVectors funcs rc = true) :
    ∃ K : FnId → Prop, (∀ f, K f → Hushed funcs K f) ∧ ∀ stubs, rc = some stubs → K stubs.dec := by
  cases rc with
  | none => exact ⟨fun _ => False, fun _ h => h.elim, fun _ h => nomatch h⟩
  | some stubs =>
    obtain ⟨K, a, _, c⟩ := keeps_closed _ _ _ _ h
    refine ⟨K, fun f hf => (c f hf).resolve_left fun h => ?_, fun s e => by cases e; exact a _ (by simp)⟩
    unfold arrGetD arrReplicate at h
    split at h
    · rw [Array.getElem_replicate] at h; cases h
    · cases h

theorem martel_setting {p : Program} (supported : Supported p) {code : Code} (e : martelCalls p = some code) :
    ∃ K : FnId → Prop, ∀ {words : ReturnWords} {l : Launch}, words.Distinct code l.main → GoodLaunch l → Setting ⟨p, martelAllocations p⟩ K code words l := by
  cases e
  have accepted := supported.accepted
  simp only [checkProgram, Bool.and_eq_true, List.all_eq_true, List.mem_range] at accepted
  obtain ⟨K, closed, helped⟩ := rc_closed accepted.1.2
  refine ⟨K, fun distinct good => ⟨⟨rfl, fun _ => rfl, fun _ _ => rfl, rfl⟩, good, fun f hf => ?_, fun f hf => ?_, distinct, closed, helped, supported.counts⟩⟩
  · have alloc : Placement.alloc ⟨p, martelAllocations p⟩ f = allocate p.rc (p.func f) := by
      unfold Placement.alloc martelAllocations Program.func arrGetD
      dsimp only
      rw [dite_eq_left hf, dite_eq_left (by simpa using hf), Array.getElem_map]
    have check : checkAllocation p.rc (p.func f) (Placement.alloc ⟨p, martelAllocations p⟩ f) = true := accepted.2 f.toNat hf
    unfold checkAllocation at check
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at check
    have fits := allocate_fits p.rc (p.func f)
    rw [← alloc] at fits
    exact ⟨check.1.1.2, fun fp mem => by
      have := check.1.2
      rw [show (Placement.alloc ⟨p, martelAllocations p⟩ f).needsFp (p.func f) = true from fp, Bool.true_and] at this
      have yes : (Placement.alloc ⟨p, martelAllocations p⟩ f).usedCalleeGprs.contains 5 = true := Array.contains_iff_mem.mpr (Array.mem_toList_iff.mp mem)
      rw [yes] at this
      exact absurd this (by decide), fits.few, fits.round, fits.data, fits.small⟩
  · have := Array.all_eq_true.mp supported.callable f.toNat hf
    show callable (arrGetD p.funcs f.toNat {}) = true
    unfold arrGetD
    rw [dite_eq_left hf]
    exact this

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch}

theorem all_progress (set : Setting pl K code words l) {v : State Virtual} {s : Mach} (rel : Rel pl ct K code words l v s) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s := by
  cases rel with
  | @mk m f pc base top vr vs _ lr e frames low here place =>
    by_cases plain : Special (arrGetD (pl.program.func f).insts pc .fence) = false
    · exact body_progress set here place plain
    have h : pc < (pl.program.func f).insts.size := by
      refine Decidable.byContradiction fun no => plain ?_
      unfold arrGetD
      rw [dite_eq_right no]
      rfl
    rw [here.inst h] at plain
    cases is : (pl.program.func f).insts[pc] with
    | constI64 dst val => exact const_progress set here h place is
    | call dst cls target start len =>
      by_cases rc : isRcCall pl.program.rc (pl.program.func f).insts[pc] = true
      · exact countcall_progress set here h place is rc
      · exact direct_progress set here h place is (Bool.not_eq_true _ ▸ rc)
    | indirectCall dst cls target start len => exact indirect_progress set here h place is
    | tailCall target start len => exact tail_progress set here h place is
    | ret value => exact ret_progress set here h place is
    | _ => rw [is] at plain; exact absurd rfl plain

theorem loaded_argument (args : Array Word) (gpr : Vector Word 16) {i : Nat} (hi : i < args.size) (six : i < 6) : vget (loadArguments args gpr) (argReg i).toNat = arrGetD args i 0 := by
  obtain ⟨xs⟩ := args
  unfold loadArguments argumentRegisters
  have hi : i < xs.length := hi
  match xs, i, hi, six with
  | a :: xs, i, hi, six =>
  match xs, i, hi, six with
  | [], 0, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]
  | b :: xs, i, hi, six =>
  match xs, i, hi, six with
  | [], 0, _, _ | [], 1, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]
  | c :: xs, i, hi, six =>
  match xs, i, hi, six with
  | [], 0, _, _ | [], 1, _, _ | [], 2, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]
  | d :: xs, i, hi, six =>
  match xs, i, hi, six with
  | [], 0, _, _ | [], 1, _, _ | [], 2, _, _ | [], 3, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]
  | e :: xs, i, hi, six =>
  match xs, i, hi, six with
  | [], 0, _, _ | [], 1, _, _ | [], 2, _, _ | [], 3, _, _ | [], 4, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]
  | f :: xs, 0, _, _ | f :: xs, 1, _, _ | f :: xs, 2, _, _ | f :: xs, 3, _, _ | f :: xs, 4, _, _ | f :: xs, 5, _, _ => simp [vget, vset, argReg, argumentRegisters, arrGetD]

theorem all_starts (set : Setting pl K code words l) {c : Choice} {s : Mach} (start : (machine pl.program code words l).start c = .next s) :
    Starts (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) s := by
  cases start
  have good := set.good
  have sound := good.sound
  obtain ⟨t16, _lo, hi, cap⟩ := good.top
  have big := frameRoom_most pl.program l.main
  let s : Mach := { gpr := vset (loadArguments l.args c.junk.gpr) rsp l.stackTop.toUInt64, vec := c.junk.vec, mask := c.junk.mask, memory := l.memory, place := ⟨.start, 0⟩ }
  have sp : s.sp.toNat = l.stackTop := by
    show (vget (vset (loadArguments l.args c.junk.gpr) rsp l.stackTop.toUInt64) rsp).toNat = _
    rw [vget_vset_eq _ _ _ (by decide)]
    exact Nat.mod_eq_of_lt (by omega)
  have dead : ∀ y, y < s.sp.toNat → ¬InFrames s.memory.frames y := by
    rintro y lt ⟨fr, mem, a, _⟩
    have := (good.frames fr mem).1
    omega
  have up : Upcoming code l s [.call l.main] := rfl
  have entered : Enters pl ct K code words l (fun c => enterAligned 8 pl.program c l.memory l.main l.stackTop [] l.args) s := by
    by_cases hf : l.main.toNat < pl.program.funcs.size
    case neg => exact .undefined (why := .badFunction) (plain_fair _) (by unfold enterAligned; rw [ite_eq_right hf])
    have exec : s.exec pl.program words (.call l.main) = s.on.push (words.word ⟨.start, 1⟩) fun s => .next (s.go (.entry l.main) 0) := by
      have : (fun s : Mach => s.enter pl.program l.main) = fun s => .next (s.go (.entry l.main) 0) := by
        funext s
        unfold Mach.enter
        rw [ite_eq_left hf]
      show s.on.push _ (fun s => s.enter pl.program l.main) = _
      rw [this]
    rcases push_runs (m := l.memory) (s := s.on) (words.word ⟨.start, 1⟩) (fun s => .next (s.go (.entry l.main) 0)) (.refl sound) (by show s.sp.toNat ≤ l.memory.stackHigh; omega) dead with
      ⟨stop, no⟩ | ⟨u, next, room, spu, regsu, _, _, _, stored⟩
    · have no : s.sp.toNat < l.memory.stackLow + 8 := no
      exact overflow (by omega) ⟨s, .refl, fun c => (up.step c).trans (exec.trans stop)⟩
    · have spu : u.sp.toNat = s.sp.toNat - 8 := spu
      have room : l.memory.stackLow + 8 ≤ s.sp.toNat := room
      obtain ⟨lowu, highu, framesu⟩ := same_stack (.refl sound) stored.matched
      refine .after (.step (fun c => (up.step c).trans (exec.trans next)) .refl) ?_
      refine entry_enters (low := none) (frames := l.memory.frames) set (e := u.sp.toNat) rfl rfl stored.matched (by omega) (by show u.memory.stackLow ≤ _; omega) (by show _ ≤ u.memory.stackHigh; omega) framesu
        (.nil (by rw [spu]; exact stored.holds) (by omega)) (fun _ h => nomatch h) lowu highu ⟨fun i hi six => ?_, fun i hi six => ?_⟩ ?_
      · have ne : ∀ i, i < 6 → argReg i ≠ 4 := by decide
        have four : (argReg i).toNat ≠ rsp := fun e => ne i six (UInt8.toNat_inj.mp e)
        refine (regsu _ (ne i six)).trans ?_
        show vget (vset _ rsp _) _ = _
        rw [vget_vset_ne _ _ (Ne.symm four)]
        exact loaded_argument _ _ hi six
      · have := good.arguments
        omega
      · have := good.arguments
        show u.sp.toNat + 8 + 8 * (l.args.size - 6) ≤ u.memory.stackHigh
        omega
  cases entered with
  | undefined fair e => exact .stuck fair e
  | full fair e stop => exact .halt fair e stop rfl
  | goes fair e go rel => exact .next fair e go rel

theorem calls_preserved : CallsPreserved 8 martelCalls := by
  intro p supported
  refine ⟨_, rfl, fun main => ⟨_, martelCalls_words_distinct supported.small rfl main⟩, fun words l distinct good => ?_⟩
  obtain ⟨K, setting⟩ := martel_setting supported rfl
  obtain ⟨ct⟩ := certificate supported.accepted
  have set := setting distinct good
  exact preserved (I := Rel ⟨p, martelAllocations p⟩ ct K _ words l) (fun v s rel => all_progress set rel) (fun c => ⟨_, rfl, all_starts set (c := c) rfl⟩)

end Martel.Semantics
