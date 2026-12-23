import Martel.Semantics.Calls.Pushed

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem goesOn_of_ne {S : Type} {A : System S} {s t : S} (go : A.Goes s t) (ne : s ≠ t) : A.GoesOn s t := by
  cases go with
  | refl => exact absurd rfl ne
  | step e go => exact ⟨_, e, go⟩

theorem Enters.progress {E : Choice → Reached (State Virtual)} {s u : Mach} (h : Enters pl ct K code words l E u) (go : (machine pl.program code words l).Goes s u) (ne : s ≠ u)
    {v : State Virtual} (step : ∀ c, (meaning 8 pl.program l).step c v = E c) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s := by
  cases h with
  | undefined fair e => exact .undefined ⟨0, v, _, _, .refl, fair, (step _).trans e⟩
  | full fair e stop => exact .stops (go.stops stop) .refl fair ((step _).trans e) rfl
  | goes fair e go' rel => exact .forced ((goesOn_of_ne go ne).then go') (.step fair ((step _).trans e) .refl) rel

theorem Does.progress {s : Mach} {full : Prop} {Q : Mach → Prop} {m : Memory} {top : Nat} {vs : List (Frame Virtual)} {args : Array Word} {v : State Virtual}
    (h : Does pl.program code words l s full Q) (short : full → top < l.memory.stackLow + frameRoom pl.program f) (ne : ∀ u, Q u → s ≠ u)
    (step : ∀ c, (meaning 8 pl.program l).step c v = enterAligned 8 pl.program c m f top vs args)
    (k : ∀ u, Q u → Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) u) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s := by
  cases h with
  | stops full' stop =>
    obtain ⟨c, fair, ⟨why, e⟩ | e⟩ := overflow_choice (pl := pl) (l := l) (f := f) (m := m) (vs := vs) (args := args) (short full')
    · exact .undefined ⟨0, v, _, _, .refl, fair, (step _).trans e⟩
    · exact .stops stop .refl fair ((step _).trans e) rfl
  | goes go q => exact (k _ q).progress go (ne _ q) step

theorem undefined_progress {v : State Virtual} {s : Mach} {why : Stuck} (h : (meaning 8 pl.program l).step plainChoice v = .halt (.stuck why)) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s :=
  .undefined ⟨0, v, plainChoice, why, .refl, plain_fair _, h⟩

theorem means_enter {g callee : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {m : Memory} {args : Array Word} {c : Choice} (h : pc < (pl.program.func g).insts.size)
    (e : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok (.enter callee args))
    (count : lockedCountFull pl.program m (pl.program.func g).insts[pc] args = false) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = enterAligned 8 pl.program c m callee base (⟨g, pc, base, top, vr⟩ :: vs) args := by
  show meaningStep 8 pl.program c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
  unfold meaningStep
  dsimp only
  rw [dite_eq_left h, e]
  dsimp only
  rw [count]
  rfl

theorem means_tail {g callee : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {m : Memory} {args : Array Word} {c : Choice} (h : pc < (pl.program.func g).insts.size)
    (e : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok (.tail callee args)) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = enterAligned 8 pl.program c (m.closeFrame (pl.program.stackSize g)) callee top vs args := by
  show meaningStep 8 pl.program c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
  unfold meaningStep
  dsimp only
  rw [dite_eq_left h, e]

theorem thunk_none {rc : Option RtStubs} {inst : Inst} (h : isRcCall rc inst = false) : rcThunkKind rc inst = none := by
  unfold rcThunkKind
  unfold isRcCall at h
  split
  · rw [ite_eq_right (by simpa using h)]
  · rfl

theorem not_full {m : Memory} {inst : Inst} {args : Array Word} (h : isRcCall pl.program.rc inst = false) : lockedCountFull pl.program m inst args = false := by
  unfold lockedCountFull
  rw [thunk_none h]
  split
  · rename_i e; cases e
  · rfl

theorem most_arguments {g : FnId} (hf : g.toNat < pl.program.funcs.size) {pc : Nat} (h : pc < (pl.program.func g).insts.size) {len : UInt8}
    (is : (∃ dst cls target start, (pl.program.func g).insts[pc] = .call dst cls target start len) ∨ ∃ dst cls target start, (pl.program.func g).insts[pc] = .indirectCall dst cls target start len) :
    len.toNat ≤ mostArguments pl.program := by
  let one (n : Nat) (inst : Inst) : Nat := match inst with | .call _ _ _ _ len | .indirectCall _ _ _ _ len => max n len.toNat | _ => n
  have grow : ∀ (xs : List Inst) (n : Nat), n ≤ xs.foldl one n := by
    intro xs
    induction xs with
    | nil => exact fun _ => Nat.le_refl _
    | cons x xs ih =>
      intro n
      refine Nat.le_trans ?_ (ih (one n x))
      dsimp only [one]
      split <;> omega
  have inside : ∀ (xs : List Inst) (n : Nat), (pl.program.func g).insts[pc] ∈ xs → len.toNat ≤ xs.foldl one n := by
    intro xs
    induction xs with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons x xs ih =>
      intro n mem
      rcases List.mem_cons.mp mem with e | mem
      · refine Nat.le_trans ?_ (grow xs (one n x))
        rw [← e]
        rcases is with ⟨_, _, _, _, is⟩ | ⟨_, _, _, _, is⟩ <;> rw [is] <;> exact Nat.le_max_right _ _
      · exact ih _ mem
  have outer : ∀ (fs : List IrFunc) (n : Nat), n ≤ fs.foldl (fun n func => func.insts.toList.foldl one n) n := by
    intro fs
    induction fs with
    | nil => exact fun _ => Nat.le_refl _
    | cons x xs ih => exact fun n => Nat.le_trans (grow _ n) (ih _)
  have all : ∀ (fs : List IrFunc) (n : Nat), pl.program.func g ∈ fs → len.toNat ≤ fs.foldl (fun n func => func.insts.toList.foldl one n) n := by
    intro fs
    induction fs with
    | nil => exact fun _ h => absurd h List.not_mem_nil
    | cons x xs ih =>
      intro n mem
      rcases List.mem_cons.mp mem with e | mem
      · rw [List.foldl_cons]
        exact Nat.le_trans (inside _ n (by rw [← e]; exact Array.getElem_mem_toList h)) (outer xs _)
      · exact ih _ mem
  have := all pl.program.funcs.toList 0 (by
    unfold Program.func arrGetD
    rw [dite_eq_left hf]
    exact Array.getElem_mem_toList hf)
  unfold mostArguments
  rw [← Array.foldl_toList]
  simp only [← Array.foldl_toList]
  exact this

theorem outgoing_mono {a b : Nat} (h : a ≤ b) : outgoingBytes a ≤ outgoingBytes b := by unfold outgoingBytes; omega

theorem call_site (set : Setting pl K code words l) {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s s' : Mach} {lr : Located} {e : Nat}
    {frames : List (Nat × Nat)} {low : Low} (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (call : isCall (pl.program.func g).insts[pc] = true) (plain : isRcCall pl.program.rc (pl.program.func g).insts[pc] = false) {op : Op} {args : List VReg} {ops : List Op}
    (val : Nat → Word) (moved : Moved s s') (sp : s'.sp = s.sp) (regs : ∀ y, y ≠ 11 → s'.reg y = s.reg y) (block : s.place.block = .site g pc)
    (at_ : ∀ i, ∀ hi : i < args.length, At s.reg s.memory s.sp.toNat (locOf (pl.alloc g) args[i]) (val i))
    (up : Upcoming code l s' (argumentOps (pl.alloc g) args ++ op :: (dropArguments args.length ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1)))
    (ret : op.returns = true) (site : code.site g pc = some (ops, (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).2))
    (quiet : ∀ a, low = some a → K g) (most : outgoingBytes args.length ≤ outgoingBytes (mostArguments pl.program)) (target : Spot)
    (exec : ∀ t : Mach, t.place.block = .site g pc → t.reg 11 = s'.reg 11 →
      t.exec pl.program words op = t.on.push (words.word ⟨.site g pc, t.place.at_ + 1⟩) fun s => .next (s.go target 0)) :
    Does pl.program code words l s' (base < l.memory.stackLow + outgoingBytes args.length + 8) fun u => u.place = ⟨target, 0⟩ ∧
      (∃ t, Returning pl ct K code words l m g pc base top vr vs s t u frames low args.length) ∧ Passed u (u.sp.toNat + 8) args.length val ∧
      u.sp.toNat + 8 + 8 * (args.length - 6) ≤ u.memory.stackHigh := by
  obtain ⟨sps, dead⟩ := here.dead set
  have framed := here.framed
  have low := framed.low
  have high := framed.high
  have room := framed.room
  have lows := here.lows
  have mem := moved.memory
  refine (argumentOps_run (m := m) args val (s := s') (fun i hi => ?_) up (mem ▸ here.matched) (by rw [mem, sp]; omega) (by rw [mem, sp]; omega) (by rw [mem, sp, sps]; exact dead)
    (by rw [mem, sp, sps]; omega)).bind fun t ⟨up1, matched1, same1, sp1, room1, vec1, mask1, block1, passed, regs1⟩ => ?_
  · have a := at_ i hi
    cases loc : locOf (pl.alloc g) args[i] with
    | reg r => rw [loc] at a; exact ⟨(regs r a.2.2.2.2.1).trans a.1, a.2⟩
    | spill off => rw [loc] at a; rw [mem, sp]; exact a
  rw [mem, sp, sps] at same1
  rw [sp, sps] at sp1
  rw [mem, sp, sps] at room1
  obtain ⟨low2, high2, _⟩ := same_stack here.matched matched1
  have callee : ∀ y : UInt8, y.toNat ∈ calleeSavedGprs → y ≠ 0 ∧ y ≠ 4 ∧ y ∉ argumentRegisters ∧ y ≠ 11 := by
    intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; revert hy; decide
    · rintro rfl; revert hy; decide
    · intro mem
      have : ∀ r ∈ argumentRegisters, r.toNat ∉ calleeSavedGprs := by decide
      exact this y mem hy
    · rintro rfl; revert hy; decide
  have spt : t.sp.toNat + outgoingBytes args.length = base := by omega
  refine (push_return set here h call plain up1 ret (block1.trans (moved.block.trans block)) site matched1 same1 spt (fun y hy => ?_) (vec1.trans moved.vec) (mask1.trans moved.mask)
    quiet most target (exec t (block1.trans (moved.block.trans block)) (regs1 11 (by decide) (by decide) (by decide)))).mono fun u ⟨place, r⟩ => ⟨place, ⟨t, r⟩, ?_⟩
  · obtain ⟨a, b, c, d⟩ := callee y hy
    exact (regs1 y a b c).trans (regs y d)
  · have := r.lows
    have := r.highs
    have := here.highs
    exact r.passed spt (by omega) (by omega) passed

end Martel.Semantics
