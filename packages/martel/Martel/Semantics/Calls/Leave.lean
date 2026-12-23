import Martel.Semantics.Calls.Mirror

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

section
variable (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch)

inductive Ahead (v : State Virtual) (s : Mach) : Prop where
  | undefined : (meaning 8 pl.program l).Undefined (FairStack pl.program l) v → Ahead v s
  | goes {n v' t} : (machine pl.program code words l).Goes s t → (meaning 8 pl.program l).Quiet (FairStack pl.program l) n v v' → Rel pl ct K code words l v' t → Ahead v s
  | stops {n v' c o o'} : (machine pl.program code words l).StopsWith s o → (meaning 8 pl.program l).Quiet (FairStack pl.program l) n v v' → FairStack pl.program l c →
      (meaning 8 pl.program l).step c v' = .halt o' → SameOutcome o o' → Ahead v s
end

theorem Ahead.after {v v' : State Virtual} {s t : Mach} {n : Nat} (go : (machine pl.program code words l).Goes s t)
    (quiet : (meaning 8 pl.program l).Quiet (FairStack pl.program l) n v v') (h : Ahead pl ct K code words l v' t) : Ahead pl ct K code words l v s := by
  cases h with
  | undefined u => exact .undefined (quiet.undefined u)
  | goes go' quiet' rel => exact .goes (go.trans go') (quiet.trans quiet') rel
  | stops stop quiet' fair e same => exact .stops (go.stops stop) (quiet.trans quiet') fair e same

theorem Ahead.progress {v v' : State Virtual} {s t : Mach} {n : Nat} (go : (machine pl.program code words l).GoesOn s t)
    (quiet : (meaning 8 pl.program l).Quiet (FairStack pl.program l) (n + 1) v v') (h : Ahead pl ct K code words l v' t) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s := by
  cases h with
  | undefined u => exact .undefined (quiet.undefined u)
  | goes go' quiet' rel => exact .forced (go.then go') (Nat.add_right_comm n 1 _ ▸ quiet.trans quiet') rel
  | stops stop quiet' fair e same => exact .stops (Goes.stops (.step go.choose_spec.1 go.choose_spec.2) stop) (quiet.trans quiet') fair e same

def plainChoice : Choice :=
  { junk := ⟨.replicate 16 0, .replicate 32 default, .replicate 8 0, fun _ => 0⟩, stack := fun top _ => some top, stale := fun _ => 0 }

theorem plain_fair (p : Program) : FairStack p l plainChoice :=
  ⟨fun _ _ h => (nomatch h), fun _ _ _ h => Option.some.inj h ▸ Nat.le_add_right _ _⟩

theorem fixed_undefined {v : State Virtual} {why : Stuck} (h : ∀ c, (meaning 8 pl.program l).step c v = .halt (.stuck why)) {s : Mach} : Ahead pl ct K code words l v s :=
  .undefined ⟨0, v, plainChoice, why, .refl, plain_fair _, h _⟩

theorem fixed_step {v v' : State Virtual} (h : ∀ c, (meaning 8 pl.program l).step c v = .next v') :
    (meaning 8 pl.program l).Quiet (FairStack pl.program l) 1 v v' := .step (plain_fair _) (h _) .refl

theorem site_end {s : Mach} {g : FnId} {pc next : Nat} {ops : List Op} (up : Upcoming code l s []) (block : s.place.block = .site g pc)
    (site : code.site g pc = some (ops, next)) (c : Choice) : (machine pl.program code words l).step c s = .next (s.go (.site g next) 0) := by
  rw [mach_step]
  unfold Mach.step
  rw [up.ended, block]
  dsimp only
  rw [site]

theorem ret_step {s : Mach} {rest : List Op} {to : CodePlace} (up : Upcoming code l s (.ret :: rest)) (sound : Sound s.memory) (holds : Holds s.memory s.sp.toNat (words.word to))
    (lo : s.memory.stackLow ≤ s.sp.toNat) (hi : s.sp.toNat + 8 ≤ s.memory.stackHigh) (back : words.place (words.word to) = some to) :
    ∃ t, (∀ c, (machine pl.program code words l).step c s = .next t) ∧ t.place = to ∧ t.sp.toNat = s.sp.toNat + 8 ∧ (∀ y, y ≠ 4 → t.reg y = s.reg y) ∧ t.vec = s.vec ∧
      t.mask = s.mask ∧ t.memory = (s.leaving pl.program).memory := by
  have cap := sound.high
  refine ⟨((s.on.leaving pl.program).setReg 4 (s.sp + 8)).go to.block to.at_, fun c => (up.step c).trans ?_, rfl, ?_, fun y hy => ?_, ?_, ?_, ?_⟩
  · unfold Mach.exec
    dsimp only
    rw [show (s.go s.place.block (s.place.at_ + 1)).memory.whole.load (s.go s.place.block (s.place.at_ + 1)).sp 8 = some (words.word to) from holds.load sound lo hi]
    dsimp only
    rw [back]
    rfl
  · refine (congrArg UInt64.toNat ((reg_setReg _ 4 4 _ (by decide)).trans (ite_eq_left rfl))).trans (add_nat (n := 8) (by omega))
  · refine ((reg_setReg _ 4 y _ (by decide)).trans (ite_eq_right (Ne.symm hy))).trans ?_
    unfold Mach.leaving
    split <;> rfl
  all_goals
    show _ = _
    unfold Mach.leaving
    simp only [Mach.go, Mach.setReg, Mach.on]
    split <;> rfl

theorem result_runs {m : Memory} {e base : Nat} {s : Mach} {lr lr' : Located} (mir : Mirror pl f m e base s lr) (sized : Sized pl f) (ours : Ours pl code)
    (dead : ∀ y, base + pl.base f ≤ y → y < e → ¬InFrames s.memory.frames y) {v : VReg} {cs : List Nat} (place : Place pl f v cs)
    (cls : vregClass (pl.program.func f) v = .gpr) {q : UInt8} (put : pl.put f lr v (.word (s.reg q)) = .ok lr') {rest : List Op} {full : Prop}
    (up : Upcoming code l s ((match locOf (pl.alloc f) v with | .reg r => [Op.mov r q] | .spill off => [.store 4 off q]) ++ rest)) :
    Does pl.program code words l s full fun t => Upcoming code l t rest ∧ Mirror pl f m e base t lr' ∧ t.place.block = s.place.block ∧
      ∀ y, s.memory.InStack y → e ≤ y → t.memory.byte y = s.memory.byte y := by
  obtain ⟨t, done, mir', place', same⟩ := Mirror.write (s := s.on) ⟨mir.gpr, mir.vec, mir.mask, mir.framed, mir.matched⟩ sized ours dead place (x := .word (s.reg q)) (by rw [cls]; rfl) put
  have loc : (code.placement pl.program).loc f v = locOf (pl.alloc f) v := by
    unfold Placement.loc Placement.alloc Code.placement
    rw [ours.allocations]
    rfl
  unfold Mach.writeV at done
  rw [loc] at done
  have next (rest : List Op) (op : Op) (up : Upcoming code l s (op :: rest)) (exec : s.exec pl.program words op = .next t) :
      Does pl.program code words l s full fun t => Upcoming code l t rest ∧ Mirror pl f m e base t lr' ∧ t.place.block = s.place.block ∧
        ∀ y, s.memory.InStack y → e ≤ y → t.memory.byte y = s.memory.byte y :=
    .one up exec (.pure ⟨up.next (place'.trans rfl), mir', by rw [place']; rfl, same⟩)
  cases hl : locOf (pl.alloc f) v with
  | reg r =>
    rw [hl] at up done
    refine next rest (.mov r q) up ?_
    cases done
    rfl
  | spill off =>
    rw [hl] at up done
    refine next rest (.store 4 off q) up ?_
    show orBadAddress _ = _
    exact congrArg orBadAddress done

theorem call_same {inst : Inst} (h : isCall inst = true) : inst.dstV = inst.defV := by
  revert h
  cases inst <;> simp [isCall, Inst.defV]

theorem close_pushed {w : Memory} {base size : Nat} {frames : List (Nat × Nat)} (h : w.frames = pushed base size frames) : (w.closeFrame size).frames = frames := by
  unfold Memory.closeFrame
  unfold pushed at h
  split
  · rename_i z
    rwa [ite_eq_left z] at h
  · rename_i z
    rw [ite_eq_right z] at h
    show w.frames.tail = _
    rw [h]
    rfl

theorem close_same (w : Memory) (size : Nat) : (w.closeFrame size).byte = w.byte ∧ (w.closeFrame size).stackLow = w.stackLow ∧ (w.closeFrame size).stackHigh = w.stackHigh := by
  unfold Memory.closeFrame
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem clear_between {w : Memory} {frames : List (Nat × Nat)} {base e : Nat} (_sized : Sized pl f) (stack : w.frames = pushed base (pl.program.stackSize f) frames)
    (above : ∀ fr ∈ frames, e + 8 ≤ fr.1) : ∀ y, base + pl.base f ≤ y → y < e + 8 → ¬InFrames w.frames y := by
  rw [stack]
  rintro y lo hi ⟨fr, mem, l, h⟩
  have := size_base (pl := pl) (f := f)
  rcases mem_pushed mem with rfl | mem
  · dsimp only at l h; omega
  · have := above fr mem; omega

theorem drop_runs {s : Mach} {n : Nat} {rest : List Op} {full : Prop} (up : Upcoming code l s (dropArguments n ++ rest)) (room : s.sp.toNat + outgoingBytes n < 2 ^ 64) :
    Does pl.program code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = s.sp.toNat + outgoingBytes n ∧ ∀ y, y ≠ 4 → t.reg y = s.reg y := by
  unfold dropArguments at up
  by_cases z : outgoingBytes n = 0
  · rw [ite_eq_left (by simpa using z)] at up
    exact .pure ⟨up, .refl s, by omega, fun _ _ => rfl⟩
  · rw [ite_eq_right (by simpa using z)] at up
    exact (do_shrink up).mono fun t ⟨up', moved, sp, regs⟩ => ⟨up', moved, by rw [sp]; exact add_nat room, regs⟩

theorem Does.goes' {p : Program} {s : Mach} {Q : Mach → Prop} (h : Does p code words l s False Q) : ∃ t, (machine p code words l).Goes s t ∧ Q t := by
  cases h with
  | stops f _ => exact f.elim
  | goes go q => exact ⟨_, go, q⟩

theorem epilogue_part {func : IrFunc} {a : Allocation} : returnOps func a = epilogueOps a (a.needsFp func) ++ [.ret] := rfl

theorem write_put {junk : Junk} {lr lr' : Located} {v : VReg} {value : Option Word} (h : pl.write junk f lr v (value.map .word) = .ok lr')
    (same : ∀ x, value = some x → vget junk.gpr 0 = x) : vregClass (pl.program.func f) v = .gpr ∧ pl.put f lr v (.word (vget junk.gpr 0)) = .ok lr' := by
  unfold Placement.write at h
  cases value with
  | none =>
    dsimp only [Option.map_none] at h
    split at h
    · rename_i cls; exact ⟨class_eq cls, h⟩
    · cases h
  | some x =>
    dsimp only [Option.map_some] at h
    split at h
    · rename_i cls; rw [same x rfl]; exact ⟨(class_eq cls).symm, h⟩
    · cases h

theorem means_error {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {m : Memory} {c : Choice} (h : pc < (pl.program.func g).insts.size) {why : Stuck}
    (e : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .error why) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = .halt (.stuck why) := by
  show meaningStep 8 pl.program c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
  unfold meaningStep
  dsimp only
  rw [dite_eq_left h, e]

theorem means_leave {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {m : Memory} {c : Choice} (h : pc < (pl.program.func g).insts.size) {value : Option Word}
    (e : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] = .ok (.leave value)) :
    (meaning 8 pl.program l).step c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = (leaveFrame pl.program (virtualFiles pl.program) c m g vr value vs).reached := by
  show meaningStep 8 pl.program c ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ = _
  unfold meaningStep
  dsimp only
  rw [dite_eq_left h, e]
  rfl

theorem none_some {v : VReg} : v.isNone = !v.isSome := by
  unfold VReg.isNone VReg.isSome
  cases h : v.id == 0xFFFFFFFF <;> simp_all [bne]

theorem rc_facts {stubs : Option RtStubs} {inst : Inst} (h : isRcCall stubs inst = true) :
    (∃ s, stubs = some s) ∧ inst.dstV.isSome = false ∧ isCall inst = true := by
  unfold isRcCall at h
  split at h
  · rw [Bool.and_eq_true, none_some] at h
    exact ⟨⟨_, rfl⟩, (Bool.not_eq_true' _).mp h.1, rfl⟩
  · cases h

theorem vreg_eq {a b : VReg} (h : (a == b) = true) : a = b := by
  cases a; cases b
  exact congrArg VReg.mk (eq_of_beq (α := UInt32) h)

theorem put_word_rest {lr lr' : Located} {v : VReg} {x : Word} (h : pl.put f lr v (.word x) = .ok lr') : lr'.vec = lr.vec ∧ lr'.mask = lr.mask := by
  unfold Placement.put at h
  cases loc : pl.loc f v with
  | reg r => rw [loc] at h; cases h; exact ⟨rfl, rfl⟩
  | spill off =>
    rw [loc] at h
    dsimp only at h
    cases slot : pl.slot f off 8 with
    | error e => rw [slot] at h; cases h
    | ok i => rw [slot] at h; cases h; exact ⟨rfl, rfl⟩

theorem Chain.moved (set : Setting pl K code words l) {w w' : Memory} {vs e top entry frames low} (h : Chain pl ct K code words l w vs e top entry frames low)
    (lows : w.stackLow = l.memory.stackLow) (highs : w.stackHigh = l.memory.stackHigh) (lows' : w'.stackLow = w.stackLow) (highs' : w'.stackHigh = w.stackHigh)
    (low' : w.stackLow ≤ e) (same : ∀ y, w.InStack y → e ≤ y → ¬InFrames frames y → w'.byte y = w.byte y) : Chain pl ct K code words l w' vs e top entry frames low :=
  h.keep set.sized set.good (by rw [highs]; exact set.good.top.2.2.1) lows' highs' fun y ey hy no => same y ⟨by omega, hy⟩ ey no

theorem arrive {s : Mach} {m : Memory} {g : FnId} {pc next base top e : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {lr : Located} {ops : List Op} {frames low}
    (up : Upcoming code l s []) (block : s.place.block = .site g pc) (site : code.site g pc = some (ops, next)) (regs : Regs pl ct g next vr lr)
    (mir : Mirror pl g m e base s lr) (stack : s.memory.frames = pushed base (pl.program.stackSize g) frames)
    (chain : Chain pl ct K code words l s.memory vs e top lr.entry frames low) (calm : Calm K low g s.vec s.mask) (lows : s.memory.stackLow = l.memory.stackLow)
    (highs : s.memory.stackHigh = l.memory.stackHigh) :
    ∃ t, (machine pl.program code words l).GoesOn s t ∧ Rel pl ct K code words l ⟨m, ⟨⟨g, next, base, top, vr⟩, vs⟩⟩ t :=
  ⟨_, ⟨_, site_end up block site, .refl⟩, .mk ⟨regs, mir.gpr, mir.vec, mir.mask, mir.framed, mir.matched, stack, chain, calm, lows, highs⟩ rfl⟩



inductive Forth (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch) (v : State Virtual) (s : Mach) : Prop where
  | undefined : (meaning 8 pl.program l).Undefined (FairStack pl.program l) v → Forth pl ct K code words l v s
  | goes {n v' t} : (machine pl.program code words l).GoesOn s t → (meaning 8 pl.program l).Quiet (FairStack pl.program l) (n + 1) v v' → Rel pl ct K code words l v' t →
      Forth pl ct K code words l v s
  | stops {n v' c o o'} : (machine pl.program code words l).StopsWith s o → (meaning 8 pl.program l).Quiet (FairStack pl.program l) n v v' → FairStack pl.program l c →
      (meaning 8 pl.program l).step c v' = .halt o' → SameOutcome o o' → Forth pl ct K code words l v s

theorem Forth.ahead {v : State Virtual} {s : Mach} (h : Forth pl ct K code words l v s) : Ahead pl ct K code words l v s := by
  cases h with
  | undefined u => exact .undefined u
  | goes go quiet rel => exact .goes (.step go.choose_spec.1 go.choose_spec.2) quiet rel
  | stops stop quiet fair e same => exact .stops stop quiet fair e same

theorem Ahead.forth {v v' : State Virtual} {s t : Mach} {n : Nat} (go : (machine pl.program code words l).GoesOn s t)
    (quiet : (meaning 8 pl.program l).Quiet (FairStack pl.program l) (n + 1) v v') (h : Ahead pl ct K code words l v' t) : Forth pl ct K code words l v s := by
  cases h with
  | undefined u => exact .undefined (quiet.undefined u)
  | goes go' quiet' rel => exact .goes (go.then go') (Nat.add_right_comm n 1 _ ▸ quiet.trans quiet') rel
  | stops stop quiet' fair e same => exact .stops (Goes.stops (.step go.choose_spec.1 go.choose_spec.2) stop) (quiet.trans quiet') fair e same

theorem Forth.before {v v' : State Virtual} {s t : Mach} {n : Nat} (go : (machine pl.program code words l).Goes s t)
    (quiet : (meaning 8 pl.program l).Quiet (FairStack pl.program l) n v v') (h : Forth pl ct K code words l v' t) : Forth pl ct K code words l v s := by
  cases h with
  | undefined u => exact .undefined (quiet.undefined u)
  | goes go' quiet' rel =>
    refine .goes ?_ (Nat.add_assoc .. ▸ quiet.trans quiet') rel
    cases go with
    | refl => exact go'
    | step e go => exact ⟨_, e, go.trans (.step go'.choose_spec.1 go'.choose_spec.2)⟩
  | stops stop quiet' fair e same => exact .stops (go.stops stop) (quiet.trans quiet') fair e same

theorem Forth.progress {v : State Virtual} {s : Mach} (h : Forth pl ct K code words l v s) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) v s := by
  cases h with
  | undefined u => exact .undefined u
  | goes go quiet rel => exact .forced go quiet rel
  | stops stop quiet fair e same => exact .stops stop quiet fair e same

theorem forth_undefined {v : State Virtual} {why : Stuck} (h : ∀ c, (meaning 8 pl.program l).step c v = .halt (.stuck why)) {s : Mach} : Forth pl ct K code words l v s :=
  .undefined ⟨0, v, plainChoice, why, .refl, plain_fair _, h _⟩

theorem returns (set : Setting pl K code words l) {w : Memory} {vs e top entry frames low} (chain : Chain pl ct K code words l w vs e top entry frames low) :
    ∀ {s : Mach} {m : Memory} {f : FnId} {base : Nat} {value : Option Word} {vr : Virtual}, Upcoming code l s [.ret] → (∃ pc, s.place.block = .site f pc) → s.sp.toNat = e →
      Matches m s.memory → s.memory.byte = w.byte → s.memory.stackLow = w.stackLow → s.memory.stackHigh = w.stackHigh → s.memory.stackLow ≤ e →
      s.memory.frames = pushed base (pl.program.stackSize f) frames → (∀ r ∈ calleeSavedGprs, vget s.gpr r = vget entry r) → (∀ x, value = some x → vget s.gpr 0 = x) →
      Calm K low f s.vec s.mask → w.stackLow = l.memory.stackLow → w.stackHigh = l.memory.stackHigh →
      ∀ v, (∀ c, (meaning 8 pl.program l).step c v = (leaveFrame pl.program (virtualFiles pl.program) c m f vr value vs).reached) → Forth pl ct K code words l v s := by
  induction chain with
  | @nil e entry ret e8 =>
    intro s m f base value vr up _ sp matched bytes lows highs lo _stack _callee rax _calm wl wh v step
    have top := set.good.top.2.2.1
    obtain ⟨t, go, place, _, regs, _⟩ := ret_step (pl := pl) (to := ⟨.start, 1⟩) up matched.right (by rw [sp]; intro k kt; rw [bytes]; exact ret k kt) (by omega) (by omega)
      (set.distinct .start 0 (.call l.main) rfl rfl)
    refine .stops (n := 0) (c := plainChoice) (o := .returned (some (vget t.gpr 0))) (o' := .returned value) ⟨t, .step go .refl, fun c => ?_⟩ .refl (plain_fair _) (step _) ?_
    · rw [mach_step]
      unfold Mach.step
      rw [place]
      rfl
    · cases value with
      | none => trivial
      | some x =>
        have : vget t.gpr 0 = vget s.gpr 0 := regs 0 (by decide)
        show Outcome.returned _ = _
        rw [this, rax x rfl]
  | @call g pc base' top vr' lr vs e e' n k entry frames low h call plain regs link framed res ret gap quiet rest ih =>
    intro s m f base value vr up at_ sp matched bytes lows highs lo stack callee rax calm wl wh v step
    obtain ⟨pcf, at_⟩ := at_
    have sized := set.sized g regs.inRange
    have room := framed.room
    have high := framed.high
    have data := sized.data
    have small := size_base (pl := pl) (f := g)
    have above := rest.above set.sized set.good
    have cap := matched.right.high
    have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
    obtain ⟨t, go, place, sp1, regs1, vec1, mask1, mem1⟩ := ret_step (pl := pl) (to := ⟨.site g pc, k⟩) up matched.right (by rw [sp]; intro k kt; rw [bytes]; exact ret k kt) (by omega) (by omega) res.back
    have leaving : (s.leaving pl.program).memory = s.memory.closeFrame (pl.program.stackSize f) := by unfold Mach.leaving; rw [at_]
    rw [leaving] at mem1
    obtain ⟨cb, cl, ch⟩ := close_same s.memory (pl.program.stackSize f)
    rw [← mem1] at cb cl ch
    have matched1 : Matches (m.closeFrame (pl.program.stackSize f)) t.memory := mem1 ▸ matched.close _
    have stack1 : t.memory.frames = pushed base' (pl.program.stackSize g) frames := mem1 ▸ close_pushed stack
    have up1 : Upcoming code l t (dropArguments n ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1) := by
      unfold Upcoming
      rw [place, ← inst]
      exact res.rest
    obtain ⟨t2, go2, up2, moved2, sp2, regs2⟩ := (drop_runs (pl := pl) (words := words) (full := False) up1 (by omega)).goes'
    have mem2 : t2.memory = t.memory := moved2.memory
    have bytes2 : t2.memory.byte = w.byte := by rw [mem2, cb, bytes]
    have framed2 : Framed pl g t2.memory e' base' lr := framed.keep data (by rw [mem2]; omega) (by rw [mem2]; omega) fun y _ _ => by rw [bytes2]
    have reg2 (r : Nat) (lt : r < 16) (n4 : r ≠ 4) : vget t2.gpr r = vget s.gpr r := by
      have ne : r.toUInt8 ≠ 4 := fun e => n4 (by have := congrArg UInt8.toNat e; simp at this; omega)
      have back : r.toUInt8.toNat = r := by simp; omega
      have := (regs2 r.toUInt8 ne).trans (regs1 r.toUInt8 ne)
      unfold Mach.reg at this
      rwa [back] at this
    have callee2 (r : Nat) (hr : r ∈ calleeSavedGprs) : vget t2.gpr r = vget lr.gpr r :=
      (reg2 r (calleeSaved_lt hr) fun e => absurd (e ▸ hr) (by decide)).trans ((callee r hr).trans (link r hr))
    have four : vget t2.gpr 4 = vget lr.gpr 4 := by
      apply UInt64.toNat_inj.mp
      rw [framed.spReg]
      show t2.sp.toNat = _
      omega
    let junk : Junk := ⟨t2.gpr, t2.vec, t2.mask, fun _ => 0⟩
    have exact_ : pl.clobber junk g (pl.program.func g).insts[pc] lr = { lr with gpr := t2.gpr, vec := t2.vec, mask := t2.mask } := by
      refine clobber_exact _ _ _ _ (fun r lt no => ?_) fun no => ?_
      · have clob : isCallClobber pl.program.rc (pl.program.func g).insts[pc] = true := by
          unfold isCallClobber
          rw [plain]
          revert call
          cases (pl.program.func g).insts[pc] <;> simp [isCall]
        have : r = 4 ∨ r ∈ calleeSavedGprs := by
          have : r ∉ callerSavedGprs := fun mem => no (.inl ⟨clob, mem⟩)
          simp only [callerSavedGprs, calleeSavedGprs, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
          omega
        rcases this with rfl | hr
        · exact four
        · exact callee2 r hr
      · rw [plain] at no
        exfalso
        revert call no
        cases (pl.program.func g).insts[pc] <;> simp [isCall, isVecClobber]
    have mir : Mirror pl g (m.closeFrame (pl.program.stackSize f)) e' base' t2 (pl.clobber junk g (pl.program.func g).insts[pc] lr) := by
      rw [exact_]
      exact ⟨rfl, rfl, rfl, framed2.regs rfl rfl four fun _ => callee2 5 (by decide), by rw [mem2]; exact matched1⟩
    have calm2 : Calm K low g t2.vec t2.mask := fun a ha => ⟨quiet a ha, by rw [moved2.vec, moved2.mask, vec1, mask1]; exact (calm a ha).2⟩
    have stack2 : t2.memory.frames = pushed base' (pl.program.stackSize g) frames := by rw [mem2]; exact stack1
    have goAll : (machine pl.program code words l).GoesOn s t2 := ⟨t, go, go2⟩
    have block2 : t2.place.block = .site g pc := by rw [moved2.block, place]
    have low2 : t2.memory.stackLow = l.memory.stackLow := by rw [mem2]; omega
    have high2 : t2.memory.stackHigh = l.memory.stackHigh := by rw [mem2]; omega
    have chain2 : Chain pl ct K code words l t2.memory vs e' top lr.entry frames low :=
      rest.moved set wl wh (by omega) (by omega) (by omega) fun y _ _ _ => by rw [bytes2]
    obtain ⟨ops, site⟩ := res.next
    rw [inst] at site
    unfold leaveFrame at step
    dsimp only at step
    rw [inst] at step
    by_cases d : (pl.program.func g).insts[pc].dstV.isSome = true
    · simp only [d, ite_true] at step
      have same := call_same call
      cases hw : (virtualFiles pl.program).write plainChoice.junk g vr' (pl.program.func g).insts[pc].dstV (value.map .word) with
      | error why => exact forth_undefined (why := why) fun c => (step c).trans (by rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).back c.junk f vr g (pl.program.func g).insts[pc] vr') (pl.program.func g).insts[pc].dstV (value.map .word) = .error why from hw]; rfl)
      | ok vr2 =>
        have first := fixed_step fun c => (step c).trans (by rw [show (virtualFiles pl.program).write c.junk g ((virtualFiles pl.program).back c.junk f vr g (pl.program.func g).insts[pc] vr') (pl.program.func g).insts[pc].dstV (value.map .word) = .ok vr2 from hw]; rfl)
        have hw : Virtual.write (pl.program.func g) vr' (pl.program.func g).insts[pc].dstV (value.map .word) = .ok vr2 := hw
        refine Ahead.forth goAll first ?_
        have rax2 (x : Word) (hx : value = some x) : vget t2.gpr 0 = x := (reg2 0 (by decide) (by decide)).trans (rax x hx)
        have notNone : (pl.program.func g).insts[pc].dstV.isNone = false := by rw [none_some, d]; rfl
        by_cases fused : returnsAtOnce (pl.program.func g) pc (pl.program.func g).insts[pc].dstV = true
        · unfold resultOps at up2
          rw [ite_eq_right (by simp [notNone]), ite_eq_left fused] at up2
          unfold returnsAtOnce at fused
          split at fused
          · rename_i r ty is
            have fused := vreg_eq fused
            subst fused
            obtain ⟨h1, is⟩ := Array.getElem?_eq_some_iff.mp is
            have reads : (∃ x, value = some x ∧ vr2.read (pl.program.func g).insts[pc].dstV = .ok (.word x)) ∨ vr2.read (pl.program.func g).insts[pc].dstV = .error .undefinedRegister := by
              unfold Virtual.write at hw
              split at hw
              · rename_i lt
                cases value with
                | some x =>
                  dsimp only [Option.map_some] at hw
                  split at hw
                  · cases hw
                    refine .inl ⟨x, rfl, ?_⟩
                    unfold Virtual.read
                    rw [arrGetD_aset_of, ite_eq_left ⟨rfl, lt⟩]
                    rfl
                  · cases hw
                | none =>
                  dsimp only [Option.map_none] at hw
                  split at hw
                  · cases hw
                    refine .inr ?_
                    unfold Virtual.read
                    rw [arrGetD_aset_of, ite_eq_left ⟨rfl, lt⟩]
                    rfl
                  · cases hw
              · cases hw
            rcases reads with ⟨x, hx, read⟩ | bad
            · have fr := epilogue_runs (p := pl.program) (words := words) (full := False) sized framed2 (mem2 ▸ matched1.right) regs.kept.saved rfl (by omega)
                (fun r hr => callee2 r.toNat hr) (by rw [epilogue_part] at up2; exact up2)
              obtain ⟨t3, go3, up3, moved3, sp3, regs3⟩ := fr.goes'
              refine .after go3 .refl (Forth.ahead (ih (value := some x) (vr := vr2) (base := base') up3 ⟨pc, by rw [moved3.block]; exact block2⟩ sp3 (by rw [moved3.memory, mem2]; exact matched1) (by rw [moved3.memory]; exact bytes2)
                (by rw [moved3.memory]; omega) (by rw [moved3.memory]; omega) (by rw [moved3.memory]; omega) (by rw [moved3.memory]; exact stack2) (fun r hr => ?_) (fun y hy => ?_)
                (by rw [moved3.vec, moved3.mask]; exact calm2) wl wh _ fun c => ?_))
              · have back : r.toUInt8.toNat = r := by have := calleeSaved_lt hr; simp; omega
                have := regs3 r.toUInt8 (callee_ne (by rw [back]; exact hr)).1
                rw [back, ite_eq_left hr] at this
                unfold Mach.reg at this
                rwa [back] at this
              · cases hy
                have := regs3 0 (by decide)
                rw [ite_eq_right (by decide)] at this
                exact Eq.trans this (rax2 x hx)
              · refine means_leave h1 ?_
                rw [is]
                unfold eval readWord
                dsimp only
                rw [read]
                rfl
            · refine fixed_undefined (why := .undefinedRegister) fun c => ?_
              refine means_error h1 ?_
              rw [is]
              unfold eval readWord
              dsimp only
              rw [bad]
              rfl
          · cases fused
        · have hw' := hw
          rw [same] at hw'
          obtain ⟨lr', wrote, regs', entry'⟩ := write_regs (ct := ct) junk junk h (call_falls call) regs hw'
          obtain ⟨cls, put⟩ := write_put wrote rax2
          have placeD := def_place h regs (by rw [← same]; exact d)
          rw [← same] at cls put placeD
          have which : resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV =
              ((match locOf (pl.alloc g) (pl.program.func g).insts[pc].dstV with | .reg r => [Op.mov r 0] | .spill off => [.store 4 off 0]), pc + 1) := by
            unfold resultOps
            rw [ite_eq_right (by simp [notNone]), ite_eq_right fused]
            cases locOf (pl.alloc g) (pl.program.func g).insts[pc].dstV <;> rfl
          rw [which] at up2 site
          obtain ⟨t3, go3, up3, mir3, block3, same3⟩ := (result_runs (words := words) (full := False) (rest := []) mir sized set.ours
            (fun y lo hi => clear_between sized stack2 above y lo (by omega)) placeD cls (q := 0) put (by rw [List.append_nil]; exact up2)).goes'
          obtain ⟨low3, high3, frames3⟩ := same_stack mir.matched mir3.matched
          have calm3 : Calm K low g t3.vec t3.mask := by
            intro a ha
            refine ⟨quiet a ha, ?_⟩
            have : t3.vec = t2.vec ∧ t3.mask = t2.mask := by
              have : lr'.vec = t2.vec ∧ lr'.mask = t2.mask := by
                rw [exact_] at put
                exact put_word_rest put
              rw [mir3.vec, mir3.mask]
              exact this
            rw [this.1, this.2]
            exact (calm2 a ha).2
          obtain ⟨t4, go4, rel⟩ := arrive (ct := ct) (K := K) (words := words) (top := top) (vr := vr2) (vs := vs) up3 (block3.trans block2) site regs' mir3 (frames3.trans stack2)
            (entry' ▸ chain2.moved set low2 high2 low3 high3 (by omega) fun y iny ey _ => same3 y iny ey) calm3 (low3.trans low2) (high3.trans high2)
          exact .goes (go3.trans (.step go4.choose_spec.1 go4.choose_spec.2)) .refl rel
    · simp only [d, ite_false, Bool.false_eq_true] at step
      have quietV : (pl.program.func g).insts[pc].defV.isSome = false := by rw [← call_same call]; simpa using d
      have regs' := after_regs (ct := ct) junk h (call_falls call) regs quietV
      have which : resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV = ([], pc + 1) := by
        unfold resultOps
        rw [ite_eq_left (by rw [none_some]; simpa using d)]
      rw [which] at up2 site
      obtain ⟨t4, go4, rel⟩ := arrive (ct := ct) (K := K) (words := words) (top := top) (vr := vr') (vs := vs) up2 block2 site regs' mir stack2 (by rw [clobber_entry]; exact chain2) calm2 low2 high2
      have first := fixed_step (v' := ⟨m.closeFrame (pl.program.stackSize f), ⟨⟨g, pc + 1, base', top, vr'⟩, vs⟩⟩) fun c => step c
      exact Ahead.forth goAll first (.goes (.step go4.choose_spec.1 go4.choose_spec.2) .refl rel)
  | @rc g pc base' top vr' lr vs e e' k entry frames low h rc regs link framed drop next backs back slow saves seven ret gap calm' rest _ih =>
    intro s m f base value vr up at_ sp matched bytes lows highs lo stack callee _rax calm wl wh v step
    obtain ⟨pcf, at_⟩ := at_
    have sized := set.sized g regs.inRange
    have room := framed.room
    have high := framed.high
    have data := sized.data
    have cap := matched.right.high
    have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
    have facts : (∃ stubs, pl.program.rc = some stubs) ∧ (pl.program.func g).insts[pc].dstV.isSome = false ∧ isCall (pl.program.func g).insts[pc] = true := rc_facts rc
    obtain ⟨⟨stubs, some'⟩, noDst, call⟩ := facts
    have holds {a : Nat} {x : Word} (h : Holds w a x) : Holds s.memory a x := fun k kt => by rw [bytes]; exact h k kt
    obtain ⟨t, go, place, sp1, regs1, vec1, mask1, mem1⟩ := ret_step (pl := pl) (to := ⟨.slow, 10⟩) up matched.right (by rw [sp]; exact holds slow) (by omega) (by omega) backs
    have leaving : (s.leaving pl.program).memory = s.memory.closeFrame (pl.program.stackSize f) := by unfold Mach.leaving; rw [at_]
    rw [leaving] at mem1
    obtain ⟨cb, cl, ch⟩ := close_same s.memory (pl.program.stackSize f)
    rw [← mem1] at cb cl ch
    have matched1 : Matches (m.closeFrame (pl.program.stackSize f)) t.memory := mem1 ▸ matched.close _
    have stack1 : t.memory.frames = pushed base' (pl.program.stackSize g) frames := mem1 ▸ close_pushed stack
    have holds {a : Nat} {x : Word} (h : Holds w a x) : Holds t.memory a x := fun k kt => by rw [cb, bytes]; exact h k kt
    have up1 : Upcoming code l t (savedAroundRc.reverse.map .pop ++ [.pop 7, .ret]) := by
      unfold Upcoming
      rw [place]
      show (code.helpers.slow).drop 10 = _
      rw [set.ours.helpers, some']
      rfl
    obtain ⟨t2, go2, up2, moved2, sp2, regs2⟩ := (pops_run (p := pl.program) (words := words) (full := False) matched1.right (fun r => vget lr.gpr r.toNat) savedAroundRc.reverse (by decide) up1 rfl (by omega)
      (by show _ + 8 * 8 ≤ _; omega) (fun i hi => by rw [show t.sp.toNat + 8 * i = e + 8 + 8 * i by omega]; exact holds (saves i hi))).goes'
    have sp2 : t2.sp.toNat = e + 72 := by rw [sp2]; show _ + 8 * 8 = _; omega
    obtain ⟨t3, go3, up3, moved3, sp3, regs3⟩ := (do_pop (p := pl.program) (words := words) (full := False) (x := vget lr.gpr 7) (by decide) up2
      (by rw [moved2.memory]; exact Holds.load matched1.right (by rw [sp2]; exact holds seven) (by omega) (by omega)) (by decide)).goes'
    have sp3 : t3.sp.toNat = e + 80 := by rw [sp3]; exact (add_nat (n := 8) (by omega)).trans (by omega)
    have mem3 : t3.memory = t.memory := moved3.memory.trans moved2.memory
    obtain ⟨t4, go4, place4, sp4, regs4, vec4, mask4, mem4⟩ := ret_step (pl := pl) (to := ⟨.site g pc, k⟩) up3 (by rw [mem3]; exact matched1.right) (by rw [sp3, mem3]; exact holds ret)
      (by rw [mem3]; omega) (by rw [mem3]; omega) back
    have block3 : t3.place.block = .slow := by rw [moved3.block, moved2.block, place]
    have mem4 : t4.memory = t.memory := by rw [mem4, ← mem3]; unfold Mach.leaving; rw [block3]
    have goAll : (machine pl.program code words l).GoesOn s t4 := ⟨t, go, go2.trans (go3.trans (.step go4 .refl))⟩
    have gprs (r : Nat) (lt : r < 16) : vget t4.gpr r = vget lr.gpr r := by
      by_cases n4 : r = 4
      · subst n4
        apply UInt64.toNat_inj.mp
        rw [framed.spReg]
        show t4.sp.toNat = _
        omega
      have ne : r.toUInt8 ≠ 4 := fun e => n4 (by have := congrArg UInt8.toNat e; simp at this; omega)
      have back : r.toUInt8.toNat = r := by simp; omega
      have a4 := regs4 r.toUInt8 ne
      have a3 := regs3 r.toUInt8 ne
      have a2 := regs2 r.toUInt8 ne
      have a1 := regs1 r.toUInt8 ne
      have total : t4.reg r.toUInt8 = if (7 : UInt8) = r.toUInt8 then vget lr.gpr 7 else if r.toUInt8 ∈ savedAroundRc.reverse then vget lr.gpr r else s.reg r.toUInt8 := by
        rw [a4, a3, a2, a1, back]
      unfold Mach.reg at total
      rw [back] at total
      rw [total]
      split
      · rename_i e7
        have := congrArg UInt8.toNat e7
        rw [back] at this
        rw [← this]; rfl
      · split
        · rfl
        · rename_i n7 no
          have hr : r ∈ calleeSavedGprs := by
            have : ∀ q : Fin 16, q.val = 4 ∨ (7 : UInt8) = q.val.toUInt8 ∨ q.val.toUInt8 ∈ savedAroundRc.reverse ∨ q.val ∈ calleeSavedGprs := by decide
            rcases this ⟨r, lt⟩ with h | h | h | h
            · exact absurd h n4
            · exact absurd h n7
            · exact absurd h no
            · exact h
          exact (callee r hr).trans (link r hr)
    have vecs : SameVecs lr.vec lr.mask t4.vec t4.mask := by
      rw [vec4, mask4, moved3.vec, moved3.mask, moved2.vec, moved2.mask, vec1, mask1]
      exact (calm _ rfl).2
    let junk : Junk := ⟨t4.gpr, t4.vec, t4.mask, fun _ => 0⟩
    have exact_ : pl.clobber junk g (pl.program.func g).insts[pc] lr = { lr with gpr := t4.gpr, vec := t4.vec, mask := t4.mask } :=
      clobber_exact _ _ _ _ (fun r lt _ => gprs r lt) fun _ => vecs
    have bytes4 : t4.memory.byte = w.byte := by rw [mem4, cb, bytes]
    have framed4 : Framed pl g t4.memory e' base' lr := framed.keep data (by rw [mem4]; omega) (by rw [mem4]; omega) fun y _ _ => by rw [bytes4]
    have mir : Mirror pl g (m.closeFrame (pl.program.stackSize f)) e' base' t4 (pl.clobber junk g (pl.program.func g).insts[pc] lr) := by
      rw [exact_]
      exact ⟨rfl, rfl, rfl, framed4.regs rfl rfl (gprs 4 (by decide)) fun _ => gprs 5 (by decide), by rw [mem4]; exact matched1⟩
    have regs' := after_regs (ct := ct) junk h (call_falls call) regs (by rw [← call_same call]; exact noDst)
    have low4 : t4.memory.stackLow = l.memory.stackLow := by rw [mem4]; omega
    have high4 : t4.memory.stackHigh = l.memory.stackHigh := by rw [mem4]; omega
    obtain ⟨ops, site⟩ := next
    have up4 : Upcoming code l t4 [] := by unfold Upcoming; rw [place4]; exact drop
    obtain ⟨t5, go5, rel⟩ := arrive (ct := ct) (K := K) (words := words) (top := top) (vr := vr') (vs := vs) (low := low) up4 (by rw [place4]) site regs' mir (by rw [mem4]; exact stack1)
      (by rw [clobber_entry]; exact rest.moved set wl wh (by omega) (by omega) (by omega) fun y _ _ _ => by rw [bytes4]) (fun a ha => ⟨(calm' a ha).1, (calm' a ha).2.trans vecs⟩) low4 high4
    unfold leaveFrame at step
    dsimp only at step
    simp only [inst, noDst, ite_false, Bool.false_eq_true] at step
    have first := fixed_step (v' := ⟨m.closeFrame (pl.program.stackSize f), ⟨⟨g, pc + 1, base', top, vr'⟩, vs⟩⟩) fun c => step c
    exact Ahead.forth goAll first (.goes (.step go5.choose_spec.1 go5.choose_spec.2) .refl rel)

end Martel.Semantics
