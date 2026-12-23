import Martel.Semantics.Calls.Entered

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem read_word {read : ReadReg} {v : VReg} {x : Word} (h : readWord read v = .ok x) : read v = .ok (.word x) := by
  unfold readWord at h
  cases e : read v with
  | error e' => rw [e] at h; cases h
  | ok y =>
    rw [e] at h
    cases y with
    | word w => cases h; rfl
    | vec _ | mask _ => cases h

theorem bind_ok {α β : Type} {a : Eval α} {f : α → Eval β} {y : β} (h : a >>= f = .ok y) : ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a with
  | error e => cases h
  | ok x => exact ⟨x, rfl, h⟩

theorem getD_push {xs : Array Word} {x : Word} {k : Nat} : arrGetD (xs.push x) k 0 = if k = xs.size then x else arrGetD xs k 0 := by
  unfold arrGetD
  grind

theorem readArgs_spec {read : ReadReg} (args : CallArgs) : ∀ (n i : Nat) (acc : Array Word) {xs : Array Word}, readArgs read args i n acc = .ok xs →
    xs.size = acc.size + n ∧ (∀ k, k < acc.size → arrGetD xs k 0 = arrGetD acc k 0) ∧
      ∀ k, k < n → (arrGetD args (i + k) (VReg.none, .gpr)).1 ∈ argReads args i n ∧
        read (arrGetD args (i + k) (VReg.none, .gpr)).1 = .ok (.word (arrGetD xs (acc.size + k) 0))
  | 0, _, _, _, h => by cases h; exact ⟨rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1, i, acc, xs, h => by
    unfold readArgs at h
    split at h
    · rename_i lt
      obtain ⟨w, hw, h⟩ := bind_ok h
      obtain ⟨size, old, new⟩ := readArgs_spec args n (i + 1) (acc.push w) h
      rw [Array.size_push] at size old new
      have reads : argReads args i (n + 1) = args[i].1 :: argReads args (i + 1) n := by rw [argReads, dite_eq_left lt]
      refine ⟨by omega, fun k hk => (old k (by omega)).trans ((getD_push).trans (ite_eq_right (by omega))), fun k hk => ?_⟩
      rw [reads]
      cases k with
      | zero =>
        have : arrGetD args (i + 0) (VReg.none, .gpr) = args[i] := by unfold arrGetD; rw [dite_eq_left (by omega)]; rfl
        rw [this, old _ (by omega), getD_push, ite_eq_left (by omega)]
        exact ⟨List.mem_cons_self, read_word hw⟩
      | succ k =>
        obtain ⟨mem, val⟩ := new k (by omega)
        rw [show i + 1 + k = i + (k + 1) by omega] at mem val
        rw [show acc.size + 1 + k = acc.size + (k + 1) by omega] at val
        exact ⟨List.mem_cons_of_mem _ mem, val⟩
    · cases h

theorem read_class {lr : Located} {v : VReg} {x : Word} (h : pl.read f lr v = .ok (.word x)) : vregClass (pl.program.func f) v = .gpr := by
  unfold Placement.read at h
  cases cls : vregClass (pl.program.func f) v with
  | gpr => rfl
  | vec =>
    rw [cls] at h
    cases loc : pl.loc f v with
    | reg r => rw [loc] at h; cases h
    | spill off =>
      rw [loc] at h
      obtain ⟨_, _, h⟩ := bind_ok h
      cases h
  | mask =>
    rw [cls] at h
    cases loc : pl.loc f v with
    | reg r => rw [loc] at h; cases h
    | spill off =>
      rw [loc] at h
      obtain ⟨_, _, h⟩ := bind_ok h
      cases h

section
variable {m : Memory} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem Here.reads (here : Here pl ct K code words l m f pc base top vr vs s lr e frames low) (h : pc < (pl.program.func f).insts.size) {v : VReg} {x : Val}
    (mem : v ∈ instReads (pl.program.func f).callArgs (pl.program.func f).insts[pc]) (read : vr.read v = .ok x) :
    pl.read f lr v = .ok x ∧ Place pl f v (codeCells (codeOf (pl.cells f) v)) := by
  have good := ct.good f here.regs.inRange
  have own := (flow good h here.regs.clean).2.2 v mem
  refine ⟨here.regs.agrees v x own ?_, place_of good.located own.usable⟩
  unfold Virtual.read at read
  split at read
  · rename_i e; cases read; exact e
  · cases read

theorem Here.at_ (here : Here pl ct K code words l m f pc base top vr vs s lr e frames low) (h : pc < (pl.program.func f).insts.size) {v : VReg} {x : Word}
    (mem : v ∈ instReads (pl.program.func f).callArgs (pl.program.func f).insts[pc]) (read : vr.read v = .ok (.word x)) :
    At s.reg s.memory s.sp.toNat (locOf (pl.alloc f) v) x := by
  obtain ⟨read', place⟩ := here.reads h mem read
  have cls := read_class read'
  have fits := place_fits place cls
  have framed := here.framed
  have content := (content_read here.matched.right place cls framed.low (by have := framed.room; have := framed.high; omega) framed.slots).mpr read'
  have sp : s.sp.toNat = base := by rw [← framed.spReg, ← here.gpr]; rfl
  rw [sp]
  have gpr := here.gpr
  change Fits _ _ _ (locOf (pl.alloc f) v) at fits
  change Content _ _ _ (locOf (pl.alloc f) v) x at content
  cases loc : locOf (pl.alloc f) v with
  | reg r => rw [loc] at fits content; exact ⟨by rw [← content]; unfold Mach.reg; rw [gpr], fits.1⟩
  | spill off =>
    rw [loc] at fits content
    exact ⟨content, by have := fits.2; have := framed.room; have := framed.high; omega⟩

theorem Here.dead (here : Here pl ct K code words l m f pc base top vr vs s lr e frames low) (set : Setting pl K code words l) :
    s.sp.toNat = base ∧ ∀ y, y < base → ¬InFrames s.memory.frames y := by
  have above := here.chain.above set.sized set.good
  refine ⟨by rw [← here.framed.spReg, ← here.gpr]; rfl, ?_⟩
  rw [here.stack]
  rintro y lt ⟨fr, mem, lo, _⟩
  have := here.framed.room
  rcases mem_pushed mem with rfl | mem
  · dsimp only at lo; omega
  · have := above fr mem; omega

theorem Here.arguments (here : Here pl ct K code words l m f pc base top vr vs s lr e frames low) (h : pc < (pl.program.func f).insts.size) {start : UInt32} {len : UInt8} {xs : Array Word}
    (mem : ∀ v ∈ argReads (pl.program.func f).callArgs start.toNat len.toNat, v ∈ instReads (pl.program.func f).callArgs (pl.program.func f).insts[pc])
    (read : readArgs vr.read (pl.program.func f).callArgs start.toNat len.toNat #[] = .ok xs) :
    xs.size = len.toNat ∧ (argumentsOf (pl.program.func f) start len).length = len.toNat ∧
      ∀ i, ∀ hi : i < (argumentsOf (pl.program.func f) start len).length,
        At s.reg s.memory s.sp.toNat (locOf (pl.alloc f) (argumentsOf (pl.program.func f) start len)[i]) (arrGetD xs i 0) := by
  obtain ⟨size, _, each⟩ := readArgs_spec _ _ _ _ read
  have count : (argumentsOf (pl.program.func f) start len).length = len.toNat := by simp [argumentsOf]
  refine ⟨by simpa using size, count, fun i hi => ?_⟩
  obtain ⟨mem', val⟩ := each i (by omega)
  have := here.at_ h (mem _ mem') val
  simpa [argumentsOf] using this
end

theorem Same.above {w w' : Memory} {lo hi : Nat} (h : Same w w' lo hi) : ∀ y, w.InStack y → hi ≤ y → w'.byte y = w.byte y := fun y iny le => h.bytes y iny (.inr le)

structure Returning (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch) (m : Memory) (g : FnId) (pc base top : Nat) (vr : Virtual)
    (vs : List (Frame Virtual)) (s t u : Mach) (frames : List (Nat × Nat)) (low : Low) (n : Nat) : Prop where
  sp : u.sp.toNat + 8 + outgoingBytes n = base
  floor : u.memory.stackLow ≤ u.sp.toNat
  align : u.sp.toNat % 8 = 0
  matched : Matches m u.memory
  stack : u.memory.frames = pushed base (pl.program.stackSize g) frames
  chain : Chain pl ct K code words l u.memory (⟨g, pc, base, top, vr⟩ :: vs) u.sp.toNat base u.gpr (pushed base (pl.program.stackSize g) frames) low
  regs : ∀ y, y ≠ 4 → u.reg y = t.reg y
  vec : u.vec = s.vec
  mask : u.mask = s.mask
  lows : u.memory.stackLow = l.memory.stackLow
  highs : u.memory.stackHigh = l.memory.stackHigh
  base_ : base ≤ u.memory.stackHigh
  beyond : Beyond u.sp.toNat 8 t.memory u.memory

theorem push_return (set : Setting pl K code words l) {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s t : Mach} {lr : Located} {e : Nat}
    {frames : List (Nat × Nat)} {low : Low} (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (call : isCall (pl.program.func g).insts[pc] = true) (plain : isRcCall pl.program.rc (pl.program.func g).insts[pc] = false) {op : Op} {n : Nat} {ops : List Op}
    (up : Upcoming code l t (op :: (dropArguments n ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1))) (ret : op.returns = true)
    (block : t.place.block = .site g pc) (site : code.site g pc = some (ops, (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).2))
    (matched : Matches m t.memory) (same : Same s.memory t.memory t.sp.toNat base) (sp : t.sp.toNat + outgoingBytes n = base)
    (regs : ∀ y : UInt8, y.toNat ∈ calleeSavedGprs → t.reg y = s.reg y) (vec : t.vec = s.vec) (mask : t.mask = s.mask) (quiet : ∀ a, low = some a → K g)
    (most : outgoingBytes n ≤ outgoingBytes (mostArguments pl.program)) (target : Spot)
    (exec : t.exec pl.program words op = t.on.push (words.word ⟨.site g pc, t.place.at_ + 1⟩) fun s => .next (s.go target 0)) :
    Does pl.program code words l t (base < l.memory.stackLow + outgoingBytes n + 8) fun u => u.place = ⟨target, 0⟩ ∧ Returning pl ct K code words l m g pc base top vr vs s t u frames low n := by
  obtain ⟨sps, dead⟩ := here.dead set
  have sized := set.sized g here.regs.inRange
  have framed := here.framed
  have room := framed.room
  have high := framed.high
  have data := sized.data
  have _cap := here.matched.right.high
  obtain ⟨low1, high1, frames1⟩ := same_stack here.matched matched
  have lows := here.lows
  have highs := here.highs
  have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
  have round : outgoingBytes n % 8 = 0 := by unfold outgoingBytes; omega
  have op' := up.op
  have back := set.distinct t.place.block t.place.at_ op op' ret
  rw [block] at back
  rcases push_runs (m := m) (s := t.on) (words.word ⟨.site g pc, t.place.at_ + 1⟩) (fun s => .next (s.go target 0)) matched (by show t.sp.toNat ≤ t.memory.stackHigh; omega)
      (fun y (lt : y < t.sp.toNat) => by show ¬InFrames t.memory.frames y; rw [frames1]; exact dead y (by omega)) with ⟨stop, no⟩ | ⟨u, next, room', spu, regsu, vecu, masku, _, stored⟩
  · refine .full up (exec.trans stop) ?_
    change t.sp.toNat < t.memory.stackLow + 8 at no
    omega
  have e1 : t.on.sp = t.sp := rfl
  have e2 : t.on.memory = t.memory := rfl
  rw [e1] at spu room'
  rw [e2] at room'
  obtain ⟨low2, high2, frames2⟩ := same_stack matched stored.matched
  have align := framed.align
  have above : ∀ y, s.memory.InStack y → base ≤ y → u.memory.byte y = s.memory.byte y := fun y iny le =>
    (stored.beyond y (by unfold Memory.InStack at *; show t.memory.stackLow ≤ y ∧ y < t.memory.stackHigh; omega) (.inr (by rw [e1]; omega))).trans (same.above y iny le)
  have sameSp : u.sp.toNat = t.sp.toNat - 8 := spu
  refine .one up (exec.trans next) (.pure ⟨rfl, ?_⟩)
  have holds : Holds u.memory u.sp.toNat (words.word ⟨.site g pc, t.place.at_ + 1⟩) := by rw [sameSp]; exact stored.holds
  refine ⟨by show u.sp.toNat + 8 + _ = _; omega, by show u.memory.stackLow ≤ u.sp.toNat; omega, by show u.sp.toNat % 8 = 0; omega, stored.matched,
    (frames2.trans frames1).trans here.stack, ?_, regsu, vecu.trans vec, masku.trans mask, by show u.memory.stackLow = _; omega, by show u.memory.stackHigh = _; omega,
    by show base ≤ u.memory.stackHigh; omega, by show Beyond u.sp.toNat 8 t.memory u.memory; rw [sameSp]; exact stored.beyond⟩
  refine .call (e' := e) (lr := lr) (n := n) (k := t.place.at_ + 1) h call plain here.regs (fun r hr => ?_) (framed.keep data (by show u.memory.stackLow = _; omega) (by show u.memory.stackHigh = _; omega) fun y lo hi => above y ⟨by have := framed.low; omega, by omega⟩ (by omega))
    ⟨?_, ⟨ops, by rw [inst]; exact site⟩, back, most⟩ holds (by show u.sp.toNat + 8 + _ = _; omega) quiet
    (here.chain.moved set lows highs (by show u.memory.stackLow = _; omega) (by show u.memory.stackHigh = _; omega) (by have := framed.low; omega) fun y iny le _ => above y iny (by omega))
  · have lt := calleeSaved_lt hr
    have back : r.toUInt8.toNat = r := by simp; omega
    have ne : r.toUInt8 ≠ 4 := by rintro e; have := congrArg UInt8.toNat e; rw [back] at this; subst this; exact absurd hr (by decide)
    have := (regsu r.toUInt8 ne).trans (regs r.toUInt8 (by rw [back]; exact hr))
    unfold Mach.reg at this
    rw [back] at this
    exact this.trans (by rw [here.gpr])
  · rw [inst]
    have := (up.next (t := t.on) rfl)
    unfold Upcoming at this
    rw [show t.on.place = ⟨t.place.block, t.place.at_ + 1⟩ from rfl, block] at this
    exact this

theorem Returning.passed {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s t u : Mach} {frames : List (Nat × Nat)} {low : Low} {n : Nat}
    (r : Returning pl ct K code words l m g pc base top vr vs s t u frames low n) (sp : t.sp.toNat + outgoingBytes n = base) (lows : t.memory.stackLow = u.memory.stackLow)
    (highs : t.memory.stackHigh = u.memory.stackHigh) {val : Nat → Word} (passed : Passed t t.sp.toNat n val) : Passed u (u.sp.toNat + 8) n val ∧ u.sp.toNat + 8 + 8 * (n - 6) ≤ u.memory.stackHigh := by
  have big : 8 * (n - 6) ≤ outgoingBytes n := by unfold outgoingBytes; omega
  have spu := r.sp
  have := r.base_
  have := r.floor
  have ne : ∀ i, i < 6 → argReg i ≠ 4 := by decide
  refine ⟨⟨fun i hi six => (r.regs _ (ne i six)).trans (passed.regs i hi six), fun i hi six => ?_⟩, by omega⟩
  have := (passed.stack i hi six).beyond r.beyond (by omega) (by omega) (.inr (by omega))
  rwa [show t.sp.toNat = u.sp.toNat + 8 by omega] at this

end Martel.Semantics
