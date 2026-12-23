import Martel.Semantics.Calls.Parameters

namespace Martel.Semantics

open Martel.Ir Martel.Emit

def SameVecs (v : Vector Vec512 32) (m : Vector Word 8) (v' : Vector Vec512 32) (m' : Vector Word 8) : Prop :=
  (∀ r, r < 32 → r ∉ scratchVecs → vget v' r = vget v r) ∧ ∀ r, r < 8 → r ≠ scratchMask → vget m' r = vget m r

theorem SameVecs.refl (v : Vector Vec512 32) (m : Vector Word 8) : SameVecs v m v m := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem SameVecs.trans {a b c : Vector Vec512 32} {x y z : Vector Word 8} (h : SameVecs a x b y) (k : SameVecs b y c z) : SameVecs a x c z :=
  ⟨fun r lt no => (k.1 r lt no).trans (h.1 r lt no), fun r lt no => (k.2 r lt no).trans (h.2 r lt no)⟩

abbrev Low := Option (Vector Vec512 32 × Vector Word 8)

def Calm (K : FnId → Prop) (low : Low) (f : FnId) (v : Vector Vec512 32) (m : Vector Word 8) : Prop :=
  ∀ a, low = some a → K f ∧ SameVecs a.1 a.2 v m

structure Ours (pl : Placement) (code : Code) : Prop where
  allocations : code.allocations = pl.allocations
  entry : ∀ f, code.entry f = entryOps (pl.program.func f) (pl.alloc f)
  site : ∀ f pc, code.site f pc = siteOps pl.program.rc (pl.program.func f) (pl.alloc f) pc
  helpers : code.helpers = martelHelpers pl.program.rc

def pushed (base size : Nat) (frames : List (Nat × Nat)) : List (Nat × Nat) := if size == 0 then frames else (base, base + size) :: frames

structure Resumes (pl : Placement) (code : Code) (words : ReturnWords) (l : Launch) (g : FnId) (pc k n : Nat) : Prop where
  rest : (code.ops l.main (.site g pc)).drop k =
    dropArguments n ++ (resultOps (pl.program.func g) (pl.alloc g) pc (arrGetD (pl.program.func g).insts pc .fence).dstV).1
  next : ∃ ops, code.site g pc = some (ops, (resultOps (pl.program.func g) (pl.alloc g) pc (arrGetD (pl.program.func g).insts pc .fence).dstV).2)
  back : words.place (words.word ⟨.site g pc, k⟩) = some ⟨.site g pc, k⟩
  most : outgoingBytes n ≤ outgoingBytes (mostArguments pl.program)

section
variable (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch)

inductive Chain (w : Memory) : List (Frame Virtual) → Nat → Nat → Vector Word 16 → List (Nat × Nat) → Low → Prop where
  | nil {e entry} : Holds w e (words.word ⟨.start, 1⟩) → e + 8 = l.stackTop → Chain w [] e l.stackTop entry l.memory.frames none
  | call {g pc base top vr lr vs e e' n k entry frames low} (h : pc < (pl.program.func g).insts.size) :
      isCall (pl.program.func g).insts[pc] = true → isRcCall pl.program.rc (pl.program.func g).insts[pc] = false → Regs pl ct g pc vr lr →
      (∀ r ∈ calleeSavedGprs, vget entry r = vget lr.gpr r) →
      Framed pl g w e' base lr → Resumes pl code words l g pc k n → Holds w e (words.word ⟨.site g pc, k⟩) → e + 8 + outgoingBytes n = base →
      (∀ a, low = some a → K g) → Chain w vs e' top lr.entry frames low →
      Chain w (⟨g, pc, base, top, vr⟩ :: vs) e base entry (pushed base (pl.program.stackSize g) frames) low
  | rc {g pc base top vr lr vs e e' k entry frames low} (h : pc < (pl.program.func g).insts.size) :
      isRcCall pl.program.rc (pl.program.func g).insts[pc] = true → Regs pl ct g pc vr lr →
      (∀ r ∈ calleeSavedGprs, vget entry r = vget lr.gpr r) →
      Framed pl g w e' base lr → (code.ops l.main (.site g pc)).drop k = [] → (∃ ops, code.site g pc = some (ops, pc + 1)) →
      words.place (words.word ⟨.slow, 10⟩) = some ⟨.slow, 10⟩ → words.place (words.word ⟨.site g pc, k⟩) = some ⟨.site g pc, k⟩ →
      Holds w e (words.word ⟨.slow, 10⟩) →
      (∀ i, ∀ h : i < 8, Holds w (e + 8 + 8 * i) (vget lr.gpr (savedAroundRc.reverse[i]'h).toNat)) → Holds w (e + 72) (vget lr.gpr 7) →
      Holds w (e + 80) (words.word ⟨.site g pc, k⟩) → e + 88 = base →
      Calm K low g lr.vec lr.mask → Chain w vs e' top lr.entry frames low →
      Chain w (⟨g, pc, base, top, vr⟩ :: vs) e base entry (pushed base (pl.program.stackSize g) frames) (some (lr.vec, lr.mask))

structure Here (m : Memory) (f : FnId) (pc base top : Nat) (vr : Virtual) (vs : List (Frame Virtual)) (s : Mach) (lr : Located) (e : Nat)
    (frames : List (Nat × Nat)) (low : Low) : Prop where
  regs : Regs pl ct f pc vr lr
  gpr : s.gpr = lr.gpr
  vec : s.vec = lr.vec
  mask : s.mask = lr.mask
  framed : Framed pl f s.memory e base lr
  matched : Matches m s.memory
  stack : s.memory.frames = pushed base (pl.program.stackSize f) frames
  chain : Chain pl ct K code words l s.memory vs e top lr.entry frames low
  calm : Calm K low f s.vec s.mask
  lows : s.memory.stackLow = l.memory.stackLow
  highs : s.memory.stackHigh = l.memory.stackHigh

inductive Rel : State Virtual → Mach → Prop where
  | mk {m f pc base top vr vs s lr e frames low} : Here pl ct K code words l m f pc base top vr vs s lr e frames low → s.place = ⟨.site f pc, 0⟩ →
      Rel ⟨m, ⟨⟨f, pc, base, top, vr⟩, vs⟩⟩ s
end

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem size_base : pl.program.stackSize f ≤ pl.base f := by
  unfold Program.stackSize Placement.base IrFunc.slotBase alignUp
  omega

theorem mem_pushed {base size : Nat} {frames : List (Nat × Nat)} {fr : Nat × Nat} (h : fr ∈ pushed base size frames) : fr = (base, base + size) ∨ fr ∈ frames := by
  unfold pushed at h
  split at h
  · exact .inr h
  · exact List.mem_cons.mp h

theorem Memory.push_frames (w : Memory) (base size : Nat) : (w.push base size).frames = pushed base size w.frames := by
  unfold Memory.push pushed
  split <;> rfl

theorem Framed.keep {w w' : Memory} {e sp : Nat} {lr : Located} (h : Framed pl f w e sp lr) (data : pl.base f ≤ pl.bytes f) (low : w'.stackLow = w.stackLow) (high : w'.stackHigh = w.stackHigh)
    (same : ∀ y, sp + pl.base f ≤ y → y < e + 8 → w'.byte y = w.byte y) : Framed pl f w' e sp lr := by
  have room := h.room
  have link : pl.fp f = true → pl.link f = 8 := fun h => ite_eq_left h
  have end_ := pl.slot_end (f := f)
  refine ⟨by rw [low]; exact h.low, by rw [high]; exact h.high, h.align, h.room, h.exact, h.tight, h.count, fun i lt k kt => ?_, fun i lt k kt => ?_, fun fp => ⟨fun k kt => ?_, (h.base fp).2⟩, h.spReg⟩
  · rw [same _ (by omega) (by omega)]; exact h.slots i lt k kt
  · rw [same _ (by omega) (by omega)]; exact h.saves i lt k kt
  · have := link fp
    rw [same _ (by omega) (by omega)]; exact (h.base fp).1 k kt

theorem Chain.above {w : Memory} {vs e top entry frames low} (_sized : ∀ f : FnId, f.toNat < pl.program.funcs.size → Sized pl f) (good : GoodLaunch l)
    (h : Chain pl ct K code words l w vs e top entry frames low) : ∀ fr ∈ frames, e + 8 ≤ fr.1 := by
  induction h with
  | nil _ e8 => exact fun fr mem => e8 ▸ (good.frames fr mem).1
  | call _ _ _ _regs _ framed _ _ gap _ _ ih =>
    intro fr mem
    have := framed.room
    rcases mem_pushed mem with rfl | mem
    · dsimp only; omega
    · have := ih fr mem; omega
  | rc _ _ _ _ framed _ _ _ _ _ _ _ _ gap _ _ ih =>
    intro fr mem
    have := framed.room
    rcases mem_pushed mem with rfl | mem
    · dsimp only; omega
    · have := ih fr mem; omega

theorem Chain.gap {w : Memory} {vs e top entry frames low} (h : Chain pl ct K code words l w vs e top entry frames low) :
    e + 8 ≤ top ∧ top ≤ e + 88 + outgoingBytes (mostArguments pl.program) := by
  cases h with
  | nil _ e8 => omega
  | call _ _ _ _ _ _ res _ gap _ _ => have := res.most; omega
  | rc _ _ _ _ _ _ _ _ _ _ _ _ _ gap _ _ => omega

theorem Chain.high {w : Memory} {vs e top entry frames low} (good : GoodLaunch l) (same : w.stackHigh = l.memory.stackHigh)
    (h : Chain pl ct K code words l w vs e top entry frames low) : top ≤ w.stackHigh := by
  cases h with
  | nil _ e8 => rw [same]; exact good.top.2.2.1
  | call _ _ _ _ _ framed _ _ _ _ _ => have := framed.high; have := framed.room; omega
  | rc _ _ _ _ framed => have := framed.high; have := framed.room; omega

theorem Chain.keep {w w' : Memory} {vs e top entry frames low} (sized : ∀ f : FnId, f.toNat < pl.program.funcs.size → Sized pl f) (good : GoodLaunch l)
    (top_ : l.stackTop ≤ w.stackHigh) (h : Chain pl ct K code words l w vs e top entry frames low) (lows : w'.stackLow = w.stackLow) (highs : w'.stackHigh = w.stackHigh)
    (same : ∀ y, e ≤ y → y < w.stackHigh → ¬InFrames frames y → w'.byte y = w.byte y) : Chain pl ct K code words l w' vs e top entry frames low := by
  have clear {frames : List (Nat × Nat)} {base size y n : Nat} (above : ∀ fr ∈ frames, n ≤ fr.1) (past : base + size ≤ y ∨ y < base) (below : y < n) :
      ¬InFrames (pushed base size frames) y := by
    rintro ⟨fr, mem, lo, hi⟩
    rcases mem_pushed mem with rfl | mem
    · dsimp only at lo hi; omega
    · have := above fr mem; omega
  have deeper {frames : List (Nat × Nat)} {base size y : Nat} (past : base + size ≤ y) (no : ¬InFrames frames y) : ¬InFrames (pushed base size frames) y := by
    rintro ⟨fr, mem, lo, hi⟩
    rcases mem_pushed mem with rfl | mem
    · dsimp only at lo hi; omega
    · exact no ⟨fr, mem, lo, hi⟩
  induction h with
  | nil ret e8 =>
    refine .nil (fun k lt => ?_) e8
    rw [same _ (by omega) ?_ ?_]
    · exact ret k lt
    · rename_i e _
      omega
    · rintro ⟨fr, mem, lo, _hi⟩
      have := (good.frames fr mem).1
      omega
  | @call g pc base top vr lr vs e e' n k entry frames low h call plain regs link framed res ret gap quiet rest ih =>
    have room := framed.room
    have high := framed.high
    have sz := sized g regs.inRange
    have data := sz.data
    have small := size_base (pl := pl) (f := g)
    have above := rest.above sized good
    refine .call h call plain regs link (framed.keep data lows highs fun y lo hi => same y (by omega) (by omega) (clear above (.inl (by omega)) hi)) res (fun k lt => ?_) gap quiet
      (ih fun y lo hi no => same y (by omega) hi (deeper (by omega) no))
    rw [same _ (by omega) (by omega) (clear above (.inr (by omega)) (by omega))]
    exact ret k lt
  | @rc g pc base top vr lr vs e e' k entry frames low h rc regs link framed drop next backs back slow saves seven ret gap calm rest ih =>
    have room := framed.room
    have high := framed.high
    have sz := sized g regs.inRange
    have data := sz.data
    have small := size_base (pl := pl) (f := g)
    have above := rest.above sized good
    have here {a : Nat} {x : Word} (lo : e ≤ a) (hi : a + 8 ≤ base) (h : Holds w a x) : Holds w' a x := fun k lt => by
      rw [same _ (by omega) (by omega) (clear above (.inr (by omega)) (by omega))]
      exact h k lt
    exact .rc h rc regs link (framed.keep data lows highs fun y lo hi => same y (by omega) (by omega) (clear above (.inl (by omega)) hi)) drop next backs back
      (here (by omega) (by omega) slow) (fun i lt => here (by omega) (by omega) (saves i lt)) (here (by omega) (by omega) seven) (here (by omega) (by omega) ret) gap calm
      (ih fun y lo hi no => same y (by omega) hi (deeper (by omega) no))

end Martel.Semantics
