import Martel.Semantics.Calls.Stack
import Martel.Semantics.Calls.Simulate
import Martel.Semantics.Preserve.Runs

namespace Martel.Semantics

open Martel.Ir

theorem reg_setReg (s : Mach) (d r : UInt8) (w : Word) (h : d.toNat < 16) : (s.setReg d w).reg r = if d = r then w else s.reg r := by
  unfold Mach.setReg Mach.reg
  by_cases e : d = r
  · rw [ite_eq_left e, ← e]; exact vget_vset_eq _ _ _ h
  · rw [ite_eq_right e]; exact vget_vset_ne _ _ fun same => e (UInt8.toNat_inj.mp same)

theorem sp_reg (s : Mach) : s.sp = s.reg 4 := rfl

theorem sub_nat {a : Word} {n : Nat} (h : n ≤ a.toNat) : (a - n.toUInt64).toNat = a.toNat - n := by
  have := a.toNat_lt
  have e : n.toUInt64.toNat = n := by simp; omega
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [e]; exact h)), e]

theorem add_nat {a : Word} {n : Nat} (h : a.toNat + n < 2 ^ 64) : (a + n.toUInt64).toNat = a.toNat + n := by
  have e : n.toUInt64.toNat = n := by simp; omega
  rw [UInt64.toNat_add, e, Nat.mod_eq_of_lt h]

section
variable (p : Program) (code : Code) (words : ReturnWords) (l : Launch)

def Upcoming (s : Mach) (ops : List Op) : Prop := (code.ops l.main s.place.block).drop s.place.at_ = ops

def Mach.on (s : Mach) : Mach := s.go s.place.block (s.place.at_ + 1)

inductive Does (s : Mach) (full : Prop) (Q : Mach → Prop) : Prop where
  | stops : full → (machine p code words l).StopsWith s (.exhausted .stack) → Does s full Q
  | goes {t} : (machine p code words l).Goes s t → Q t → Does s full Q
end

variable {p : Program} {code : Code} {words : ReturnWords} {l : Launch}

theorem Upcoming.step {s : Mach} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest)) (c : Choice) :
    (machine p code words l).step c s = s.exec p words op := by
  have : (code.ops l.main s.place.block)[s.place.at_]? = some op := by
    rw [← List.head?_drop, h]; rfl
  show Mach.step p code words l.main c s = _
  unfold Mach.step
  rw [this]

theorem Upcoming.ended {s : Mach} (h : Upcoming code l s []) : (code.ops l.main s.place.block)[s.place.at_]? = none := by
  rw [← List.head?_drop, h]; rfl

theorem Upcoming.op {s : Mach} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest)) :
    (code.ops l.main s.place.block)[s.place.at_]? = some op := by
  rw [← List.head?_drop, h]; rfl

theorem Upcoming.next {s : Mach} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest)) {t : Mach}
    (place : t.place = ⟨s.place.block, s.place.at_ + 1⟩) : Upcoming code l t rest := by
  unfold Upcoming at *
  rw [place]
  show (code.ops l.main s.place.block).drop (s.place.at_ + 1) = rest
  rw [← List.tail_drop, h]
  rfl

theorem Does.bind {s : Mach} {full : Prop} {Q R : Mach → Prop} (h : Does p code words l s full Q) (k : ∀ t, Q t → Does p code words l t full R) :
    Does p code words l s full R := by
  cases h with
  | stops f h => exact .stops f h
  | goes go q => cases k _ q with
    | stops f h => exact .stops f (go.stops h)
    | goes go' r => exact .goes (go.trans go') r

theorem Does.pure {s : Mach} {full : Prop} {Q : Mach → Prop} (h : Q s) : Does p code words l s full Q := .goes .refl h

theorem Does.mono {s : Mach} {full : Prop} {Q R : Mach → Prop} (h : Does p code words l s full Q) (k : ∀ t, Q t → R t) :
    Does p code words l s full R := h.bind fun t q => .pure (k t q)

theorem Does.one {s t : Mach} {full : Prop} {Q : Mach → Prop} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest))
    (e : s.exec p words op = .next t) (k : Does p code words l t full Q) : Does p code words l s full Q := by
  have go : (machine p code words l).Goes s t := .step (fun c => (h.step c).trans e) .refl
  cases k with
  | stops f h => exact .stops f (go.stops h)
  | goes go' q => exact .goes (go.trans go') q

theorem Does.full {s : Mach} {full : Prop} {Q : Mach → Prop} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest))
    (e : s.exec p words op = .halt (.exhausted .stack)) (f : full) : Does p code words l s full Q :=
  .stops f ⟨s, .refl, fun c => (h.step c).trans e⟩

structure Quietly (s t : Mach) : Prop where
  vec : t.vec = s.vec
  mask : t.mask = s.mask

structure Moved (s t : Mach) : Prop where
  vec : t.vec = s.vec
  mask : t.mask = s.mask
  memory : t.memory = s.memory
  block : t.place.block = s.place.block

theorem Moved.refl (s : Mach) : Moved s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Moved.trans {s t u : Mach} (h : Moved s t) (k : Moved t u) : Moved s u :=
  ⟨k.vec.trans h.vec, k.mask.trans h.mask, k.memory.trans h.memory, k.block.trans h.block⟩

theorem do_mov {s : Mach} {d r : UInt8} {rest : List Op} (hd : d.toNat < 16) (h : Upcoming code l s (.mov d r :: rest)) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ ∀ x, t.reg x = if d = x then s.reg r else s.reg x :=
  .one h rfl (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, fun x => reg_setReg _ d x _ hd⟩)

theorem do_const {s : Mach} {d : UInt8} {v : I64} {rest : List Op} (hd : d.toNat < 16) (h : Upcoming code l s (.const d v :: rest)) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ ∀ x, t.reg x = if d = x then v.bits else s.reg x :=
  .one h rfl (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, fun x => reg_setReg _ d x _ hd⟩)

theorem do_load {s : Mach} {d b : UInt8} {off : Int} {x : Word} {rest : List Op} (hd : d.toNat < 16) (h : Upcoming code l s (.load d b off :: rest))
    (value : s.memory.whole.load (s.reg b + X86.toU64 off) 8 = some x) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ ∀ y, t.reg y = if d = y then x else s.reg y := by
  refine .one (t := s.on.setReg d x) h ?_ (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, fun y => reg_setReg _ d y _ hd⟩)
  show orBadAddress ((s.memory.whole.load (s.reg b + X86.toU64 off) 8).map _) = _
  rw [value]
  rfl

theorem do_pop {s : Mach} {r : UInt8} {x : Word} {rest : List Op} (hr : r.toNat < 16) (h : Upcoming code l s (.pop r :: rest))
    (value : s.memory.whole.load s.sp 8 = some x) (ne : r ≠ 4) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp = s.sp + 8 ∧ ∀ y, y ≠ 4 → t.reg y = if r = y then x else s.reg y := by
  refine .one (t := (s.on.setReg 4 (s.sp + 8)).setReg r x) h ?_ (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, fun y hy => ?_⟩)
  · show orBadAddress ((s.memory.whole.load s.sp 8).map _) = _
    rw [value]
    rfl
  · rw [sp_reg, reg_setReg _ _ _ _ hr, ite_eq_right ne, reg_setReg _ _ _ _ (by decide), ite_eq_left rfl]
  · rw [reg_setReg _ _ _ _ hr, reg_setReg _ _ _ _ (by decide), ite_eq_right (Ne.symm hy)]
    rfl

theorem do_shrink {s : Mach} {n : Nat} {rest : List Op} (h : Upcoming code l s (.shrink n :: rest)) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp = s.sp + n.toUInt64 ∧ ∀ y, y ≠ 4 → t.reg y = s.reg y :=
  .one h rfl (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, (reg_setReg _ 4 4 _ (by decide)).trans (ite_eq_left rfl),
    fun y hy => (reg_setReg _ 4 y _ (by decide)).trans (ite_eq_right (Ne.symm hy))⟩)

theorem do_lea {s : Mach} {d b : UInt8} {off : Int} {rest : List Op} (hd : d.toNat < 16) (h : Upcoming code l s (.lea d b off :: rest)) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ ∀ y, t.reg y = if d = y then s.reg b + X86.toU64 off else s.reg y :=
  .one h rfl (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, fun x => reg_setReg _ d x _ hd⟩)

theorem lower_next {s : Mach} {n : Nat} (room : s.memory.stackLow + n ≤ s.sp.toNat) (k : Mach → Reached Mach) :
    s.lower n k = k (s.setReg 4 (s.sp - n.toUInt64)) := by
  unfold Mach.lower
  rw [ite_eq_right (by omega)]

theorem lower_full {s : Mach} {n : Nat} (no : s.sp.toNat < s.memory.stackLow + n) (k : Mach → Reached Mach) :
    s.lower n k = .halt (.exhausted .stack) := ite_eq_left no

theorem do_lower {s : Mach} {n : Nat} {op : Op} {rest : List Op} (h : Upcoming code l s (op :: rest)) (e : s.exec p words op = s.on.lower n .next)
    {full : Prop} (f : s.sp.toNat < s.memory.stackLow + n → full) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ t.sp.toNat = s.sp.toNat - n ∧ s.memory.stackLow + n ≤ s.sp.toNat ∧
      ∀ y, y ≠ 4 → t.reg y = s.reg y := by
  by_cases room : s.memory.stackLow + n ≤ s.sp.toNat
  · refine .one (t := s.on.setReg 4 (s.sp - n.toUInt64)) h (e.trans (lower_next (s := s.on) room _)) (.pure ⟨h.next rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, room, fun y hy =>
      (reg_setReg _ 4 y _ (by decide)).trans (ite_eq_right (Ne.symm hy))⟩)
    rw [sp_reg, reg_setReg _ 4 4 _ (by decide), ite_eq_left rfl]
    exact sub_nat (by omega)
  · exact .full h (e.trans (lower_full (s := s.on) (Nat.lt_of_not_le room) _)) (f (by omega))

def Beyond (a n : Nat) (w w' : Memory) : Prop := ∀ y, w.InStack y → (y < a ∨ a + n ≤ y) → w'.byte y = w.byte y

structure Stored' (m : Memory) (s t : Mach) (a : Nat) (x : Word) : Prop where
  matched : Matches m t.memory
  holds : Holds t.memory a x
  beyond : Beyond a 8 s.memory t.memory

theorem same_stack {m w w' : Memory} (e : Matches m w) (e' : Matches m w') : w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh ∧ w'.frames = w.frames :=
  ⟨e'.low.symm.trans e.low, e'.high.symm.trans e.high, e'.frames.symm.trans e.frames⟩

theorem do_store {m : Memory} {s : Mach} {b r : UInt8} {off : Int} {a : Nat} {rest : List Op} (h : Upcoming code l s (.store b off r :: rest))
    (e : Matches m s.memory) (place : (s.reg b + X86.toU64 off).toNat = a) (lo : s.memory.stackLow ≤ a) (hi : a + 8 ≤ s.memory.stackHigh)
    (dead : ∀ y, a ≤ y → y < a + 8 → ¬InFrames s.memory.frames y) {full : Prop} :
    Does p code words l s full fun t => Upcoming code l t rest ∧ t.gpr = s.gpr ∧ t.vec = s.vec ∧ t.mask = s.mask ∧ t.place.block = s.place.block ∧
      Stored' m s t a (s.reg r) := by
  subst place
  obtain ⟨w', put, e', holds, beyond⟩ := e.put_dead (s.reg r) lo hi dead
  refine .one (t := { s.on with memory := w' }) h ?_ (.pure ⟨h.next rfl, rfl, rfl, rfl, rfl, e', holds, beyond⟩)
  show orBadAddress ((s.memory.put (s.reg b + X86.toU64 off) 8 (s.reg r)).map _) = _
  rw [put]
  rfl

theorem push_runs {m : Memory} {s : Mach} (x : Word) (k : Mach → Reached Mach) (e : Matches m s.memory) (hi : s.sp.toNat ≤ s.memory.stackHigh)
    (dead : ∀ y, y < s.sp.toNat → ¬InFrames s.memory.frames y) :
    (s.push x k = .halt (.exhausted .stack) ∧ s.sp.toNat < s.memory.stackLow + 8) ∨
      ∃ t, s.push x k = k t ∧ s.memory.stackLow + 8 ≤ s.sp.toNat ∧ t.sp.toNat = s.sp.toNat - 8 ∧ (∀ y, y ≠ 4 → t.reg y = s.reg y) ∧ t.vec = s.vec ∧ t.mask = s.mask ∧
        t.place = s.place ∧ Stored' m s t (s.sp.toNat - 8) x := by
  unfold Mach.push
  by_cases room : s.memory.stackLow + 8 ≤ s.sp.toNat
  · refine .inr ?_
    rw [lower_next room]
    have sp : (s.setReg 4 (s.sp - (8 : Nat).toUInt64)).sp = s.sp - (8 : Nat).toUInt64 := (reg_setReg _ 4 4 _ (by decide)).trans (ite_eq_left rfl)
    have at_ : (s.sp - (8 : Nat).toUInt64).toNat = s.sp.toNat - 8 := sub_nat (by omega)
    obtain ⟨w', put, e', holds, beyond⟩ := e.put_dead (a := s.sp - (8 : Nat).toUInt64) x (by omega) (by omega) fun y _ hy => dead y (by omega)
    refine ⟨{ s.setReg 4 (s.sp - (8 : Nat).toUInt64) with memory := w' }, ?_, room, (congrArg UInt64.toNat sp).trans at_, fun y hy =>
      (reg_setReg _ 4 y _ (by decide)).trans (ite_eq_right (Ne.symm hy)), rfl, rfl, rfl, e', at_ ▸ holds, at_ ▸ beyond⟩
    rw [sp, show (s.setReg 4 (s.sp - (8 : Nat).toUInt64)).memory = s.memory from rfl, put]
  · exact .inl ⟨lower_full (by omega) _, by omega⟩

theorem do_push {m : Memory} {s : Mach} {r : UInt8} {rest : List Op} (h : Upcoming code l s (.push r :: rest)) (e : Matches m s.memory)
    (hi : s.sp.toNat ≤ s.memory.stackHigh) (dead : ∀ y, y < s.sp.toNat → ¬InFrames s.memory.frames y) {full : Prop}
    (f : s.sp.toNat < s.memory.stackLow + 8 → full) :
    Does p code words l s full fun t => Upcoming code l t rest ∧ s.memory.stackLow + 8 ≤ s.sp.toNat ∧ t.sp.toNat = s.sp.toNat - 8 ∧
      (∀ y, y ≠ 4 → t.reg y = s.reg y) ∧ t.vec = s.vec ∧ t.mask = s.mask ∧ t.place.block = s.place.block ∧ Stored' m s t (s.sp.toNat - 8) (s.reg r) := by
  have go : s.exec p words (.push r) = s.on.push (s.reg r) .next := rfl
  rcases push_runs (s := s.on) (s.reg r) .next e hi dead with ⟨stop, no⟩ | ⟨t, next, room, sp, regs, vec, mask, place, stored⟩
  · exact .full h (go.trans stop) (f no)
  · exact .one h (go.trans next) (.pure ⟨h.next (place.trans rfl), room, sp, regs, vec, mask, by rw [place]; rfl, ⟨stored.matched, stored.holds, stored.beyond⟩⟩)

theorem Holds.beyond {w w' : Memory} {a b n : Nat} {x : Word} (h : Holds w a x) (keep : Beyond b n w w') (lo : w.stackLow ≤ a) (hi : a + 8 ≤ w.stackHigh)
    (apart : a + 8 ≤ b ∨ b + n ≤ a) : Holds w' a x := fun k lt => by
  rw [keep (a + k) ⟨by omega, by omega⟩ (by omega)]
  exact h k lt

end Martel.Semantics
