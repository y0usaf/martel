import Martel.Semantics.Calls.Effects

namespace Martel.Semantics

open Martel.Ir

theorem Memory.byte_none {m : Memory} {a : Nat} (h : ∀ i, ∀ hi : i < m.regions.size, m.regions[i].covers a 1 = false) : m.byte a = 0 := by
  unfold Memory.byte
  split
  · obtain ⟨hi, c⟩ := findRegion_some ‹_›
    rw [h _ hi] at c
    cases c
  · rfl

theorem Matches.byte {m w : Memory} (e : Matches m w) {a : Nat} (live : m.Live a) : m.byte a = w.byte a := by
  by_cases h : ∃ i, ∃ hi : i < m.regions.size, m.regions[i].covers a 1 = true
  · obtain ⟨i, hi, c⟩ := h
    have hw : i < w.regions.size := e.count ▸ hi
    have alike := e.regions i hi hw
    rw [e.left.tidy.byte hi c, e.right.tidy.byte hw (by rwa [Region.covers, ← alike.shape.1, ← alike.shape.2.1])]
    exact alike.bytes a c live
  · have none' : ∀ i, ∀ hi : i < m.regions.size, m.regions[i].covers a 1 = false := fun i hi => by
      simpa using fun c => h ⟨i, hi, c⟩
    rw [m.byte_none none', w.byte_none fun i hi => ?_]
    have alike := e.regions i (e.count.symm ▸ hi) hi
    rw [Region.covers, ← alike.shape.1, ← alike.shape.2.1]
    exact none' i _

theorem Matches.of_bytes {m w : Memory} (left : Sound m) (right : Sound w) (low : m.stackLow = w.stackLow) (high : m.stackHigh = w.stackHigh)
    (frames : m.frames = w.frames) (count : m.regions.size = w.regions.size)
    (shape : ∀ i, ∀ hm : i < m.regions.size, ∀ hw : i < w.regions.size, SameShape m.regions[i] w.regions[i])
    (bytes : ∀ a, m.Live a → m.byte a = w.byte a) : Matches m w :=
  ⟨left, right, low, high, frames, count, fun i hm hw => ⟨shape i hm hw, fun a c live => by
    have s := shape i hm hw
    rw [← left.tidy.byte hm c, ← right.tidy.byte hw (by rwa [Region.covers, ← s.1, ← s.2.1])]
    exact bytes a live⟩⟩

theorem SameShape.symm {r s : Region} (x : SameShape r s) : SameShape s r := ⟨x.1.symm, x.2.1.symm, x.2.2.1.symm, x.2.2.2.symm⟩

structure Filled (m out : Memory) (stale : Nat → UInt8) (a n : Nat) : Prop where
  sound : Sound out
  low : out.stackLow = m.stackLow
  high : out.stackHigh = m.stackHigh
  frames : out.frames = m.frames
  count : out.regions.size = m.regions.size
  shape : ∀ i, ∀ hm : i < out.regions.size, ∀ hw : i < m.regions.size, SameShape out.regions[i] m.regions[i]
  bytes : ∀ y, out.byte y = if a ≤ y ∧ y < a + n then stale y else m.byte y

theorem SameShape.trans {r s t : Region} (x : SameShape r s) (y : SameShape s t) : SameShape r t :=
  ⟨x.1.trans y.1, x.2.1.trans y.2.1, x.2.2.1.trans y.2.2.1, x.2.2.2.trans y.2.2.2⟩

theorem fill_filled (stale : Nat → UInt8) (n : Nat) : ∀ {m : Memory} (a : Nat), Sound m → m.stackLow ≤ a → a + n ≤ m.stackHigh →
    Filled m (m.fill stale a n) stale a n := by
  induction n with
  | zero => exact fun a s _ _ => ⟨s, rfl, rfl, rfl, rfl, fun _ _ _ => .refl _, fun y => by rw [ite_eq_right (by omega)]; rfl⟩
  | succ n ih =>
    intro m a s lo hi
    obtain ⟨i, h, _, cover, enough⟩ := s.stackAt
    have c := cover a 1 lo (by omega)
    unfold Memory.fill
    rw [s.tidy.find h c]
    dsimp only
    have mild := mild_setByte a (stale a)
    obtain ⟨sound, low, high, frames, count, shape, bytes⟩ := ih (m := m.change i (·.setByte a (stale a))) (a + 1) (s.change i mild)
      (Nat.le_succ_of_le lo) (by show a + 1 + n ≤ m.stackHigh; omega)
    refine ⟨sound, low, high, frames, count.trans (amod_size ..), fun j hm hw => ?_, fun y => ?_⟩
    · have hj : j < (m.change i (·.setByte a (stale a))).regions.size := count ▸ hm
      exact (shape j hm hj).trans (change_shape m i mild hj)
    · refine (bytes y).trans ?_
      by_cases rest : a + 1 ≤ y ∧ y < a + 1 + n
      · rw [ite_eq_left rest, ite_eq_left ⟨by omega, by omega⟩]
      · rw [ite_eq_right rest, change_byte s.tidy h mild]
        by_cases cy : m.regions[i].covers y 1 = true
        · rw [ite_eq_left cy, setByte_byte (s.tidy.whole _ (Array.getElem_mem h)) _ _ (Region.covers_iff.mp c).1 (Region.covers_iff.mp cy).1,
            s.tidy.byte h cy]
          by_cases ya : y = a
          · subst ya
            rw [ite_eq_left ⟨rfl, enough y ⟨lo, by omega⟩⟩, ite_eq_left ⟨Nat.le_refl _, by omega⟩]
          · rw [ite_eq_right (fun h => ya h.1), ite_eq_right (by omega)]
        · rw [ite_eq_right cy, ite_eq_right]
          intro inside
          have : y = a := by omega
          exact cy (this ▸ c)

theorem Sound.framed {m : Memory} (s : Sound m) (frames : List (Nat × Nat)) (inside : ∀ frame ∈ frames, m.stackLow ≤ frame.1 ∧ frame.2 ≤ m.stackHigh) :
    Sound { m with frames } := ⟨s.tidy.framed _, s.low, s.high, inside, s.stack⟩

def Memory.push (w : Memory) (base size : Nat) : Memory := if size == 0 then w else { w with frames := (base, base + size) :: w.frames }

theorem Matches.push {m w : Memory} (e : Matches m w) {base size : Nat} (lo : w.stackLow ≤ base) (hi : base + size ≤ w.stackHigh) :
    Matches (m.openFrame w.byte base size) (w.push base size) := by
  unfold Memory.openFrame Memory.push
  split
  · exact e
  · have f := fill_filled w.byte size base e.left (e.low ▸ lo) (e.high ▸ hi)
    have inside : ∀ frame ∈ (base, base + size) :: w.frames, w.stackLow ≤ frame.1 ∧ frame.2 ≤ w.stackHigh := fun frame mem => by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨lo, hi⟩
      · exact e.right.frames frame mem
    refine .of_bytes (f.sound.framed _ ?_) (e.right.framed _ inside) (f.low.trans e.low) (f.high.trans e.high) ?_ (f.count.trans e.count)
      (fun i hm hw => (f.shape i hm (f.count ▸ hm)).trans (e.regions i (f.count ▸ hm) hw).shape) fun a live => ?_
    · rw [f.low, f.high, f.frames, e.low, e.high, e.frames]
      exact inside
    · show _ :: _ = _ :: _
      rw [f.frames, e.frames]
    · refine (f.bytes a).trans ?_
      split
      · rfl
      · rename_i out
        refine e.byte fun ina => ?_
        have := live (by unfold Memory.InStack; rw [show ({ m.fill w.byte base size with frames := _ } : Memory).stackLow = _ from f.low,
          show ({ m.fill w.byte base size with frames := _ } : Memory).stackHigh = _ from f.high]; exact ina)
        obtain ⟨frame, mem, l, u⟩ := this
        rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd ⟨l, u⟩ out
        · exact ⟨frame, f.frames ▸ mem, l, u⟩

theorem InFrames.tail {frames : List (Nat × Nat)} {a : Nat} (h : InFrames frames.tail a) : InFrames frames a := by
  obtain ⟨frame, mem, h⟩ := h
  exact ⟨frame, List.mem_of_mem_tail mem, h⟩

theorem Matches.close {m w : Memory} (e : Matches m w) (size : Nat) : Matches (m.closeFrame size) (w.closeFrame size) := by
  unfold Memory.closeFrame
  split
  · exact e
  · refine ⟨e.left.framed _ fun f mem => e.left.frames f (List.mem_of_mem_tail mem), e.right.framed _ fun f mem => e.right.frames f (List.mem_of_mem_tail mem),
      e.low, e.high, by show m.frames.tail = _; rw [e.frames], e.count, fun i hm hw => ⟨(e.regions i hm hw).shape, fun a c live => ?_⟩⟩
    exact (e.regions i hm hw).bytes a c fun ina => (live ina).tail

theorem wordByte_nat (k : Nat) : ∀ (w : Word), (wordByte w k).toNat = w.toNat / 256 ^ k % 256 := by
  induction k with
  | zero => intro w; simp [wordByte]
  | succ k ih =>
    intro w
    rw [wordByte, ih, UInt64.toNat_shiftRight, Nat.pow_succ', ← Nat.div_div_eq_div_mul, show UInt64.toNat 8 % 64 = 8 from rfl,
      Nat.shiftRight_eq_div_pow]

theorem loadWord_nat (r : Region) : ∀ (n a : Nat), n ≤ 7 → (r.loadWord a (n + 1)).toNat = (r.byte a).toNat + 256 * (r.loadWord (a + 1) n).toNat ∧
    (r.loadWord a n).toNat < 256 ^ n := by
  intro n
  induction n with
  | zero => intro a _; simp [Region.loadWord]
  | succ n ih =>
    intro a le
    have small := (ih a (by omega)).1
    have next := (ih (a + 1) (by omega)).2
    have byte := (r.byte a).toNat_lt
    have bound : (r.loadWord a (n + 1)).toNat < 256 ^ (n + 1) := by rw [small, Nat.pow_succ]; omega
    refine ⟨?_, bound⟩
    have rest : (r.loadWord (a + 1) (n + 1)).toNat < 256 ^ (n + 1) := by
      have := (ih (a + 1) (by omega)).1
      have := (ih (a + 1 + 1) (by omega)).2
      have := (r.byte (a + 1)).toNat_lt
      rw [Nat.pow_succ]; omega
    have top : 256 ^ (n + 1) ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Region.loadWord, UInt64.toNat_or, UInt64.toNat_shiftLeft]
    show (r.byte a).toUInt64.toNat ||| _ <<< 8 % _ = _
    rw [UInt8.toNat_toUInt64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega),
      Nat.shiftLeft_eq]
    omega

theorem byte_of_loadWord (r : Region) : ∀ (n a k : Nat), n ≤ 8 → k < n → wordByte (r.loadWord a n) k = r.byte (a + k) := by
  intro n
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro a k le lt
    apply UInt8.toNat_inj.mp
    rw [wordByte_nat, (loadWord_nat r n a (by omega)).1]
    have byte := (r.byte a).toNat_lt
    cases k with
    | zero => simp
    | succ k =>
      rw [show a + (k + 1) = a + 1 + k by omega, ← ih (a + 1) k (by omega) (by omega), wordByte_nat, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem one_more {old count : Word} (low : count.toNat = old.toNat % 2 ^ 32) (room : count ≠ 0xffffffff) (k : Nat) (lt : k < 8) :
    wordByte (old + 1) k = if k < 4 then wordByte (count + 1) k else wordByte old k := by
  have room : count.toNat ≠ 0xffffffff := fun e => room (UInt64.toNat_inj.mp e)
  have big := old.toNat_lt
  have a : (old + 1).toNat = old.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  have b : (count + 1).toNat = count.toNat + 1 := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
  apply UInt8.toNat_inj.mp
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceLT, ite_true, ite_false, wordByte_nat, a, b, low, Nat.reducePow] <;> omega

theorem low_half (r : Region) (a : Nat) : (r.loadWord a 4).toNat = (r.loadWord a 8).toNat % 2 ^ 32 := by
  have one (k : Nat) (lt : k < 4) : (r.loadWord a 4).toNat / 256 ^ k % 256 = (r.loadWord a 8).toNat / 256 ^ k % 256 := by
    rw [← wordByte_nat, ← wordByte_nat, byte_of_loadWord r 4 a k (by omega) lt, byte_of_loadWord r 8 a k (by omega) (by omega)]
  have small := (loadWord_nat r 4 a (by omega)).2
  have q0 := one 0 (by omega)
  have q1 := one 1 (by omega)
  have q2 := one 2 (by omega)
  have q3 := one 3 (by omega)
  generalize (r.loadWord a 4).toNat = x at *
  generalize (r.loadWord a 8).toNat = y at *
  simp only [Nat.reducePow] at q0 q1 q2 q3 small ⊢
  omega

theorem load_count {m : Memory} {a : Word} {old : Word} (h : m.load a 8 = some old) :
    ∃ i, ∃ hi : i < m.regions.size, m.locate a.toNat 8 = some i ∧ old = m.regions[i].loadWord a.toNat 8 := by
  unfold Memory.load at h
  split at h
  · rename_i i at_
    have at_' := at_
    unfold Memory.locate at at_
    split at at_
    · obtain ⟨hi, _⟩ := findRegion_some at_
      exact ⟨i, hi, at_', by simpa [arrGetD, hi] using (Option.some.inj h).symm⟩
    · cases at_
  · cases h

theorem liveStack_part {m : Memory} {a n k : Nat} (h : m.liveStack a n = true) (le : k ≤ n) : m.liveStack a k = true := by
  unfold Memory.liveStack at *
  split at h
  · rw [ite_eq_left ‹_›]
    rw [List.any_eq_true] at *
    obtain ⟨frame, mem, ok⟩ := h
    refine ⟨frame, mem, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at *
    omega
  · rw [ite_eq_right ‹_›]

theorem Matches.swap {m w : Memory} {i : Nat} {f g : Region → Region} (e : Matches (m.change i g) w) (s : Sound m) (mf : Mild f) (mg : Mild g)
    (both : ∀ y, (m.change i f).byte y = (m.change i g).byte y) : Matches (m.change i f) w := by
  refine .of_bytes (s.change i mf) e.right e.low e.high e.frames ((amod_size ..).trans ((amod_size ..).symm.trans e.count)) (fun j hm hw => ?_) fun y live => ?_
  · have h : j < (m.change i g).regions.size := e.count ▸ hw
    have x := change_shape m i mf hm
    have z := change_shape m i mg h
    exact x.trans (z.symm.trans (e.regions j h hw).shape)
  · rw [both]
    exact e.byte live

theorem count_bytes {m : Memory} (s : Sound m) {i : Nat} (hi : i < m.regions.size) {a old count : Word}
    (c : m.regions[i].covers a.toNat 8 = true) (old_ : old = m.regions[i].loadWord a.toNat 8) (low : count.toNat = old.toNat % 2 ^ 32)
    (room : count ≠ 0xffffffff) (y : Nat) :
    (m.change i (·.storeWord a.toNat (old + 1) 8)).byte y = (m.change i (·.storeWord a.toNat (count + 1) 4)).byte y := by
  have whole := s.tidy.whole _ (Array.getElem_mem hi)
  rw [change_byte s.tidy hi (mild_storeWord _ _ _), change_byte s.tidy hi (mild_storeWord _ _ _)]
  split
  · rename_i cy
    rw [Region.covers_iff] at c cy
    rw [storeWord_byte whole _ _ _ (by omega) (by omega), storeWord_byte whole _ _ _ (by omega) (by omega)]
    by_cases inside : a.toNat ≤ y ∧ y < a.toNat + 8 ∧ (y - m.regions[i].base) / pageBytes < m.regions[i].pages.size
    · rw [ite_eq_left inside, one_more low room _ (by omega)]
      by_cases first : y - a.toNat < 4
      · rw [ite_eq_left first, ite_eq_left ⟨inside.1, by omega, inside.2.2⟩]
      · rw [ite_eq_right first, ite_eq_right (by omega), old_, byte_of_loadWord _ 8 _ _ (by decide) (by omega), show a.toNat + (y - a.toNat) = y by omega]
    · rw [ite_eq_right inside, ite_eq_right (fun h => inside ⟨h.1, by omega, h.2.2⟩)]
  · rfl

theorem Matches.count_locked {m w m' : Memory} (e : Matches m w) {a old count : Word} (load : m.load a 8 = some old) (four : m.load a 4 = some count)
    (room : count ≠ 0xffffffff) (store : m.store a 8 (old + 1) = some m') :
    ∃ w', w.put a 4 (count + 1) = some w' ∧ Matches m' w' ∧ Unmoved w w' := by
  obtain ⟨i, hi, at_, old_⟩ := load_count load
  obtain ⟨j, at_', writable, rfl⟩ := store_some store
  cases at_.symm.trans at_'
  have at4 : m.locate a.toNat 4 = some i := by
    unfold Memory.locate at at_ ⊢
    split at at_
    · rw [ite_eq_left (liveStack_part ‹_› (by decide)), e.left.tidy.find hi (covers_part (findRegion_some at_).2 (Nat.le_refl _) (by omega))]
    · cases at_
  have c : m.regions[i].covers a.toNat 8 = true := by
    unfold Memory.locate at at_
    split at at_
    · exact (findRegion_some at_).2
    · cases at_
  have count_ : count = m.regions[i].loadWord a.toNat 4 := by
    unfold Memory.load at four
    rw [at4] at four
    simpa [arrGetD, hi] using (Option.some.inj four).symm
  have store4 : m.store a 4 (count + 1) = some (m.change i (·.storeWord a.toNat (count + 1) 4)) := by
    unfold Memory.store
    rw [at4]
    dsimp only
    rw [ite_eq_left writable]
    rfl
  obtain ⟨w', put, e', un⟩ := e.store store4
  refine ⟨w', put, ?_, un⟩
  have low : count.toNat = old.toNat % 2 ^ 32 := by rw [count_, old_]; exact low_half _ _
  exact e'.swap e.left (mild_storeWord _ _ _) (mild_storeWord _ _ _) (count_bytes e.left hi c old_ low room)

end Martel.Semantics
