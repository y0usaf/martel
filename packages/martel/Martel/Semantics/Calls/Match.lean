import Martel.Semantics.Calls.Same

namespace Martel.Semantics

open Martel.Ir

def Memory.InStack (m : Memory) (a : Nat) : Prop := m.stackLow ≤ a ∧ a < m.stackHigh

def InFrames (frames : List (Nat × Nat)) (a : Nat) : Prop := ∃ frame ∈ frames, frame.1 ≤ a ∧ a < frame.2

def Memory.Live (m : Memory) (a : Nat) : Prop := m.InStack a → InFrames m.frames a

structure Sound (m : Memory) : Prop where
  tidy : Tidy m
  low : m.stackLow % 4096 = 0 ∧ 0 < m.stackLow
  high : m.stackLow ≤ m.stackHigh ∧ m.stackHigh < 2 ^ 64
  frames : ∀ frame ∈ m.frames, m.stackLow ≤ frame.1 ∧ frame.2 ≤ m.stackHigh
  stack : ∃ r ∈ m.regions, r.base = m.stackLow ∧ r.size = m.stackHigh - m.stackLow ∧ r.writable = true ∧ r.size ≤ r.pages.size * pageBytes

def Memory.byte (m : Memory) (a : Nat) : UInt8 :=
  match findRegion m.regions a 1 0 with
  | some i => (arrGetD m.regions i default).byte a
  | none => 0

structure Alike (live : Nat → Prop) (r s : Region) : Prop where
  shape : SameShape r s
  bytes : ∀ a, r.covers a 1 = true → live a → r.byte a = s.byte a

structure Matches (m w : Memory) : Prop where
  left : Sound m
  right : Sound w
  low : m.stackLow = w.stackLow
  high : m.stackHigh = w.stackHigh
  frames : m.frames = w.frames
  count : m.regions.size = w.regions.size
  regions : ∀ i, ∀ hm : i < m.regions.size, ∀ hw : i < w.regions.size, Alike m.Live m.regions[i] w.regions[i]

theorem GoodLaunch.sound {l : Launch} (good : GoodLaunch l) : Sound l.memory where
  tidy := good.tidy
  low := good.low
  high := ⟨Nat.le_trans good.top.2.1 good.top.2.2.1, good.top.2.2.2⟩
  frames frame mem := ⟨Nat.le_trans good.top.2.1 (good.frames frame mem).1, (good.frames frame mem).2⟩
  stack := by
    obtain ⟨i, h, base, size, writable, enough, _⟩ := good.stack
    exact ⟨_, Array.getElem_mem h, base, size, writable, enough⟩

theorem Matches.refl {m : Memory} (s : Sound m) : Matches m m :=
  ⟨s, s, rfl, rfl, rfl, rfl, fun _ _ _ => ⟨.refl _, fun _ _ _ => rfl⟩⟩

theorem covers_part {r : Region} {a n y k : Nat} (h : r.covers a n = true) (lo : a ≤ y) (hi : y + k ≤ a + n) : r.covers y k = true := by
  rw [Region.covers_iff] at *
  omega

theorem findRegion_some {rs : Array Region} {a n i : Nat} : ∀ {k : Nat}, findRegion rs a n k = some i → ∃ h : i < rs.size, rs[i].covers a n = true := by
  intro k
  fun_induction findRegion rs a n k with
  | case1 _ h c => intro e; cases e; exact ⟨h, c⟩
  | case2 _ _ _ ih => exact ih
  | case3 => intro e; cases e

theorem findRegion_same {rs ss : Array Region} (size : rs.size = ss.size)
    (shape : ∀ i, ∀ hr : i < rs.size, ∀ hs : i < ss.size, SameShape rs[i] ss[i]) (a n : Nat) (k : Nat) :
    findRegion rs a n k = findRegion ss a n k := by
  fun_induction findRegion rs a n k with
  | case1 k h c =>
    rw [findRegion, dite_eq_left (size ▸ h), ite_eq_left]
    have := shape k h (size ▸ h)
    rw [← c, Region.covers, Region.covers, this.1, this.2.1]
  | case2 k h c ih =>
    rw [ih]
    symm
    rw [findRegion, dite_eq_left (size ▸ h), ite_eq_right]
    have := shape k h (size ▸ h)
    rwa [Region.covers, ← this.1, ← this.2.1]
  | case3 k h => rw [findRegion, dite_eq_right (size ▸ h)]

theorem Tidy.only {m : Memory} (tidy : Tidy m) {i j a : Nat} (hi : i < m.regions.size) (hj : j < m.regions.size)
    (ci : m.regions[i].covers a 1 = true) (cj : m.regions[j].covers a 1 = true) : i = j := by
  refine Decidable.byContradiction fun ne => ?_
  have := tidy.separate i j hi hj ne
  unfold Apart at this
  rw [Region.overlaps_false] at this
  rw [Region.covers_iff] at ci cj
  omega

theorem findRegion_exists {rs : Array Region} {a n i : Nat} (h : i < rs.size) (c : rs[i].covers a n = true) (k : Nat) (le : k ≤ i) :
    ∃ j, findRegion rs a n k = some j := by
  fun_induction findRegion rs a n k with
  | case1 k _ _ => exact ⟨k, rfl⟩
  | case2 k _ no ih =>
    refine ih (Nat.lt_of_le_of_ne le fun e => ?_)
    subst e
    exact no c
  | case3 k no => omega

theorem Tidy.find {m : Memory} (tidy : Tidy m) {i a n : Nat} (hi : i < m.regions.size) (c : m.regions[i].covers a (n + 1) = true) :
    findRegion m.regions a (n + 1) 0 = some i := by
  obtain ⟨j, e⟩ := findRegion_exists hi c 0 (Nat.zero_le _)
  obtain ⟨hj, cj⟩ := findRegion_some e
  rw [e, tidy.only hj hi (covers_part cj (Nat.le_refl _) (by omega)) (covers_part c (Nat.le_refl _) (by omega))]

theorem Tidy.byte {m : Memory} (tidy : Tidy m) {i a : Nat} (hi : i < m.regions.size) (c : m.regions[i].covers a 1 = true) :
    m.byte a = m.regions[i].byte a := by
  unfold Memory.byte
  rw [tidy.find hi c]
  simp [arrGetD, hi]

theorem Sound.stackAt {m : Memory} (s : Sound m) : ∃ i, ∃ h : i < m.regions.size, m.regions[i].writable = true ∧
    (∀ a n, m.stackLow ≤ a → a + n ≤ m.stackHigh → m.regions[i].covers a n = true) ∧
    ∀ y, m.InStack y → (y - m.regions[i].base) / pageBytes < m.regions[i].pages.size := by
  obtain ⟨r, mem, base, size, writable, enough⟩ := s.stack
  obtain ⟨i, h, rfl⟩ := Array.mem_iff_getElem.mp mem
  have := s.high
  refine ⟨i, h, writable, fun a n lo hi => ?_, fun y iny => ?_⟩
  · rw [Region.covers_iff]; omega
  · unfold Memory.InStack at iny
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)

theorem liveStack_live {m : Memory} (s : Sound m) {a n i : Nat} (h : i < m.regions.size) (live : m.liveStack a n = true)
    (c : m.regions[i].covers a n = true) {y : Nat} (lo : a ≤ y) (hi : y < a + n) : m.Live y := by
  intro iny
  unfold Memory.liveStack at live
  split at live
  · rw [List.any_eq_true] at live
    obtain ⟨frame, mem, ok⟩ := live
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨frame, mem, by omega, by omega⟩
  · rename_i out
    simp only [Bool.and_eq_true, decide_eq_true_eq] at out
    obtain ⟨k, hk, _, cover, _⟩ := s.stackAt
    have e := s.tidy.only h hk (covers_part c lo (by omega)) (cover y 1 iny.1 iny.2)
    subst e
    have all := cover m.stackLow (m.stackHigh - m.stackLow) (Nat.le_refl _) (by have := s.high; omega)
    obtain ⟨r, mem, base, size, _⟩ := s.stack
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp mem
    have := s.tidy.only (a := y) hj h (by rw [Region.covers_iff]; have := s.high; unfold Memory.InStack at iny; omega) (covers_part c lo (by omega))
    subst this
    rw [Region.covers_iff] at c
    unfold Memory.InStack at iny
    omega

theorem liveStack_whole {m : Memory} (s : Sound m) {a n : Nat} (live : m.liveStack a n = true) : m.whole.liveStack a n = true := by
  unfold Memory.liveStack at live ⊢
  show (if m.stackLow ≤ a && a < m.stackHigh then _ else _) = true
  split
  · rename_i inside
    rw [ite_eq_left inside, List.any_eq_true] at live
    obtain ⟨frame, mem, ok⟩ := live
    have := s.frames frame mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok inside
    simp [Memory.whole]
    omega
  · rfl

namespace Matches

variable {m w : Memory} (e : Matches m w)
include e

theorem find (a n : Nat) : findRegion m.regions a n 0 = findRegion w.regions a n 0 :=
  findRegion_same e.count (fun i hr hs => (e.regions i hr hs).shape) a n 0

theorem liveStack (a n : Nat) : m.liveStack a n = w.liveStack a n := by
  unfold Memory.liveStack
  rw [e.low, e.high, e.frames]

theorem locate (a n : Nat) : m.locate a n = w.locate a n := by
  unfold Memory.locate
  rw [e.liveStack, e.find]

theorem locate_whole {a n i : Nat} (h : m.locate a n = some i) : w.whole.locate a n = some i := by
  rw [e.locate] at h
  unfold Memory.locate at h ⊢
  split at h
  · rename_i live
    rw [ite_eq_left (liveStack_whole e.right live)]
    exact h
  · cases h

theorem word {a n i : Nat} (h : m.locate a n = some i) : ∀ y k, a ≤ y → y + k ≤ a + n →
    (arrGetD m.regions i default).loadWord y k = (arrGetD w.regions i default).loadWord y k := by
  intro y k lo hi
  unfold Memory.locate at h
  split at h
  · rename_i live
    obtain ⟨hm, c⟩ := findRegion_some h
    have hw : i < w.regions.size := e.count ▸ hm
    simp only [arrGetD, hm, hw, dite_true]
    exact loadWord_same fun z l u => (e.regions i hm hw).bytes z (covers_part c (by omega) (by omega))
      (liveStack_live e.left hm live c (by omega) (by omega))
  · cases h

theorem load (a : Word) (n : Nat) : m.load a n = w.load a n := by
  unfold Memory.load
  rw [← e.locate]
  split
  · rw [e.word ‹_› _ _ (Nat.le_refl _) (Nat.le_refl _)]
  · rfl

theorem load_whole {a : Word} {n : Nat} {x : Word} (h : m.load a n = some x) : w.whole.load a n = some x := by
  unfold Memory.load at h ⊢
  split at h
  · rename_i i at_
    rw [e.locate_whole at_, ← h, e.word at_ _ _ (Nat.le_refl _) (Nat.le_refl _)]
    rfl
  · cases h

theorem loadVec_whole {a : Word} {x : Vec512} (h : m.loadVec a = some x) : w.whole.loadVec a = some x := by
  unfold Memory.loadVec at h ⊢
  split at h
  · rename_i i at_
    rw [e.locate_whole at_, ← h]
    have := fun k (lt : k < 8) => e.word at_ (a.toNat + 8 * k) 8 (by omega) (by omega)
    dsimp only
    rw [this 0 (by decide), this 1 (by decide), this 2 (by decide), this 3 (by decide), this 4 (by decide), this 5 (by decide),
      this 6 (by decide), this 7 (by decide)]
    rfl
  · cases h

end Matches

theorem Sound.reshape {m m' : Memory} (s : Sound m) (tidy : Tidy m') (low : m'.stackLow = m.stackLow) (high : m'.stackHigh = m.stackHigh)
    (frames : ∀ frame ∈ m'.frames, m.stackLow ≤ frame.1 ∧ frame.2 ≤ m.stackHigh)
    (stack : ∀ r ∈ m.regions, r.base = m.stackLow → r.size = m.stackHigh - m.stackLow → ∃ r' ∈ m'.regions, SameShape r' r) : Sound m' where
  tidy
  low := low ▸ s.low
  high := by rw [low, high]; exact s.high
  frames := by rw [low, high]; exact frames
  stack := by
    obtain ⟨r, mem, base, size, writable, enough⟩ := s.stack
    obtain ⟨r', mem', shape⟩ := stack r mem base size
    refine ⟨r', mem', ?_⟩
    rw [low, high, shape.1, shape.2.1, shape.2.2.1, shape.2.2.2]
    exact ⟨base, size, writable, enough⟩

theorem Sound.change {m : Memory} (s : Sound m) (i : Nat) {f : Region → Region} (mild : Mild f) : Sound (m.change i f) :=
  s.reshape (s.tidy.change i mild) rfl rfl s.frames fun r mem _ _ => by
    obtain ⟨j, h, rfl⟩ := Array.mem_iff_getElem.mp mem
    have h' : j < (m.change i f).regions.size := (amod_size m.regions i f).symm ▸ h
    exact ⟨_, Array.getElem_mem h', change_shape m i mild h'⟩

theorem Matches.change {m w : Memory} (e : Matches m w) (i : Nat) {f g : Region → Region} (mf : Mild f) (mg : Mild g)
    (same : ∀ hm : i < m.regions.size, ∀ hw : i < w.regions.size, ∀ a, m.regions[i].covers a 1 = true → m.Live a →
      (f m.regions[i]).byte a = (g w.regions[i]).byte a) : Matches (m.change i f) (w.change i g) where
  left := e.left.change i mf
  right := e.right.change i mg
  low := e.low
  high := e.high
  frames := e.frames
  count := (amod_size ..).trans (e.count.trans (amod_size ..).symm)
  regions j hm hw := by
    have hm' : j < m.regions.size := amod_size m.regions i f ▸ hm
    have hw' : j < w.regions.size := amod_size w.regions i g ▸ hw
    have old := e.regions j hm' hw'
    rw [change_get, change_get]
    by_cases ij : i = j
    · subst ij
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have x := mf.shape m.regions[i]
      have y := mg.shape w.regions[i]
      refine ⟨⟨x.1.trans (old.shape.1.trans y.1.symm), x.2.1.trans (old.shape.2.1.trans y.2.1.symm),
        x.2.2.1.trans (old.shape.2.2.1.trans y.2.2.1.symm), x.2.2.2.trans (old.shape.2.2.2.trans y.2.2.2.symm)⟩, fun a c live => ?_⟩
      exact same hm' hw' a (by rwa [Region.covers, ← x.1, ← x.2.1]) live
    · rw [ite_eq_right ij, ite_eq_right ij]
      exact old

theorem change_byte {m : Memory} (s : Tidy m) {i : Nat} (hi : i < m.regions.size) {f : Region → Region} (mild : Mild f) (a : Nat) :
    (m.change i f).byte a = if m.regions[i].covers a 1 = true then (f m.regions[i]).byte a else m.byte a := by
  have shapes : findRegion (m.change i f).regions a 1 0 = findRegion m.regions a 1 0 :=
    findRegion_same (amod_size ..) (fun j hr _ => change_shape m i mild hr) a 1 0
  split
  · rename_i c
    have h' : i < (m.change i f).regions.size := (amod_size m.regions i f).symm ▸ hi
    have c' : (m.change i f).regions[i].covers a 1 = true := by
      have x := change_shape m i mild h'
      rwa [Region.covers, x.1, x.2.1]
    rw [(s.change i mild).byte h' c', change_get, ite_eq_left rfl]
  · rename_i no
    unfold Memory.byte
    rw [shapes]
    split
    · rename_i j at_
      obtain ⟨hj, c⟩ := findRegion_some at_
      have hj' : j < (m.change i f).regions.size := (amod_size m.regions i f).symm ▸ hj
      simp only [arrGetD, hj, hj', dite_true]
      rw [change_get, ite_eq_right]
      intro ij
      subst ij
      exact no c
    · rfl

def Unmoved (w w' : Memory) : Prop := ∀ a, w.InStack a → ¬InFrames w.frames a → w'.byte a = w.byte a

theorem Matches.store {m w m' : Memory} (e : Matches m w) {a : Word} {n : Nat} {x : Word} (h : m.store a n x = some m') :
    ∃ w', w.put a n x = some w' ∧ Matches m' w' ∧ Unmoved w w' := by
  obtain ⟨i, at_, writable, rfl⟩ := store_some h
  have place := e.locate_whole at_
  unfold Memory.locate at at_
  split at at_
  · rename_i live
    obtain ⟨hm, c⟩ := findRegion_some at_
    have hw : i < w.regions.size := e.count ▸ hm
    have shape := (e.regions i hm hw).shape
    refine ⟨w.change i (·.storeWord a.toNat x n), ?_, e.change i (mild_storeWord _ _ _) (mild_storeWord _ _ _) fun _ _ y cy ly => ?_, fun y iny dead => ?_⟩
    · unfold Memory.put Memory.store
      rw [place]
      have : (arrGetD w.whole.regions i default).writable = true := by
        simp only [arrGetD, hm, dite_true] at writable
        show (arrGetD w.regions i default).writable = true
        simp only [arrGetD, hw, dite_true]
        exact shape.2.2.1 ▸ writable
      dsimp only
      rw [ite_eq_left this]
      rfl
    · rw [Region.covers_iff] at c cy
      rw [storeWord_byte (e.left.tidy.whole _ (Array.getElem_mem hm)) _ _ _ (by omega) (by omega),
        storeWord_byte (e.right.tidy.whole _ (Array.getElem_mem hw)) _ _ _ (by rw [← shape.1]; omega) (by rw [← shape.1]; omega),
        shape.1, shape.2.2.2, (e.regions i hm hw).bytes y (by rw [Region.covers_iff]; omega) ly]
    · rw [change_byte e.right.tidy hw (mild_storeWord _ _ _)]
      split
      · rename_i cy
        have cw : w.regions[i].covers a.toNat n = true := by rwa [Region.covers, ← shape.1, ← shape.2.1]
        rw [e.right.tidy.byte hw cy]
        rw [Region.covers_iff] at cy cw
        rw [storeWord_byte (e.right.tidy.whole _ (Array.getElem_mem hw)) _ _ _ (by omega) (by omega), ite_eq_right]
        intro ⟨lo, hi, _⟩
        have := liveStack_live e.left hm live c lo hi
        unfold Memory.Live Memory.InStack at this
        rw [e.low, e.high, e.frames] at this
        exact dead (this iny)
      · rfl
  · cases at_

def Holds (w : Memory) (a : Nat) (x : Word) : Prop := ∀ k, k < 8 → w.byte (a + k) = wordByte x k

theorem locate_stack {w : Memory} (s : Sound w) {a : Word} {n : Nat} (lo : w.stackLow ≤ a.toNat) (hi : a.toNat + (n + 1) ≤ w.stackHigh) :
    ∃ i, ∃ h : i < w.regions.size, w.whole.locate a.toNat (n + 1) = some i ∧ w.regions[i].writable = true ∧
      w.regions[i].covers a.toNat (n + 1) = true ∧ ∀ y, w.InStack y → (y - w.regions[i].base) / pageBytes < w.regions[i].pages.size ∧ w.regions[i].covers y 1 = true := by
  obtain ⟨i, h, writable, cover, enough⟩ := s.stackAt
  refine ⟨i, h, ?_, writable, cover _ _ lo hi, fun y iny => ⟨enough y iny, cover y 1 iny.1 iny.2⟩⟩
  unfold Memory.locate Memory.liveStack
  rw [ite_eq_left]
  · exact s.tidy.find h (cover _ _ lo hi)
  · simp [Memory.whole]
    omega

theorem Holds.load {w : Memory} (s : Sound w) {a : Word} {x : Word} (h : Holds w a.toNat x) (lo : w.stackLow ≤ a.toNat)
    (hi : a.toNat + 8 ≤ w.stackHigh) : w.whole.load a 8 = some x := by
  obtain ⟨i, hi', at_, _, c, _⟩ := locate_stack s lo hi
  unfold Memory.load
  rw [at_]
  show some ((arrGetD w.regions i default).loadWord _ _) = _
  simp only [arrGetD, hi', dite_true]
  rw [loadWord_joined (w := x), joined_eight]
  intro k lt
  rw [← h k lt, s.tidy.byte hi' (covers_part c (by omega) (by omega))]

theorem Matches.put_dead {m w : Memory} (e : Matches m w) {a : Word} (x : Word) (lo : w.stackLow ≤ a.toNat) (hi : a.toNat + 8 ≤ w.stackHigh)
    (dead : ∀ y, a.toNat ≤ y → y < a.toNat + 8 → ¬InFrames w.frames y) :
    ∃ w', w.put a 8 x = some w' ∧ Matches m w' ∧ Holds w' a.toNat x ∧ ∀ y, w.InStack y → (y < a.toNat ∨ a.toNat + 8 ≤ y) → w'.byte y = w.byte y := by
  obtain ⟨i, hw, at_, writable, c, all⟩ := locate_stack e.right lo hi
  have whole := e.right.tidy.whole _ (Array.getElem_mem hw)
  have hm : i < m.regions.size := e.count ▸ hw
  have shape := (e.regions i hm hw).shape
  have here (y : Nat) (iny : w.InStack y) : (w.change i (·.storeWord a.toNat x 8)).byte y =
      if a.toNat ≤ y ∧ y < a.toNat + 8 then wordByte x (y - a.toNat) else w.byte y := by
    have cy := (all y iny).2
    rw [change_byte e.right.tidy hw (mild_storeWord _ _ _), ite_eq_left cy, e.right.tidy.byte hw cy]
    rw [Region.covers_iff] at c cy
    rw [storeWord_byte whole _ _ _ (by omega) (by omega)]
    simp only [(all y iny).1, and_true]
  refine ⟨w.change i (·.storeWord a.toNat x 8), ?_, ?_, fun k lt => ?_, fun y iny out => ?_⟩
  · unfold Memory.put Memory.store
    rw [at_]
    dsimp only
    rw [ite_eq_left (by simpa [Memory.whole, arrGetD, hw] using writable)]
    rfl
  · rw [← m.change_id i]
    refine e.change i .id (mild_storeWord _ _ _) fun _ _ y cy ly => ?_
    have old := (e.regions i hm hw).bytes y cy ly
    rw [Region.covers_iff] at c cy
    rw [storeWord_byte whole _ _ _ (by omega) (by rw [← shape.1]; omega), ite_eq_right]
    · exact old
    · intro ⟨l, u, _⟩
      unfold Memory.Live Memory.InStack at ly
      rw [e.low, e.high, e.frames] at ly
      exact dead y l u (ly ⟨by omega, by omega⟩)
  · rw [here _ ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · rw [here _ iny, ite_eq_right (by omega)]

end Martel.Semantics
