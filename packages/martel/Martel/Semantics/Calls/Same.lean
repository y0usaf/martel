import Martel.Semantics.Calls.Bytes

namespace Martel.Semantics

open Martel.Ir

theorem Region.covers_iff {r : Region} {a n : Nat} : r.covers a n = true ↔ r.base ≤ a ∧ a + n ≤ r.base + r.size := by
  simp [Region.covers]

theorem Region.overlaps_false {r : Region} {b n : Nat} : r.overlaps b n = false ↔ r.base + r.size ≤ b ∨ b + n ≤ r.base := by
  unfold Region.overlaps
  rw [Bool.and_eq_false_iff]
  simp

def Apart (r s : Region) : Prop := r.overlaps s.base s.size = false

structure Tidy (m : Memory) : Prop where
  whole : ∀ r ∈ m.regions, Whole r
  separate : ∀ i j, ∀ hi : i < m.regions.size, ∀ hj : j < m.regions.size, i ≠ j → Apart m.regions[i] m.regions[j]

def SameShape (r s : Region) : Prop := r.base = s.base ∧ r.size = s.size ∧ r.writable = s.writable ∧ r.pages.size = s.pages.size

theorem Apart.of_shape {r s r' s' : Region} (h : Apart r s) (x : SameShape r' r) (y : SameShape s' s) : Apart r' s' := by
  unfold Apart at *
  rw [Region.overlaps_false] at *
  rw [x.1, x.2.1, y.1, y.2.1]
  exact h

def Memory.change (m : Memory) (i : Nat) (f : Region → Region) : Memory := { m with regions := amod m.regions i f }

structure Mild (f : Region → Region) : Prop where
  shape : ∀ r, SameShape (f r) r
  whole : ∀ r, Whole r → Whole (f r)

theorem SameShape.refl (r : Region) : SameShape r r := ⟨rfl, rfl, rfl, rfl⟩

theorem Mild.id : Mild id := ⟨.refl, fun _ h => h⟩
theorem mild_storeWord (a : Nat) (w : Word) (n : Nat) : Mild (·.storeWord a w n) :=
  ⟨fun r => storeWord_shape r a w n, fun _ h => storeWord_whole h a w n⟩
theorem mild_storeBytes (a : Nat) (bs : List UInt8) : Mild (·.storeBytes a bs) :=
  ⟨fun r => storeBytes_shape r a bs, fun _ h => storeBytes_whole h a bs⟩
theorem mild_setByte (a : Nat) (b : UInt8) : Mild (·.setByte a b) := mild_storeBytes a [b]

theorem Memory.change_id (m : Memory) (i : Nat) : m.change i id = m := by
  unfold Memory.change
  rw [show amod m.regions i id = m.regions from Array.ext (amod_size _ _ _) fun j h _ => by rw [getElem_amod]; split <;> rfl]

theorem change_get (m : Memory) (i : Nat) (f : Region → Region) {j : Nat} (h : j < (m.change i f).regions.size) :
    (m.change i f).regions[j] = if i = j then f (m.regions[j]'(amod_size m.regions i f ▸ h)) else m.regions[j]'(amod_size m.regions i f ▸ h) :=
  getElem_amod _ _ _ _ h

theorem change_shape (m : Memory) (i : Nat) {f : Region → Region} (mild : Mild f) {j : Nat} (h : j < (m.change i f).regions.size) :
    SameShape (m.change i f).regions[j] (m.regions[j]'(amod_size m.regions i f ▸ h)) := by
  rw [change_get]
  split
  · exact mild.shape _
  · exact .refl _

theorem Tidy.change {m : Memory} (tidy : Tidy m) (i : Nat) {f : Region → Region} (mild : Mild f) : Tidy (m.change i f) where
  whole r mem := by
    rcases mem_amod mem with old | ⟨q, here, rfl⟩
    · exact tidy.whole r old
    · exact mild.whole q (tidy.whole q here)
  separate j k hj hk ne := (tidy.separate j k (amod_size m.regions i f ▸ hj) (amod_size m.regions i f ▸ hk) ne).of_shape
    (change_shape m i mild hj) (change_shape m i mild hk)

theorem tidy_of_pairwise {m : Memory} (whole : ∀ r ∈ m.regions, Whole r) (apart : m.regions.toList.Pairwise Apart) : Tidy m where
  whole
  separate i j hi hj ne := by
    rw [List.pairwise_iff_getElem] at apart
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact apart i j hi hj lt
    · exact (Region.overlaps_comm _ _).trans (apart j i hj hi gt)

theorem Tidy.pairwise {m : Memory} (tidy : Tidy m) : m.regions.toList.Pairwise Apart := by
  rw [List.pairwise_iff_getElem]
  exact fun i j hi hj lt => tidy.separate i j hi hj (Nat.ne_of_lt lt)

theorem map_some {m m' : Memory} {a : Word} {n : Nat} {writable : Bool} (h : m.map a n writable = some m') :
    ∃ size, a.toNat + size ≤ UInt64.size ∧ size = pagesFor n * pageBytes ∧ (∀ r ∈ m.regions, r.overlaps a.toNat size = false) ∧
      m' = { m with regions := m.regions.push ⟨a.toNat, size, writable, arrReplicate (pagesFor size) ByteArray.empty⟩ } := by
  unfold Memory.map at h
  dsimp only at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ok
    refine ⟨_, ok.1.2, rfl, fun r mem => ?_, (Option.some.inj h).symm⟩
    exact Bool.eq_false_iff.mpr (Array.any_eq_false'.mp ok.2 r mem)
  · cases h

theorem Tidy.map {m m' : Memory} (tidy : Tidy m) {a : Word} {n : Nat} {writable : Bool} (h : m.map a n writable = some m') : Tidy m' := by
  obtain ⟨size, _, _, apart, rfl⟩ := map_some h
  refine tidy_of_pairwise (fun r mem => ?_) ?_
  · rcases Array.mem_push.mp mem with old | rfl
    · exact tidy.whole r old
    · exact fun page here => .inl (by rw [(Array.mem_replicate.mp here).2]; rfl)
  · rw [Array.toList_push, List.pairwise_append]
    refine ⟨tidy.pairwise, List.pairwise_singleton .., fun r mem s here => ?_⟩
    cases List.mem_singleton.mp here
    exact apart r (Array.mem_toList_iff.mp mem)

theorem extracted {α : Type} {xs : Array α} {i j : Nat} {x : α} (h : x ∈ xs.extract i j) : x ∈ xs := by
  obtain ⟨k, lt, rfl⟩ := Array.mem_iff_getElem.mp h
  rw [Array.getElem_extract]
  exact Array.getElem_mem _

theorem without_inside {r s : Region} {b n : Nat} (h : s ∈ r.without b n) (whole : Whole r) :
    Whole s ∧ r.base ≤ s.base ∧ s.base + s.size ≤ r.base + r.size := by
  unfold Region.without at h
  split at h
  · dsimp only at h
    rw [List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases List.mem_singleton.mp h
        exact ⟨fun page mem => whole page (extracted mem), Nat.le_refl _, by dsimp only; rename_i o _; simp [Region.overlaps] at o; omega⟩
      · cases h
    · split at h
      · cases List.mem_singleton.mp h
        exact ⟨fun page mem => whole page (extracted mem), by dsimp only; rename_i o _; simp [Region.overlaps] at o; omega, by dsimp only; omega⟩
      · cases h
  · cases List.mem_singleton.mp h
    exact ⟨whole, Nat.le_refl _, Nat.le_refl _⟩

theorem without_pairwise (r : Region) (b n : Nat) : (r.without b n).Pairwise Apart := by
  unfold Region.without
  split
  · dsimp only
    split <;> split <;> simp [Apart, Region.overlaps_false]
    all_goals omega
  · exact List.pairwise_singleton ..

theorem toList_unmapped (rs : Array Region) (b n : Nat) :
    (rs.flatMap fun r => (r.without b n).toArray).toList = rs.toList.flatMap (·.without b n) := by
  simp

theorem Tidy.unmap {m : Memory} (tidy : Tidy m) (a : Word) (n : Nat) : Tidy (m.unmap a n) := by
  unfold Memory.unmap
  dsimp only
  split
  · refine tidy_of_pairwise (fun s mem => ?_) ?_
    · rw [← Array.mem_toList_iff, toList_unmapped, List.mem_flatMap] at mem
      obtain ⟨r, mem, here⟩ := mem
      exact (without_inside here (tidy.whole r (Array.mem_toList_iff.mp mem))).1
    · rw [toList_unmapped, List.pairwise_flatMap]
      refine ⟨fun r _ => without_pairwise r _ _, ?_⟩
      refine List.Pairwise.imp_of_mem (fun {r s} hr hs apart x hx y hy => ?_) tidy.pairwise
      have p := without_inside hx (tidy.whole r (Array.mem_toList_iff.mp hr))
      have q := without_inside hy (tidy.whole s (Array.mem_toList_iff.mp hs))
      unfold Apart at *
      rw [Region.overlaps_false] at *
      omega
  · exact tidy

theorem store_some {m m' : Memory} {a : Word} {n : Nat} {w : Word} (h : m.store a n w = some m') :
    ∃ i, m.locate a.toNat n = some i ∧ (arrGetD m.regions i default).writable = true ∧ m' = m.change i (·.storeWord a.toNat w n) := by
  unfold Memory.store at h
  split at h
  · split at h
    · exact ⟨_, ‹_›, ‹_›, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem Tidy.store {m m' : Memory} (tidy : Tidy m) {a : Word} {n : Nat} {w : Word} (h : m.store a n w = some m') : Tidy m' := by
  obtain ⟨i, _, _, rfl⟩ := store_some h
  exact tidy.change i (mild_storeWord _ _ _)

theorem Tidy.framed {m : Memory} (tidy : Tidy m) (frames : List (Nat × Nat)) : Tidy { m with frames } := ⟨tidy.whole, tidy.separate⟩

theorem Tidy.put {m m' : Memory} (tidy : Tidy m) {a : Word} {n : Nat} {w : Word} (h : m.put a n w = some m') : Tidy m' := by
  unfold Memory.put at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨out, h, rfl⟩ := h
  exact ((tidy.framed _).store h).framed _

theorem Tidy.putWords {ws : List Word} : ∀ {m m' : Memory}, Tidy m → ∀ {a : Word}, m.putWords a ws = some m' → Tidy m' := by
  induction ws with
  | nil => intro _ _ tidy _ h; cases h; exact tidy
  | cons w ws ih =>
    intro m m' tidy a h
    rw [Memory.putWords, Option.bind_eq_some_iff] at h
    obtain ⟨_, first, rest⟩ := h
    exact ih (tidy.put first) rest

theorem Tidy.fill (stale : Nat → UInt8) (n : Nat) : ∀ {m : Memory} (a : Nat), Tidy m → Tidy (m.fill stale a n) := by
  induction n with
  | zero => exact fun _ tidy => tidy
  | succ n ih =>
    intro m a tidy
    unfold Memory.fill
    split
    · exact ih _ (tidy.change _ (mild_setByte _ _))
    · exact ih _ tidy

theorem Tidy.openFrame {m : Memory} (tidy : Tidy m) (stale : Nat → UInt8) (base size : Nat) : Tidy (m.openFrame stale base size) := by
  unfold Memory.openFrame
  split
  · exact tidy
  · exact (tidy.fill stale size base).framed _

theorem Tidy.closeFrame {m : Memory} (tidy : Tidy m) (size : Nat) : Tidy (m.closeFrame size) := by
  unfold Memory.closeFrame
  split
  · exact tidy
  · exact tidy.framed _

theorem Tidy.effect {m m' : Memory} (tidy : Tidy m) {e : Effect} (h : e.apply m = some m') : Tidy m' := by
  cases e with
  | write a bytes =>
    simp only [Effect.apply] at h
    split at h
    · cases h
      exact tidy.change _ (mild_storeBytes _ _)
    · cases h
  | map a n writable => exact tidy.map h
  | unmap a n =>
    cases Option.some.inj h
    exact tidy.unmap a n

theorem Tidy.effects : ∀ (es : List Effect) {m m' : Memory}, Tidy m → applyEffects m es = some m' → Tidy m'
  | [], _, _, tidy, h => by cases h; exact tidy
  | e :: es, m, m', tidy, h => by
    unfold applyEffects at h
    split at h
    · exact Tidy.effects es (tidy.effect ‹_›) h
    · cases h

theorem GoodLaunch.tidy {l : Launch} (good : GoodLaunch l) : Tidy l.memory := ⟨good.pages, good.separate⟩

end Martel.Semantics
