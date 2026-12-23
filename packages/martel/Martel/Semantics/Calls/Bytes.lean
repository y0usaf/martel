import Martel.Semantics.Calls.Runs

namespace Martel.Semantics

open Martel.Ir

theorem amod_size {α : Type} (xs : Array α) (i : Nat) (f : α → α) : (amod xs i f).size = xs.size := by
  exact Array.size_modify

theorem getElem_amod {α : Type} (xs : Array α) (i : Nat) (f : α → α) (j : Nat) (h : j < (amod xs i f).size) :
    (amod xs i f)[j] = if i = j then f (xs[j]'(amod_size xs i f ▸ h)) else xs[j]'(amod_size xs i f ▸ h) := by
  exact Array.getElem_modify h

theorem mem_amod {α : Type} {xs : Array α} {i : Nat} {f : α → α} {y : α} (h : y ∈ amod xs i f) :
    y ∈ xs ∨ ∃ x ∈ xs, y = f x := by
  obtain ⟨j, lt, rfl⟩ := Array.mem_iff_getElem.mp h
  rw [getElem_amod]
  split
  · exact .inr ⟨_, Array.getElem_mem _, rfl⟩
  · exact .inl (Array.getElem_mem _)

def Whole (r : Region) : Prop := ∀ page ∈ r.pages, page.size = 0 ∨ page.size = pageBytes

theorem zeroPage_size : zeroPage.size = pageBytes := by decide +kernel

theorem setPageByte_size (page : ByteArray) (off : Nat) (b : UInt8) : (setPageByte page off b).size = pageBytes := by
  have set (q : ByteArray) (size : q.size = pageBytes) : (if h : off < q.size then q.set off b h else q).size = pageBytes := by
    split
    · exact (Array.size_set ..).trans size
    · exact size
  unfold setPageByte
  dsimp only
  split
  · rename_i full
    exact set page (by simpa using full)
  · exact set zeroPage zeroPage_size

def pageByte (page : ByteArray) (off : Nat) : UInt8 := if h : off < page.size then page[off] else 0

theorem zeroPage_byte (off : Nat) : pageByte zeroPage off = 0 := by
  unfold pageByte
  split
  · show (Array.replicate pageBytes (0 : UInt8))[off]'_ = 0
    exact Array.getElem_replicate ..
  · rfl

theorem pageByte_set (page : ByteArray) (h : page.size = 0 ∨ page.size = pageBytes) (off : Nat) (lt : off < pageBytes) (b : UInt8) (k : Nat) :
    pageByte (setPageByte page off b) k = if k = off then b else pageByte page k := by
  have set (q : ByteArray) (size : q.size = pageBytes) :
      pageByte (if h : off < q.size then q.set off b h else q) k = if k = off then b else pageByte q k := by
    rw [dite_eq_left (by omega)]
    unfold pageByte
    have e : (q.set off b (by omega)).size = q.size := Array.size_set ..
    by_cases hk : k < q.size
    · rw [dite_eq_left (show k < (q.set off b _).size by omega), dite_eq_left hk]
      by_cases same : off = k
      · subst same
        rw [ite_eq_left rfl]
        exact Array.getElem_set_self ..
      · rw [ite_eq_right (Ne.symm same)]
        exact Array.getElem_set_ne _ _ same
    · rw [dite_eq_right (show ¬k < (q.set off b _).size by omega), dite_eq_right hk, ite_eq_right (by omega)]
  unfold setPageByte
  dsimp only
  by_cases full : page.size = pageBytes
  · rw [ite_eq_left (by simpa using full)]
    exact set page full
  · rw [ite_eq_right (by simpa using full), set zeroPage zeroPage_size, zeroPage_byte]
    have empty : pageByte page k = 0 := dite_eq_right (by omega)
    rw [empty]

theorem Region.byte_eq (r : Region) (a : Nat) :
    r.byte a = pageByte (arrGetD r.pages ((a - r.base) / pageBytes) ByteArray.empty) ((a - r.base) % pageBytes) := rfl

theorem Region.byte_past {r : Region} {a : Nat} (h : r.pages.size ≤ (a - r.base) / pageBytes) : r.byte a = 0 := by
  rw [byte_eq, arrGetD, dite_eq_right (by omega)]
  rfl

theorem setByte_whole {r : Region} (whole : Whole r) (a : Nat) (b : UInt8) : Whole (r.setByte a b) := by
  intro page mem
  rcases mem_amod (xs := r.pages) (i := (a - r.base) / pageBytes) (f := fun page => setPageByte page ((a - r.base) % pageBytes) b) mem with old | ⟨q, _, rfl⟩
  · exact whole page old
  · exact .inr (setPageByte_size _ _ _)

theorem setByte_byte {r : Region} (whole : Whole r) {a : Nat} (b : UInt8) (y : Nat) (ha : r.base ≤ a) (hy : r.base ≤ y) :
    (r.setByte a b).byte y = if y = a ∧ (a - r.base) / pageBytes < r.pages.size then b else r.byte y := by
  have same : y = a ↔ (y - r.base) / pageBytes = (a - r.base) / pageBytes ∧ (y - r.base) % pageBytes = (a - r.base) % pageBytes := by
    refine ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩, fun ⟨d, m⟩ => ?_⟩
    have x := Nat.div_add_mod (y - r.base) pageBytes
    have z := Nat.div_add_mod (a - r.base) pageBytes
    rw [d, m] at x
    omega
  rw [Region.byte_eq, Region.byte_eq]
  show pageByte (arrGetD (amod r.pages _ _) ((y - r.base) / pageBytes) _) ((y - r.base) % pageBytes) = _
  unfold arrGetD
  by_cases lt : (y - r.base) / pageBytes < r.pages.size
  · rw [dite_eq_left (by rw [amod_size]; exact lt), dite_eq_left lt, getElem_amod]
    by_cases page : (a - r.base) / pageBytes = (y - r.base) / pageBytes
    · rw [ite_eq_left page, pageByte_set _ (whole _ (Array.getElem_mem _)) _ (Nat.mod_lt _ (by decide))]
      by_cases off : (y - r.base) % pageBytes = (a - r.base) % pageBytes
      · rw [ite_eq_left off, ite_eq_left ⟨same.mpr ⟨page.symm, off⟩, page ▸ lt⟩]
      · rw [ite_eq_right off, ite_eq_right (fun h => off (same.mp h.1).2)]
    · rw [ite_eq_right page, ite_eq_right (fun h => page (same.mp h.1).1.symm)]
  · rw [dite_eq_right (by rw [amod_size]; exact lt), dite_eq_right lt, ite_eq_right]
    rintro ⟨rfl, h⟩
    exact lt h

def wordByte : Word → Nat → UInt8
  | w, 0 => w.toUInt8
  | w, k + 1 => wordByte (w >>> 8) k

theorem storeWord_shape (r : Region) (a : Nat) (w : Word) (n : Nat) : (r.storeWord a w n).base = r.base ∧ (r.storeWord a w n).size = r.size ∧
    (r.storeWord a w n).writable = r.writable ∧ (r.storeWord a w n).pages.size = r.pages.size := by
  induction n generalizing r a w with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, s, wr, p⟩ := ih (r.setByte a w.toUInt8) (a + 1) (w >>> 8)
    exact ⟨b, s, wr, p.trans (amod_size _ _ _)⟩

theorem storeWord_whole {r : Region} (whole : Whole r) (a : Nat) (w : Word) (n : Nat) : Whole (r.storeWord a w n) := by
  induction n generalizing r a w with
  | zero => exact whole
  | succ _ ih => exact ih (setByte_whole whole _ _) _ _

theorem byte_joins {a y n : Nat} {P P' Q : Prop} [Decidable P] [Decidable P'] [Decidable Q] {b old one new : UInt8} {f g : Nat → UInt8}
    (rest : new = if a + 1 ≤ y ∧ y < a + 1 + n ∧ P' then g (y - (a + 1)) else one) (first : one = if y = a ∧ Q then b else old)
    (same : P' ↔ P) (here : y = a → (Q ↔ P)) (zero : f 0 = b) (next : ∀ k, f (k + 1) = g k) :
    new = if a ≤ y ∧ y < a + (n + 1) ∧ P then f (y - a) else old := by
  subst rest first
  by_cases e : y = a
  · subst e
    have := here rfl
    by_cases p : P
    · rw [ite_eq_right (fun h => absurd h.1 (by omega)), ite_eq_left ⟨rfl, this.mpr p⟩, ite_eq_left ⟨Nat.le_refl _, by omega, p⟩,
        Nat.sub_self, zero]
    · rw [ite_eq_right (fun h => p (same.mp h.2.2)), ite_eq_right (fun h => p (this.mp h.2)), ite_eq_right (fun h => p h.2.2)]
  · rw [ite_eq_right (c := y = a ∧ _) (fun h => e h.1)]
    by_cases p : a + 1 ≤ y ∧ y < a + 1 + n ∧ P
    · rw [ite_eq_left ⟨p.1, p.2.1, same.mpr p.2.2⟩, ite_eq_left ⟨by omega, by omega, p.2.2⟩, ← next, show y - (a + 1) + 1 = y - a by omega]
    · rw [ite_eq_right (fun h => p ⟨h.1, h.2.1, same.mp h.2.2⟩), ite_eq_right (fun h => p ⟨by omega, by omega, h.2.2⟩)]

theorem storeWord_byte {r : Region} (whole : Whole r) {a : Nat} (w : Word) (n y : Nat) (ha : r.base ≤ a) (hy : r.base ≤ y) :
    (r.storeWord a w n).byte y = if a ≤ y ∧ y < a + n ∧ (y - r.base) / pageBytes < r.pages.size then wordByte w (y - a) else r.byte y := by
  induction n generalizing r a w with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have size : (r.setByte a w.toUInt8).pages.size = r.pages.size := amod_size _ _ _
    exact byte_joins (ih (setByte_whole whole _ _) (w >>> 8) (Nat.le_succ_of_le ha) hy) (setByte_byte whole _ _ ha hy)
      (by rw [size]; exact Iff.rfl) (fun e => by rw [e]) rfl fun _ => rfl

theorem storeBytes_shape (r : Region) (a : Nat) (bs : List UInt8) : (r.storeBytes a bs).base = r.base ∧ (r.storeBytes a bs).size = r.size ∧
    (r.storeBytes a bs).writable = r.writable ∧ (r.storeBytes a bs).pages.size = r.pages.size := by
  induction bs generalizing r a with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨x, s, wr, p⟩ := ih (r.setByte a b) (a + 1)
    exact ⟨x, s, wr, p.trans (amod_size _ _ _)⟩

theorem storeBytes_whole {r : Region} (whole : Whole r) (a : Nat) (bs : List UInt8) : Whole (r.storeBytes a bs) := by
  induction bs generalizing r a with
  | nil => exact whole
  | cons _ _ ih => exact ih (setByte_whole whole _ _) _

theorem storeBytes_byte {r : Region} (whole : Whole r) {a : Nat} (bs : List UInt8) (y : Nat) (ha : r.base ≤ a) (hy : r.base ≤ y) :
    (r.storeBytes a bs).byte y =
      if a ≤ y ∧ y < a + bs.length ∧ (y - r.base) / pageBytes < r.pages.size then bs.getD (y - a) 0 else r.byte y := by
  induction bs generalizing r a with
  | nil => rw [ite_eq_right (by simp; omega)]; rfl
  | cons b bs ih =>
    have size : (r.setByte a b).pages.size = r.pages.size := amod_size _ _ _
    exact byte_joins (f := fun k => (b :: bs).getD k 0) (g := fun k => bs.getD k 0) (P' := (y - r.base) / pageBytes < (r.setByte a b).pages.size) (ih (setByte_whole whole _ _) (Nat.le_succ_of_le ha) hy) (setByte_byte whole _ _ ha hy)
      (by rw [size]) (fun e => by rw [e]) rfl fun _ => rfl

theorem loadWord_same {r s : Region} {a : Nat} : ∀ {n : Nat}, (∀ y, a ≤ y → y < a + n → r.byte y = s.byte y) → r.loadWord a n = s.loadWord a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Region.loadWord, Region.loadWord, h a (Nat.le_refl _) (by omega), loadWord_same (a := a + 1) fun y l u => h y (by omega) (by omega)]

def joined : Word → Nat → Word
  | _, 0 => 0
  | w, n + 1 => w.toUInt8.toUInt64 ||| (joined (w >>> 8) n <<< 8)

theorem loadWord_joined {r : Region} {a : Nat} {w : Word} : ∀ {n : Nat}, (∀ k, k < n → r.byte (a + k) = wordByte w k) → r.loadWord a n = joined w n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Region.loadWord, joined, show r.byte a = _ from h 0 (by omega), loadWord_joined (a := a + 1) (w := w >>> 8) fun k lt => by
      rw [show a + 1 + k = a + (k + 1) by omega]; exact h (k + 1) (by omega)]
    rfl

theorem joined_bits (n : Nat) : ∀ (w : Word) (i : Nat), i < 64 → (joined w n).toBitVec.getLsbD i = (decide (i < 8 * n) && w.toBitVec.getLsbD i) := by
  induction n with
  | zero => intro w i _; simp [joined]
  | succ n ih =>
    intro w i hi
    rw [joined]
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or, UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, UInt64.toBitVec_toUInt8]
    rw [show (UInt64.toBitVec 8 % 64 : BitVec 64) = 8#64 from rfl, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
    by_cases low : i < 8
    · simp [low, hi]; omega
    · have := ih (w >>> 8) (i - 8) (by omega)
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, this]
      simp [low, hi, show 8 + (i - 8) = i by omega]
      rw [show decide (i - 8 < 8 * n) = decide (i < 8 * (n + 1)) from decide_eq_decide.mpr (by omega)]

theorem joined_eight (w : Word) : joined w 8 = w := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [joined_bits 8 w i hi]
  simp [hi]

end Martel.Semantics
