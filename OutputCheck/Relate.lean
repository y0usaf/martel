import OutputCheck.MemProof

namespace OutputCheck

def base (w : World) : Nat → Nat
  | 1 => w.sp
  | 2 => w.mmap
  | 3 => w.strs
  | _ => 0

def base0 : Nat → Nat
  | 1 => sp0
  | 2 => mmap0
  | 3 => strs0
  | _ => 0

def VR (w : World) (t v v' : Nat) : Prop :=
  v < 2 ^ 64 ∧ v' < 2 ^ 64 ∧
  (t = 4 ∨ (t = 5 ∧ v % 256 = v' % 256) ∨ (t < 4 ∧ (v + base w t) % 2 ^ 64 = (v' + base0 t) % 2 ^ 64))

structure Facts (w : World) (p : Prog) : Prop where
  text : 0x400000 ≤ p.textHi
  data : p.textHi ≤ p.dataLo
  data2 : p.dataLo ≤ p.dataHi
  data3 : p.dataHi ≤ 0x10000000
  args : p.argv.length ≤ 100
  strs : (strBytes p.argv).length ≤ 4096
  l : w.Linux p

theorem facts (w : World) (p : Prog) (h : progOk p = true) (l : w.Linux p) : Facts w p := by
  simp only [progOk, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, l⟩

def move (w : World) (t a : Nat) : Nat := a + base w t - base0 t

theorem tag_cases {p : Prog} {mapped : Bool} {t a n : Nat} (h : region p mapped t a n = true) :
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  unfold region at h
  split at h <;> simp_all

theorem region0 {p : Prog} {mapped : Bool} {a n : Nat} : region p mapped 0 a n = true ↔
    (0x400000 ≤ a ∧ a + n ≤ p.textHi) ∨ (p.dataLo ≤ a ∧ a + n ≤ p.dataHi) := by
  simp [region, within]

theorem region1 {p : Prog} {mapped : Bool} {a n : Nat} : region p mapped 1 a n = true ↔
    0x7ffffffce000 ≤ a ∧ a + n ≤ 0x7ffffffde000 + 8 * (p.argv.length + 2) := by
  simp [region, within, sp0]

theorem region2 {p : Prog} {mapped : Bool} {a n : Nat} : region p mapped 2 a n = true ↔
    mapped = true ∧ 0x7f0000000000 ≤ a ∧ a + n ≤ 0x7f0001000000 := by
  simp [region, within, mmap0]

theorem region3 {p : Prog} {mapped : Bool} {a n : Nat} : region p mapped 3 a n = true ↔
    0x7fffffffe000 ≤ a ∧ a + n ≤ 0x7fffffffe000 + (strBytes p.argv).length := by
  simp [region, within, strs0]

theorem region_mono {p : Prog} {mapped : Bool} {t a n : Nat} (h : region p mapped t a n = true) :
    region p true t a n = true := by
  unfold region at *
  split at h <;> simp_all

theorem region_part {p : Prog} {mapped : Bool} {t a n b k : Nat} (h : region p mapped t a n = true)
    (h1 : a ≤ b) (h2 : b + k ≤ a + n) : region p mapped t b k = true := by
  rcases tag_cases h with e | e | e | e <;> subst e
  · rw [region0] at *; omega
  · rw [region1] at *; omega
  · rw [region2] at *; obtain ⟨h3, h4⟩ := h; exact ⟨h3, by omega⟩
  · rw [region3] at *; omega

theorem region_move {w : World} {p : Prog} {mapped : Bool} {t a a' n : Nat} (f : Facts w p)
    (h : region p mapped t a n = true) (hv : VR w t a a') : a' = move w t a := by
  obtain ⟨_, _, _, _, _, _, l⟩ := f
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, _, _, _⟩ := l
  unfold VR at hv
  unfold move
  simp only [stackHi] at *
  rcases tag_cases h with e | e | e | e <;> subst e <;> simp only [base, base0, sp0, mmap0, strs0] at *
  · rw [region0] at h; omega
  · rw [region1] at h; omega
  · rw [region2] at h; omega
  · rw [region3] at h; omega

theorem region_low {w : World} {p : Prog} {mapped : Bool} {t a n : Nat} (f : Facts w p)
    (h : region p mapped t a n = true) :
    a + n < 2 ^ 47 ∧ move w t a + n < 2 ^ 47 ∧ 0x10000 ≤ a ∧ 0x10000 ≤ move w t a ∧
    move w t a + base0 t = a + base w t := by
  obtain ⟨_, _, _, _, _, _, l⟩ := f
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, _, _, _⟩ := l
  unfold move
  simp only [stackHi] at *
  rcases tag_cases h with e | e | e | e <;> subst e <;> simp only [base, base0, sp0, mmap0, strs0] at *
  · rw [region0] at h; omega
  · rw [region1] at h; omega
  · rw [region2] at h; omega
  · rw [region3] at h; omega

theorem region_apart {w : World} {p : Prog} {m m1 : Bool} {t a n t1 b k : Nat} (f : Facts w p)
    (h : region p m t a n = true) (h1 : region p m1 t1 b k = true) (hk : 0 < k) (hn : 0 < n) :
    (t = t1 ∧ move w t a + b = move w t1 b + a) ∨
    ((a + n ≤ b ∨ b + k ≤ a) ∧ (move w t a + n ≤ move w t1 b ∨ move w t1 b + k ≤ move w t a)) := by
  obtain ⟨_, _, _, _, _, _, l⟩ := f
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, _, _, _⟩ := l
  unfold move
  simp only [stackHi] at *
  rcases tag_cases h with e | e | e | e <;> subst e <;>
  rcases tag_cases h1 with e | e | e | e <;> subst e <;>
  simp only [base, base0, sp0, mmap0, strs0, region0, region1, region2, region3, true_and] at * <;> omega

structure MR (w : World) (p : Prog) (mapped : Bool) (ws slots ws' : Mem) : Prop where
  bytes : ∀ t a, region p mapped t a 1 = true → (t = 0 ∨ t = 2 ∨ memGet ws a ≠ 256) → slotAt slots a = 0 →
    readByte (bg w p) ws' (move w t a) = readByte (cbg p) ws a
  words : ∀ t a, region p mapped t a 8 = true → a % 8 = 0 → slotAt slots a ≠ 0 →
    VR w (slotAt slots a) (readBytes (cbg p) ws a 8) (readBytes (bg w p) ws' (move w t a) 8)
  fresh : mapped = false → ∀ a, region p true 2 a 1 = true →
    memGet ws a = 256 ∧ slotAt slots a = 0 ∧ memGet ws' (move w 2 a) = 256

theorem mr_plain {w : World} {p : Prog} {mapped : Bool} {ws slots ws' : Mem} {t a n v : Nat} (f : Facts w p)
    (hm : MR w p mapped ws slots ws') (h : region p mapped t a n = true) (hn : 0 < n)
    (hs : ∀ i, i < n → slotAt slots (a + i) = 0) :
    MR w p mapped (writeBytes ws a n v) slots (writeBytes ws' (move w t a) n v) := by
  constructor
  · intro t1 b hb hw h0
    rw [write_readByte, write_readByte]
    rcases region_apart f h hb (by omega) hn with ⟨e, ho⟩ | ⟨h1, h2⟩
    · subst e
      by_cases hc : a ≤ b ∧ b < a + n
      · have hc' : move w t a ≤ move w t b ∧ move w t b < move w t a + n := by omega
        rw [ite_eq_left hc, ite_eq_left hc', show move w t b - move w t a = b - a by omega]
      · have hc' : ¬ (move w t a ≤ move w t b ∧ move w t b < move w t a + n) := by omega
        rw [ite_eq_right hc, ite_eq_right hc']
        rw [write_get, ite_eq_right hc] at hw
        exact hm.bytes t b hb hw h0
    · have hc : ¬ (a ≤ b ∧ b < a + n) := by omega
      have hc' : ¬ (move w t a ≤ move w t1 b ∧ move w t1 b < move w t a + n) := by omega
      rw [ite_eq_right hc, ite_eq_right hc']
      rw [write_get, ite_eq_right hc] at hw
      exact hm.bytes t1 b hb hw h0
  · intro t1 b hb h8 h0
    have hd : b + 8 ≤ a ∨ a + n ≤ b := by
      apply Classical.byContradiction
      intro hx
      have hx' : ∃ i, i < n ∧ (a + i) / 8 = b / 8 := by
        by_cases hab : a ≤ b
        · exact ⟨b - a, by omega, by congr 1; omega⟩
        · exact ⟨0, hn, by omega⟩
      obtain ⟨i, hi, he⟩ := hx'
      apply h0
      have := hs i hi
      simp only [slotAt, Nat.shiftRight_eq_div_pow] at this ⊢
      rw [show (2 : Nat) ^ 3 = 8 from rfl] at *
      rw [← he]
      exact this
    have hd' : move w t1 b + 8 ≤ move w t a ∨ move w t a + n ≤ move w t1 b := by
      rcases region_apart f h hb (by omega) hn with ⟨_, ho⟩ | ⟨_, h2⟩ <;> omega
    rw [readBytes_other _ _ _ _ _ _ _ hd, readBytes_other _ _ _ _ _ _ _ hd']
    exact hm.words t1 b hb h8 h0
  · intro hf b hb
    obtain ⟨f1, f2, f3⟩ := hm.fresh hf b hb
    have ht : t ≠ 2 := by
      intro e; subst e
      rw [region2] at h
      simp [hf] at h
    rcases region_apart f h hb (by omega) hn with ⟨e, _⟩ | ⟨h1, h2⟩
    · exact absurd e ht
    · have hc : ¬ (a ≤ b ∧ b < a + n) := by omega
      have hc' : ¬ (move w t a ≤ move w 2 b ∧ move w 2 b < move w t a + n) := by omega
      refine ⟨?_, f2, ?_⟩
      · rw [write_get, ite_eq_right hc]; exact f1
      · rw [write_get, ite_eq_right hc']; exact f3

theorem vr_eq {w : World} {v v' : Nat} (h : VR w 0 v v') : v' = v := by
  unfold VR at h
  simp only [base, base0] at h
  omega

theorem vr_num {w : World} {v : Nat} (h : v < 2 ^ 64) : VR w 0 v v :=
  ⟨h, h, Or.inr (Or.inr ⟨by omega, by simp [base, base0]⟩)⟩

theorem vr_tag {w : World} {t v v' : Nat} (h : VR w t v v') : t < 256 := by
  unfold VR at h; omega

theorem mr_word {w : World} {p : Prog} {mapped : Bool} {ws slots ws' : Mem} {t a s v v' : Nat} (f : Facts w p)
    (hm : MR w p mapped ws slots ws') (h : region p mapped t a 8 = true) (ha : a % 8 = 0) (hv : VR w s v v') :
    MR w p mapped (writeBytes ws a 8 v) (setSlot slots a s) (writeBytes ws' (move w t a) 8 v') := by
  have hs := vr_tag hv
  constructor
  · intro t1 b hb hw h0
    rw [slot_set _ _ _ _ hs] at h0
    rw [write_readByte, write_readByte]
    rcases region_apart f h hb (by omega) (by omega) with ⟨e, ho⟩ | ⟨h1, h2⟩
    · subst e
      by_cases hc : a ≤ b ∧ b < a + 8
      · have hc' : move w t a ≤ move w t b ∧ move w t b < move w t a + 8 := by omega
        have he : b / 8 = a / 8 := by omega
        rw [ite_eq_left he] at h0
        subst h0
        rw [ite_eq_left hc, ite_eq_left hc', show move w t b - move w t a = b - a by omega, vr_eq hv]
      · have hc' : ¬ (move w t a ≤ move w t b ∧ move w t b < move w t a + 8) := by omega
        have he : ¬ b / 8 = a / 8 := by omega
        rw [ite_eq_right he] at h0
        rw [ite_eq_right hc, ite_eq_right hc']
        rw [write_get, ite_eq_right hc] at hw
        exact hm.bytes t b hb hw h0
    · have hc : ¬ (a ≤ b ∧ b < a + 8) := by omega
      have hc' : ¬ (move w t a ≤ move w t1 b ∧ move w t1 b < move w t a + 8) := by omega
      have he : ¬ b / 8 = a / 8 := by omega
      rw [ite_eq_right he] at h0
      rw [ite_eq_right hc, ite_eq_right hc']
      rw [write_get, ite_eq_right hc] at hw
      exact hm.bytes t1 b hb hw h0
  · intro t1 b hb h8 h0
    rw [slot_set _ _ _ _ hs] at h0 ⊢
    by_cases he : b / 8 = a / 8
    · have hba : b = a := by omega
      subst hba
      have hmv : move w t1 b = move w t b := by
        rcases region_apart f h hb (by omega) (by omega) with ⟨e, ho⟩ | ⟨h1, h2⟩
        · subst e; rfl
        · omega
      rw [ite_eq_left rfl, hmv, write_readBytes _ _ _ _ hv.1, write_readBytes _ _ _ _ hv.2.1]
      exact hv
    · rw [ite_eq_right he] at h0 ⊢
      have hd : b + 8 ≤ a ∨ a + 8 ≤ b := by omega
      have hd' : move w t1 b + 8 ≤ move w t a ∨ move w t a + 8 ≤ move w t1 b := by
        rcases region_apart f h hb (by omega) (by omega) with ⟨_, ho⟩ | ⟨_, h2⟩ <;> omega
      rw [readBytes_other _ _ _ _ _ _ _ hd, readBytes_other _ _ _ _ _ _ _ hd']
      exact hm.words t1 b hb h8 h0
  · intro hf b hb
    obtain ⟨f1, f2, f3⟩ := hm.fresh hf b hb
    have ht : t ≠ 2 := by
      intro e; subst e
      rw [region2] at h
      simp [hf] at h
    have _ := region2.1 hb
    rcases region_apart f h hb (by omega) (by omega) with ⟨e, _⟩ | ⟨h1, h2⟩
    · exact absurd e ht
    · have hc : ¬ (a ≤ b ∧ b < a + 8) := by omega
      have hc' : ¬ (move w t a ≤ move w 2 b ∧ move w 2 b < move w t a + 8) := by omega
      have he : ¬ b / 8 = a / 8 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [write_get, ite_eq_right hc]; exact f1
      · rw [slot_set _ _ _ _ hs, ite_eq_right he]; exact f2
      · rw [write_get, ite_eq_right hc']; exact f3

theorem slow_lt (bg : Nat → Nat) (hb : ∀ a, bg a < 256) (m : Mem) : ∀ n a, readBytesSlow bg m a n < 256 ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [readBytesSlow]
  | succ k ih =>
    intro a
    have h1 : readByte bg m a < 256 := by
      unfold readByte
      by_cases h : memGet m a = 256
      · simp [h, hb]
      · have : memGet m a ≤ 256 := by
          unfold memGet
          simp only []
          split
          · omega
          · exact Nat.le_trans Nat.and_le_right (by omega)
        simp [h]; omega
    unfold readBytesSlow
    rw [or_shift _ _ h1, Nat.pow_succ]
    have := ih (a + 1)
    omega

theorem cbg_lt (p : Prog) (a : Nat) : cbg p a < 256 := by
  unfold cbg
  split
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  · omega

theorem read_lt (p : Prog) (m : Mem) (a n : Nat) (h : n ≤ 8) : readBytes (cbg p) m a n < 2 ^ 64 := by
  rw [readBytes_slow]
  exact Nat.lt_of_lt_of_le (slow_lt _ (cbg_lt p) m n a) (Nat.pow_le_pow_right (n := 256) (by omega) h)

theorem read_same {w : World} {p : Prog} {mapped : Bool} {ws slots ws' : Mem} {t a n : Nat} (f : Facts w p)
    (hm : MR w p mapped ws slots ws') (h : region p mapped t a n = true)
    (hk : t = 0 ∨ t = 2 ∨ ∀ i, i < n → memGet ws (a + i) ≠ 256)
    (hs : ∀ i, i < n → slotAt slots (a + i) = 0) :
    readBytes (bg w p) ws' (move w t a) n = readBytes (cbg p) ws a n := by
  rw [readBytes_slow, readBytes_slow]
  apply slow_congr
  intro i hi
  have hr : region p mapped t (a + i) 1 = true := region_part h (by omega) (by omega)
  have l1 := region_low f h
  have l2 := region_low f hr
  rw [show move w t a + i = move w t (a + i) by omega]
  apply hm.bytes t (a + i) hr _ (hs i hi)
  rcases hk with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (h i hi))

end OutputCheck
