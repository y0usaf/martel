import LeanGrep.Spec

namespace LeanGrep

structure Plan (p : ByteArray) where
  a1 : Nat
  a2 : Nat
  hi : Nat
  h1 : a1 ≤ hi
  h2 : a2 ≤ hi
  hm : hi < p.size

theorem prefilter_complete {h p : ByteArray} {i : Nat} (pl : Plan p) (hocc : OccursAt h p i) :
    byteAt h (i + pl.a1) = byteAt p pl.a1 ∧ byteAt h (i + pl.a2) = byteAt p pl.a2 :=
  ⟨hocc.2 _ (Nat.lt_of_le_of_lt pl.h1 pl.hm), hocc.2 _ (Nat.lt_of_le_of_lt pl.h2 pl.hm)⟩

theorem verify_in_bounds {i m n off : Nat} (hi : i + m ≤ n) (ho : off < m) : i + off < n := by
  omega

theorem vector_load_in_bounds {p : ByteArray} {n s : Nat} (pl : Plan p) (hs : s + 64 + pl.hi ≤ n) :
    ∀ k, k < 64 → s + k + pl.a1 < n ∧ s + k + pl.a2 < n := by
  intro k hk
  have := pl.h1
  have := pl.h2
  omega

theorem tail_fits_one_chunk {h p : ByteArray} {s : Nat} (pl : Plan p) (hs : ¬ s + 64 + pl.hi ≤ h.size) :
    ∀ c, s ≤ c → c + p.size ≤ h.size → c < s + 64 ∧ c + pl.a1 < h.size ∧ c + pl.a2 < h.size := by
  intro c _ hc
  have := pl.h1
  have := pl.h2
  have := pl.hm
  omega

def maskBit (h p : ByteArray) (pl : Plan p) (s k : Nat) : Bool :=
  byteAt h (s + k + pl.a1) == byteAt p pl.a1 && byteAt h (s + k + pl.a2) == byteAt p pl.a2

theorem chunk_skip_sound {h p : ByteArray} {s : Nat} (pl : Plan p)
    (hmask : ∀ k, k < 64 → maskBit h p pl s k = false) :
    ∀ j, s ≤ j → j < s + 64 → ¬ OccursAt h p j := by
  intro j hj1 hj2 hocc
  obtain ⟨k, rfl⟩ : ∃ k, j = s + k := ⟨j - s, by omega⟩
  have hm := hmask k (by omega)
  have ⟨e1, e2⟩ := prefilter_complete pl hocc
  simp [maskBit, e1, e2] at hm

def verifyFrom (h p : ByteArray) (c : Nat) (hc : c + p.size ≤ h.size) (j : Nat) : Bool :=
  if hj : j < p.size then
    if h[c + j]'(by omega) = p[j] then verifyFrom h p c hc (j + 1) else false
  else true
termination_by p.size - j

theorem verifyFrom_iff (h p : ByteArray) (c : Nat) (hc : c + p.size ≤ h.size) :
    ∀ d j, p.size - j = d →
      (verifyFrom h p c hc j = true ↔ ∀ k, j ≤ k → k < p.size → byteAt h (c + k) = byteAt p k) := by
  intro d
  induction d with
  | zero =>
    intro j hd
    unfold verifyFrom
    have : ¬ j < p.size := by omega
    simp only [this, dite_false, true_iff]
    intro k hk1 hk2
    omega
  | succ d ih =>
    intro j hd
    have hj : j < p.size := by omega
    unfold verifyFrom
    simp only [hj, dite_true]
    split
    · rename_i heq
      rw [ih (j + 1) (by omega)]
      constructor
      · intro hall k hk1 hk2
        by_cases hkj : k = j
        · subst hkj
          rw [byteAt_of_lt (by omega), byteAt_of_lt hk2]
          exact heq
        · exact hall k (by omega) hk2
      · intro hall k hk1 hk2
        exact hall k (by omega) hk2
    · rename_i hne
      simp only [Bool.false_eq_true, false_iff]
      intro hall
      apply hne
      have := hall j (Nat.le_refl j) hj
      rw [byteAt_of_lt (by omega), byteAt_of_lt hj] at this
      exact this

theorem verify_iff {h p : ByteArray} {c : Nat} (hc : c + p.size ≤ h.size) :
    verifyFrom h p c hc 0 = true ↔ OccursAt h p c := by
  rw [verifyFrom_iff h p c hc _ 0 rfl]
  constructor
  · intro hall
    exact ⟨hc, fun k hk => hall k (Nat.zero_le k) hk⟩
  · intro hocc k _ hk
    exact hocc.2 k hk

theorem not_occ_of_anchor {h p : ByteArray} {c : Nat} (pl : Plan p)
    (h1 : c + pl.a1 < h.size) (h2 : c + pl.a2 < h.size)
    (hn : ¬ (h[c + pl.a1] = p[pl.a1]'(Nat.lt_of_le_of_lt pl.h1 pl.hm) ∧
             h[c + pl.a2] = p[pl.a2]'(Nat.lt_of_le_of_lt pl.h2 pl.hm))) :
    ¬ OccursAt h p c := by
  intro hocc
  have ⟨e1, e2⟩ := prefilter_complete pl hocc
  rw [byteAt_of_lt h1, byteAt_of_lt (Nat.lt_of_le_of_lt pl.h1 pl.hm)] at e1
  rw [byteAt_of_lt h2, byteAt_of_lt (Nat.lt_of_le_of_lt pl.h2 pl.hm)] at e2
  exact hn ⟨e1, e2⟩

def chunkFind (h p : ByteArray) (pl : Plan p) (s : Nat) (hs : s + 64 + pl.hi ≤ h.size) (k : Nat) :
    Option Nat :=
  if hk : k < 64 then
    if h[s + k + pl.a1]'(by have := pl.h1; omega) = p[pl.a1]'(Nat.lt_of_le_of_lt pl.h1 pl.hm) ∧
       h[s + k + pl.a2]'(by have := pl.h2; omega) = p[pl.a2]'(Nat.lt_of_le_of_lt pl.h2 pl.hm) then
      if hc : s + k + p.size ≤ h.size then
        if verifyFrom h p (s + k) hc 0 then some (s + k) else chunkFind h p pl s hs (k + 1)
      else chunkFind h p pl s hs (k + 1)
    else chunkFind h p pl s hs (k + 1)
  else none
termination_by 64 - k

theorem chunkFind_spec (h p : ByteArray) (pl : Plan p) (s : Nat) (hs : s + 64 + pl.hi ≤ h.size) :
    ∀ d k, 64 - k = d → FirstIn h p (s + k) (s + 64) (chunkFind h p pl s hs k) := by
  intro d
  induction d with
  | zero =>
    intro k hd
    unfold chunkFind
    have : ¬ k < 64 := by omega
    simp only [this, dite_false, FirstIn]
    intro j hj1 hj2
    omega
  | succ d ih =>
    intro k hd
    have hk : k < 64 := by omega
    have ihk := ih (k + 1) (by omega)
    have step : ¬ OccursAt h p (s + k) → FirstIn h p (s + k) (s + 64) (chunkFind h p pl s hs (k + 1)) := by
      intro hno
      revert ihk
      cases chunkFind h p pl s hs (k + 1) with
      | none =>
        simp only [FirstIn]
        intro hall j hj1 hj2
        by_cases hjk : j = s + k
        · subst hjk; exact hno
        · exact hall j (by omega) hj2
      | some c =>
        simp only [FirstIn]
        intro ⟨c1, c2, c3, c4⟩
        refine ⟨by omega, c2, c3, ?_⟩
        intro j hj1 hj2
        by_cases hjk : j = s + k
        · subst hjk; exact hno
        · exact c4 j (by omega) hj2
    unfold chunkFind
    simp only [hk, dite_true]
    split
    · rename_i hanc
      split
      · rename_i hc
        split
        · rename_i hv
          simp only [FirstIn]
          refine ⟨Nat.le_refl _, by omega, (verify_iff hc).1 hv, ?_⟩
          intro j hj1 hj2
          omega
        · rename_i hv
          exact step (fun ho => hv ((verify_iff hc).2 ho))
      · rename_i hc
        exact step (fun ho => hc ho.1)
    · rename_i hanc
      exact step (not_occ_of_anchor pl (by have := pl.h1; omega) (by have := pl.h2; omega) hanc)

def tailFind (h p : ByteArray) (pl : Plan p) (c : Nat) : Option Nat :=
  if hc : c + p.size ≤ h.size then
    if h[c + pl.a1]'(by have := pl.h1; have := pl.hm; omega) = p[pl.a1]'(Nat.lt_of_le_of_lt pl.h1 pl.hm) ∧
       h[c + pl.a2]'(by have := pl.h2; have := pl.hm; omega) = p[pl.a2]'(Nat.lt_of_le_of_lt pl.h2 pl.hm) then
      if verifyFrom h p c hc 0 then some c else tailFind h p pl (c + 1)
    else tailFind h p pl (c + 1)
  else none
termination_by h.size + 1 - c

theorem tailFind_spec (h p : ByteArray) (pl : Plan p) :
    ∀ d c, h.size + 1 - c = d → FirstFrom h p c (tailFind h p pl c) := by
  intro d
  induction d with
  | zero =>
    intro c hd
    unfold tailFind
    have : ¬ c + p.size ≤ h.size := by omega
    simp only [this, dite_false, FirstFrom]
    intro j hj ho
    have := ho.1
    omega
  | succ d ih =>
    intro c hd
    unfold tailFind
    split
    · rename_i hc
      have ihc := ih (c + 1) (by omega)
      have step : ¬ OccursAt h p c → FirstFrom h p c (tailFind h p pl (c + 1)) := by
        intro hno
        revert ihc
        cases tailFind h p pl (c + 1) with
        | none =>
          simp only [FirstFrom]
          intro hall j hj
          by_cases hjc : j = c
          · subst hjc; exact hno
          · exact hall j (by omega)
        | some r =>
          simp only [FirstFrom]
          intro ⟨r1, r2, r3⟩
          refine ⟨by omega, r2, ?_⟩
          intro j hj1 hj2
          by_cases hjc : j = c
          · subst hjc; exact hno
          · exact r3 j (by omega) hj2
      split
      · split
        · rename_i hv
          simp only [FirstFrom]
          refine ⟨Nat.le_refl _, (verify_iff hc).1 hv, ?_⟩
          intro j hj1 hj2
          omega
        · rename_i hv
          exact step (fun ho => hv ((verify_iff hc).2 ho))
      · rename_i hanc
        exact step (not_occ_of_anchor pl (by have := pl.h1; have := pl.hm; omega)
          (by have := pl.h2; have := pl.hm; omega) hanc)
    · rename_i hc
      simp only [FirstFrom]
      intro j hj ho
      have := ho.1
      omega

def find (h p : ByteArray) (pl : Plan p) (s : Nat) : Option Nat :=
  if hs : s + 64 + pl.hi ≤ h.size then
    match chunkFind h p pl s hs 0 with
    | some c => some c
    | none => find h p pl (s + 64)
  else tailFind h p pl s
termination_by h.size - s

theorem find_spec (h p : ByteArray) (pl : Plan p) :
    ∀ d s, h.size - s = d → FirstFrom h p s (find h p pl s) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hd
    unfold find
    split
    · rename_i hs
      have hc := chunkFind_spec h p pl s hs _ 0 rfl
      simp only [Nat.add_zero] at hc
      revert hc
      cases chunkFind h p pl s hs 0 with
      | some c =>
        simp only [FirstIn, FirstFrom]
        intro ⟨c1, _, c3, c4⟩
        exact ⟨c1, c3, c4⟩
      | none =>
        simp only [FirstIn]
        intro hnone
        have hrec := ih (h.size - (s + 64)) (by have := pl.hm; omega) (s + 64) rfl
        revert hrec
        cases find h p pl (s + 64) with
        | none =>
          simp only [FirstFrom]
          intro hall j hj
          by_cases hjs : j < s + 64
          · exact hnone j hj hjs
          · exact hall j (by omega)
        | some c =>
          simp only [FirstFrom]
          intro ⟨c1, c2, c3⟩
          refine ⟨by omega, c2, ?_⟩
          intro j hj1 hj2
          by_cases hjs : j < s + 64
          · exact hnone j hj1 hjs
          · exact c3 j (by omega) hj2
    · exact tailFind_spec h p pl _ s rfl

def lineStart (h : ByteArray) (lo i : Nat) : Nat :=
  if lo < i then (if byteAt h (i - 1) = nl then i else lineStart h lo (i - 1)) else i
termination_by i

theorem lineStart_spec (h : ByteArray) (lo : Nat) :
    ∀ i, lo ≤ i →
      lo ≤ lineStart h lo i ∧ lineStart h lo i ≤ i ∧
      (lineStart h lo i = lo ∨ byteAt h (lineStart h lo i - 1) = nl) ∧
      ∀ k, lineStart h lo i ≤ k → k < i → byteAt h k ≠ nl := by
  intro i
  induction i with
  | zero =>
    intro hi
    unfold lineStart
    have : ¬ lo < 0 := by omega
    simp only [this, ite_false]
    refine ⟨hi, Nat.le_refl _, Or.inl (by omega), ?_⟩
    intro k hk1 hk2
    omega
  | succ i ih =>
    intro hi
    unfold lineStart
    by_cases hlt : lo < i + 1
    · simp only [hlt, ite_true]
      split
      · rename_i hb
        refine ⟨hi, Nat.le_refl _, Or.inr hb, ?_⟩
        intro k hk1 hk2
        omega
      · rename_i hb
        simp only [Nat.add_sub_cancel] at hb ⊢
        obtain ⟨r1, r2, r3, r4⟩ := ih (by omega)
        refine ⟨r1, by omega, r3, ?_⟩
        intro k hk1 hk2
        by_cases hki : k = i
        · subst hki; exact hb
        · exact r4 k hk1 (by omega)
    · simp only [hlt, ite_false]
      refine ⟨hi, Nat.le_refl _, Or.inl (by omega), ?_⟩
      intro k hk1 hk2
      omega

def lineEnd (h : ByteArray) (j : Nat) : Nat :=
  if j < h.size then (if byteAt h j = nl then j else lineEnd h (j + 1)) else j
termination_by h.size - j

theorem lineEnd_spec (h : ByteArray) :
    ∀ d j, h.size - j = d → j ≤ h.size →
      j ≤ lineEnd h j ∧ lineEnd h j ≤ h.size ∧
      (lineEnd h j = h.size ∨ byteAt h (lineEnd h j) = nl) ∧
      ∀ k, j ≤ k → k < lineEnd h j → byteAt h k ≠ nl := by
  intro d
  induction d with
  | zero =>
    intro j hd hj
    unfold lineEnd
    have : ¬ j < h.size := by omega
    simp only [this, ite_false]
    refine ⟨Nat.le_refl _, hj, Or.inl (by omega), ?_⟩
    intro k hk1 hk2
    omega
  | succ d ih =>
    intro j hd hj
    unfold lineEnd
    have hlt : j < h.size := by omega
    simp only [hlt, ite_true]
    split
    · rename_i hb
      refine ⟨Nat.le_refl _, hj, Or.inr hb, ?_⟩
      intro k hk1 hk2
      omega
    · rename_i hb
      obtain ⟨r1, r2, r3, r4⟩ := ih (j + 1) (by omega) (by omega)
      refine ⟨by omega, r2, r3, ?_⟩
      intro k hk1 hk2
      by_cases hkj : k = j
      · subst hkj; exact hb
      · exact r4 k (by omega) hk2

theorem lineEnd_isLineEnd {h : ByteArray} {t j : Nat} (htj : t ≤ j) (hj : j ≤ h.size)
    (hno : ∀ k, t ≤ k → k < j → byteAt h k ≠ nl) : IsLineEnd h t (lineEnd h j) := by
  obtain ⟨r1, r2, r3, r4⟩ := lineEnd_spec h _ j rfl hj
  refine ⟨by omega, r2, r3, ?_⟩
  intro k hk1 hk2
  by_cases hkj : k < j
  · exact hno k hk1 hkj
  · exact r4 k (by omega) hk2

theorem line_partition (h : ByteArray) (k : Nat) (hk : k < h.size) :
    IsLineStart h (lineStart h 0 k) ∧ IsLineEnd h (lineStart h 0 k) (lineEnd h k) ∧
      lineStart h 0 k ≤ k ∧ k ≤ lineEnd h k := by
  obtain ⟨_, s2, s3, s4⟩ := lineStart_spec h 0 k (Nat.zero_le k)
  obtain ⟨e1, _, _, _⟩ := lineEnd_spec h _ k rfl (by omega)
  refine ⟨⟨by omega, s3⟩, lineEnd_isLineEnd s2 (by omega) s4, s2, e1⟩

def scan (h p : ByteArray) (pl : Plan p) (s : Nat) : List (Nat × Nat) :=
  match hf : find h p pl s with
  | none => []
  | some i => (lineStart h s i, lineEnd h (i + p.size)) :: scan h p pl (lineEnd h (i + p.size) + 1)
termination_by h.size + 1 - s
decreasing_by
  have hs := find_spec h p pl _ s rfl
  rw [hf] at hs
  obtain ⟨c1, c2, _⟩ := hs
  have := c2.1
  have := pl.hm
  obtain ⟨e1, e2, _⟩ := lineEnd_spec h _ (i + p.size) rfl c2.1
  omega

def grepLines (h p : ByteArray) (pl : Plan p) : List (Nat × Nat) := scan h p pl 0

def Boundary (h : ByteArray) (s : Nat) : Prop := s = 0 ∨ byteAt h (s - 1) = nl ∨ h.size < s

theorem scan_spec (h p : ByteArray) (pl : Plan p) (hp : NoNewline p) :
    ∀ d s, h.size + 1 - s = d → Boundary h s →
      (∀ t e, (t, e) ∈ scan h p pl s ↔ s ≤ t ∧ MatchingLine h p t ∧ IsLineEnd h t e) ∧
      (scan h p pl s).Pairwise (fun a b => a.2 < b.1) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro s hd hb
    have hfs := find_spec h p pl _ s rfl
    unfold scan
    split
    · rename_i hf
      rw [hf] at hfs
      simp only [FirstFrom] at hfs
      refine ⟨?_, List.Pairwise.nil⟩
      intro t e
      simp only [List.not_mem_nil, false_iff]
      intro ⟨hst, ⟨_, i, hti, hocc, _⟩, _⟩
      exact hfs i (by omega) hocc
    · rename_i i hf
      rw [hf] at hfs
      obtain ⟨hsi, hocc, hfirst⟩ := hfs
      have hm := pl.hm
      have hin := hocc.1
      obtain ⟨l1, l2, l3, l4⟩ := lineStart_spec h s i hsi
      obtain ⟨e1, e2, e3, e4⟩ := lineEnd_spec h _ (i + p.size) rfl hin
      have hnoline : ∀ k, lineStart h s i ≤ k → k < lineEnd h (i + p.size) → byteAt h k ≠ nl := by
        intro k hk1 hk2
        by_cases hki : k < i
        · exact l4 k hk1 hki
        · by_cases hkm : k < i + p.size
          · have := hocc.2 (k - i) (by omega)
            rw [show i + (k - i) = k by omega] at this
            rw [this]
            exact hp (k - i) (by omega)
          · exact e4 k (by omega) hk2
      have hle : IsLineEnd h (lineStart h s i) (lineEnd h (i + p.size)) :=
        ⟨by omega, e2, e3, hnoline⟩
      have hstart : IsLineStart h (lineStart h s i) := by
        refine ⟨by omega, ?_⟩
        rcases l3 with l3 | l3
        · rcases hb with hb | hb | hb
          · left; omega
          · right; rw [l3]; exact hb
          · omega
        · right; exact l3
      have hmatch : MatchingLine h p (lineStart h s i) :=
        ⟨hstart, i, l2, hocc, fun k hk1 hk2 => hnoline k hk1 (by omega)⟩
      have hb' : Boundary h (lineEnd h (i + p.size) + 1) := by
        rcases e3 with e3 | e3
        · right; right; omega
        · right; left; simpa using e3
      obtain ⟨ihm, ihp⟩ := ih (h.size + 1 - (lineEnd h (i + p.size) + 1)) (by omega)
        (lineEnd h (i + p.size) + 1) rfl hb'
      refine ⟨?_, ?_⟩
      · intro t e
        rw [List.mem_cons, ihm]
        constructor
        · intro hmem
          rcases hmem with heq | ⟨ht, hml, hle'⟩
          · simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ⟨l1, hmatch, hle⟩
          · exact ⟨by omega, hml, hle'⟩
        · intro ⟨hst, hml, hle'⟩
          obtain ⟨⟨ht1, ht2⟩, j, htj, hoccj, hnoj⟩ := hml
          by_cases hlt : t < lineStart h s i
          · exfalso
            rcases l3 with l3 | l3
            · omega
            · have hj : j + p.size ≤ lineStart h s i - 1 := by
                by_cases hc : lineStart h s i - 1 < j + p.size
                · exact absurd l3 (hnoj _ (by omega) hc)
                · omega
              exact hfirst j (by omega) (by omega) hoccj
          · by_cases hgt : t ≤ lineEnd h (i + p.size)
            · left
              have htl : t = lineStart h s i := by
                by_cases heqt : t = lineStart h s i
                · exact heqt
                · rcases ht2 with ht2 | ht2
                  · omega
                  · exact absurd ht2 (hnoline (t - 1) (by omega) (by omega))
              subst htl
              rw [isLineEnd_unique hle' hle]
            · right
              exact ⟨by omega, ⟨⟨ht1, ht2⟩, j, htj, hoccj, hnoj⟩, hle'⟩
      · refine List.Pairwise.cons ?_ ihp
        intro b hbm
        have := (ihm b.1 b.2).1 hbm
        simp only at this ⊢
        omega

theorem grepLines_sound {h p : ByteArray} (pl : Plan p) (hp : NoNewline p) {t e : Nat}
    (hmem : (t, e) ∈ grepLines h p pl) : MatchingLine h p t ∧ IsLineEnd h t e :=
  (((scan_spec h p pl hp _ 0 rfl (Or.inl rfl)).1 t e).1 hmem).2

theorem grepLines_complete {h p : ByteArray} (pl : Plan p) (hp : NoNewline p) {t : Nat}
    (hml : MatchingLine h p t) : ∃ e, (t, e) ∈ grepLines h p pl := by
  have ht := hml.1.1
  obtain ⟨_, _, _⟩ := lineEnd_spec h _ t rfl (Nat.le_of_lt ht)
  refine ⟨lineEnd h t, ((scan_spec h p pl hp _ 0 rfl (Or.inl rfl)).1 t _).2
    ⟨Nat.zero_le t, hml, lineEnd_isLineEnd (Nat.le_refl t) (Nat.le_of_lt ht) ?_⟩⟩
  intro k hk1 hk2
  omega

theorem grepLines_ordered {h p : ByteArray} (pl : Plan p) (hp : NoNewline p) :
    (grepLines h p pl).Pairwise (fun a b => a.2 < b.1) :=
  (scan_spec h p pl hp _ 0 rfl (Or.inl rfl)).2

theorem grepLines_nodup {h p : ByteArray} (pl : Plan p) (hp : NoNewline p) :
    (grepLines h p pl).Nodup := by
  unfold List.Nodup
  refine (grepLines_ordered (h := h) pl hp).imp_of_mem ?_
  intro a b ha _ hab heq
  subst heq
  have := (grepLines_sound pl hp (t := a.1) (e := a.2) ha).2.1
  omega

end LeanGrep
