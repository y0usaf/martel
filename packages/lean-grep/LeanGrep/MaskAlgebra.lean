import LeanGrep.Spec

namespace LeanGrep.MaskAlgebra

abbrev Cell := Bool × Bool

def scan : List Cell → Nat → Bool → List Nat
  | [], _, _ => []
  | (n, h) :: r, l, d =>
    if n then scan r (l + 1) false
    else if h && !d then l :: scan r l true
    else scan r l d

def hitLines : List Cell → Nat → List Nat
  | [], _ => []
  | (n, h) :: r, l =>
    if n then hitLines r (l + 1)
    else if h then l :: hitLines r l
    else hitLines r l

def clearToNL : List Cell → List Cell
  | [] => []
  | (n, h) :: r => if n then (n, h) :: r else (false, false) :: clearToNL r

def finalLine : List Cell → Nat → Nat
  | [], l => l
  | (n, _) :: r, l => finalLine r (if n then l + 1 else l)

def finalDone : List Cell → Bool → Bool
  | [], d => d
  | (n, h) :: r, d => finalDone r (if n then false else (d || h))

theorem scan_append (xs ys : List Cell) (l : Nat) (d : Bool) :
    scan (xs ++ ys) l d = scan xs l d ++ scan ys (finalLine xs l) (finalDone xs d) := by
  induction xs generalizing l d with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> cases d <;> simp [scan, finalLine, finalDone, ih]

theorem finalLine_append (xs ys : List Cell) (l : Nat) :
    finalLine (xs ++ ys) l = finalLine ys (finalLine xs l) := by
  induction xs generalizing l with
  | nil => rfl
  | cons c r ih => obtain ⟨n, h⟩ := c; simp [finalLine, ih]

theorem finalDone_append (xs ys : List Cell) (d : Bool) :
    finalDone (xs ++ ys) d = finalDone ys (finalDone xs d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons c r ih => obtain ⟨n, h⟩ := c; simp [finalDone, ih]

theorem done_eq_clear (xs : List Cell) (l : Nat) :
    scan xs l true = scan (clearToNL xs) l false := by
  induction xs generalizing l with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> simp [scan, clearToNL, ih]

theorem fused_hit_step (r : List Cell) (l : Nat) :
    scan ((false, true) :: r) l false = l :: scan (clearToNL r) l false := by
  simp [scan, done_eq_clear]

def blocks : List (List Cell) → Nat → Bool → List Nat
  | [], _, _ => []
  | b :: bs, l, d =>
    scan (if d then clearToNL b else b) l false ++ blocks bs (finalLine b l) (finalDone b d)

theorem blocks_eq_flat (bs : List (List Cell)) (l : Nat) (d : Bool) :
    blocks bs l d = scan bs.flatten l d := by
  induction bs generalizing l d with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatten_cons, scan_append, blocks, ih]
    cases d <;> simp [done_eq_clear]

theorem hitLines_ge (xs : List Cell) (l x : Nat) (hx : x ∈ hitLines xs l) : l ≤ x := by
  induction xs generalizing l with
  | nil => simp [hitLines] at hx
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> simp [hitLines] at hx
    · exact ih l hx
    · rcases hx with hx | hx
      · omega
      · exact ih l hx
    · have := ih (l + 1) hx; omega
    · have := ih (l + 1) hx; omega

theorem clear_mem (r : List Cell) (l x : Nat) :
    (x ∈ hitLines (clearToNL r) l → x ∈ hitLines r l) ∧
    (x ∈ hitLines r l → x = l ∨ x ∈ hitLines (clearToNL r) l) := by
  induction r generalizing l with
  | nil => simp [hitLines, clearToNL]
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> simp [hitLines, clearToNL] <;> (try exact ih l) <;> (try exact fun hx => Or.inr hx)
    constructor
    · intro hx; exact Or.inr ((ih l).1 hx)
    · intro hx; rcases hx with hx | hx
      · exact Or.inl hx
      · exact (ih l).2 hx

theorem scan_mem (xs : List Cell) (l x : Nat) :
    (x ∈ scan xs l false ↔ x ∈ hitLines xs l) ∧
    (x ∈ scan xs l true ↔ x ∈ hitLines (clearToNL xs) l) := by
  induction xs generalizing l with
  | nil => simp [scan, hitLines, clearToNL]
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> simp [scan, hitLines, clearToNL, ih]
    constructor
    · intro hx; rcases hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ((clear_mem r l x).1 hx)
    · intro hx; rcases hx with hx | hx
      · exact Or.inl hx
      · exact (clear_mem r l x).2 hx

theorem no_missed_no_spurious (xs : List Cell) (l x : Nat) :
    x ∈ scan xs l false ↔ x ∈ hitLines xs l := (scan_mem xs l x).1

theorem scan_bound (xs : List Cell) (l : Nat) (d : Bool) :
    ∀ x ∈ scan xs l d, l ≤ x ∧ (d = true → l < x) := by
  induction xs generalizing l d with
  | nil => simp [scan]
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    intro x hx
    cases n <;> cases h <;> cases d <;> simp [scan] at hx <;>
      first
      | (have := ih (l + 1) false x hx; exact ⟨by omega, fun _ => by omega⟩)
      | (have := ih l true x hx; exact ⟨by omega, fun _ => this.2 rfl⟩)
      | (have := ih l false x hx; exact ⟨this.1, fun hd => absurd hd (by decide)⟩)
      | (rcases hx with hx | hx
         · subst hx; exact ⟨Nat.le_refl _, fun hd => absurd hd (by decide)⟩
         · have := ih l true x hx; exact ⟨by omega, fun hd => absurd hd (by decide)⟩)

theorem scan_sorted (xs : List Cell) (l : Nat) (d : Bool) :
    List.Pairwise (· < ·) (scan xs l d) := by
  induction xs generalizing l d with
  | nil => simp [scan]
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    cases n <;> cases h <;> cases d <;> simp [scan, ih]
    intro x hx
    exact (scan_bound r l true x hx).2 rfl

theorem scan_nodup (xs : List Cell) (l : Nat) (d : Bool) : (scan xs l d).Nodup :=
  (scan_sorted xs l d).imp (fun h => Nat.ne_of_lt h)

theorem fused_mask_dedup_exact (bs : List (List Cell)) (l x : Nat) :
    (x ∈ blocks bs l false ↔ x ∈ hitLines bs.flatten l) ∧ (blocks bs l false).Nodup ∧
    List.Pairwise (· < ·) (blocks bs l false) := by
  rw [blocks_eq_flat]
  exact ⟨no_missed_no_spurious _ l x, scan_nodup _ l false, scan_sorted _ l false⟩

def EndsAtLine (c : List Cell) : Prop := c = [] ∨ ∃ p h, c = p ++ [(true, h)]

theorem finalDone_endsAtLine (c : List Cell) (hc : EndsAtLine c) (d : Bool) :
    finalDone c d = d ∨ finalDone c d = false := by
  rcases hc with rfl | ⟨p, h, rfl⟩
  · exact Or.inl rfl
  · right; rw [finalDone_append]; rfl

def chunks : List (List Cell) → Nat → List Nat
  | [], _ => []
  | c :: cs, l => scan c l false ++ chunks cs (finalLine c l)

theorem chunk_partition_invariance (cs : List (List Cell)) (l : Nat)
    (hcs : ∀ c ∈ cs, EndsAtLine c) :
    chunks cs l = scan cs.flatten l false := by
  induction cs generalizing l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatten_cons, scan_append, chunks, ih _ (fun c' h' => hcs c' (List.mem_cons_of_mem _ h'))]
    rcases finalDone_endsAtLine c (hcs c List.mem_cons_self) false with h | h <;> rw [h]

theorem chunk_partition_disjoint (cs : List (List Cell)) (l : Nat)
    (hcs : ∀ c ∈ cs, EndsAtLine c) : (chunks cs l).Nodup := by
  rw [chunk_partition_invariance cs l hcs]; exact scan_nodup _ _ _

theorem skip_line_after_match (pre rest : List Cell) (l : Nat)
    (hpre : ∀ c ∈ pre, c.1 = false) :
    scan (pre ++ rest) l true = scan rest l true := by
  induction pre with
  | nil => rfl
  | cons c r ih =>
    obtain ⟨n, h⟩ := c
    have hn : n = false := hpre (n, h) List.mem_cons_self
    subst hn
    have := ih (fun c hc => hpre c (List.mem_cons_of_mem _ hc))
    cases h <;> simpa [scan] using this

theorem dual_anchor_reject (h p : ByteArray) (i a1 a2 : Nat) (h1 : a1 < p.size) (h2 : a2 < p.size)
    (hm : byteAt h (i + a1) ≠ byteAt p a1 ∨ byteAt h (i + a2) ≠ byteAt p a2) :
    ¬ OccursAt h p i := by
  intro ⟨_, hocc⟩
  rcases hm with hm | hm
  · exact hm (hocc a1 h1)
  · exact hm (hocc a2 h2)

theorem stride_skip_sound (h p : ByteArray) (i s a1 a2 : Nat) (h1 : a1 < p.size) (h2 : a2 < p.size)
    (hm : ∀ k, k < s → byteAt h (i + k + a1) ≠ byteAt p a1 ∨ byteAt h (i + k + a2) ≠ byteAt p a2) :
    ∀ j, i ≤ j → j < i + s → ¬ OccursAt h p j := by
  intro j hj1 hj2
  have := hm (j - i) (by omega)
  rw [show i + (j - i) = j by omega] at this
  exact dual_anchor_reject h p j a1 a2 h1 h2 this

theorem rescan_from_line_end_sound (h p : ByteArray) (lo c e : Nat)
    (hfirst : ∀ j, lo ≤ j → j < c → ¬ OccursAt h p j)
    (hline : ∀ k, c ≤ k → k < e → byteAt h k ≠ nl) :
    ∀ j, lo ≤ j → j < e → ¬ OccursAt h p j ∨ (c ≤ j ∧ ∀ k, c ≤ k → k ≤ j → byteAt h k ≠ nl) := by
  intro j hj1 hj2
  by_cases hjc : j < c
  · exact Or.inl (hfirst j hj1 hjc)
  · exact Or.inr ⟨by omega, fun k hk1 hk2 => hline k hk1 (by omega)⟩

end LeanGrep.MaskAlgebra
