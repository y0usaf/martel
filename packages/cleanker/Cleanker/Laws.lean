import Cleanker.Clean

namespace Cleanker.Laws

open Cleanker.Core Cleanker.Meaning Cleanker.Read Cleanker.Rewrite Cleanker.Scan Cleanker.Policy Cleanker.Clean

def visible (t : Bytes) : Bytes := t.filter (!isSp ·)

def without (d : ByteArray) (p : Nat) : List Cut → Bytes
  | [] => slice d p d.size
  | c :: cs => slice d p c.s ++ c.rep.data.toList ++ without d c.e cs

@[simp] theorem visible_append {a b : Bytes} : visible (a ++ b) = visible a ++ visible b := List.filter_append ..

theorem visible_blank {t : Bytes} : allBlank t = true ↔ visible t = [] := by
  simp [allBlank, visible, List.filter_eq_nil_iff, List.all_eq_true]

theorem slice_split {d : ByteArray} {a m z} (h1 : a ≤ m) (h2 : m ≤ z) (h3 : z ≤ d.size) : slice d a z = slice d a m ++ slice d m z := by
  by_cases h : a = m
  · subst h; rw [slice_stop (Nat.le_refl _)]; rfl
  · rw [slice_cons (by omega) h3, slice_cons (z := m) (by omega) (by omega), slice_split (a := a + 1) (by omega) h2 h3]; rfl
termination_by m - a

theorem line_byte {d : ByteArray} {p e} (h : LineEnd d p e) (hs : e < d.size) : byte d e = 10 := by
  rcases h.2.1 with h | h
  · omega
  · simpa using h

inductive Kept (d : ByteArray) (P : Nat → Prop) : Nat → List Cut → Bytes → Prop where
  | done {p} : d.size ≤ p → Kept d P p [] []
  | copy {p cs t} : p < d.size → (∀ c, cs.head? = some c → p < c.s) → Kept d P (p + 1) cs t → Kept d P p cs (byte d p :: t)
  | dropBlank {p cs t} : p < d.size → (∀ c, cs.head? = some c → p < c.s) → isSp (byte d p) = true → ¬ P p →
      Kept d P (p + 1) cs t → Kept d P p cs t
  | addBlank {p cs b t} : isSp b = true → ¬ P p → Kept d P p cs t → Kept d P p cs (b :: t)
  | cut {c cs m t} : visible m = visible c.rep.data.toList → Kept d P c.e cs t → Kept d P c.s (c :: cs) (m ++ t)

inductive Thin : Nat → Bytes → Bytes → Prop where
  | nil {k} : Thin k [] []
  | keep {k b t v} : Thin (k - 1) t v → Thin k (b :: t) (b :: v)
  | drop {b t v} : isSp b = true → Thin 0 t v → Thin 0 (b :: t) v

theorem thin_refl : ∀ {t : Bytes} {k}, Thin k t t
  | [], _ => .nil
  | _ :: _, _ => .keep thin_refl

theorem thin_take : ∀ {t mid tail : Bytes} {k}, allBlank mid = true → t.drop k = mid ++ tail → Thin k t (t.take k ++ tail)
  | [], mid, tail, k, _, h => by
    simp only [List.drop_nil, List.nil_eq, List.append_eq_nil_iff] at h
    simp only [h.2, List.take_nil, List.append_nil]; exact .nil
  | b :: t, mid, tail, k + 1, h1, h2 => .keep (thin_take h1 h2)
  | b :: t, [], tail, 0, _, h2 => by
    simp only [List.drop_zero, List.nil_append] at h2
    rw [← h2]; exact thin_refl
  | b :: t, x :: mid, tail, 0, h1, h2 => by
    simp only [List.drop_zero, List.cons_append, List.cons.injEq] at h2
    simp only [allBlank, List.all_cons, Bool.and_eq_true] at h1
    exact .drop (h2.1 ▸ h1.1) (thin_take (t := t) (mid := mid) (k := 0) h1.2 h2.2)

theorem thin_append : ∀ {a t v : Bytes} {k}, Thin k (a ++ t) v → ∃ v1 v2, v = v1 ++ v2 ∧ Thin k a v1 ∧ Thin (k - a.length) t v2
  | [], _, v, _, h => ⟨[], v, rfl, .nil, h⟩
  | _ :: a, t, _, k, h => by
    cases h with
    | keep h =>
      obtain ⟨v1, v2, rfl, h1, h2⟩ := thin_append h
      exact ⟨_ :: v1, v2, rfl, .keep h1, by rw [List.length_cons, Nat.add_comm, ← Nat.sub_sub]; exact h2⟩
    | drop hb h =>
      obtain ⟨v1, v2, rfl, h1, h2⟩ := thin_append h
      exact ⟨v1, v2, rfl, .drop hb h1, by simpa using h2⟩

theorem thin_visible {k t v} (h : Thin k t v) : visible v = visible t := by
  induction h with
  | nil => rfl
  | keep _ ih => simp only [visible, List.filter_cons] at ih ⊢; rw [ih]
  | drop hb _ ih => rw [ih]; simp [visible, hb]

theorem kept_blank {d P p cs t} (hp : ¬ P p) (h : Kept d P p cs t) : ∀ {m : Bytes}, allBlank m = true → Kept d P p cs (m ++ t)
  | [], _ => h
  | b :: m, hm => by
    simp only [allBlank, List.all_cons, Bool.and_eq_true] at hm
    exact .addBlank hm.1 hp (kept_blank hp h hm.2)

theorem kept_end {d P q cs t} (h : Kept d P q cs t) (hq : d.size < q) (hc : cs = []) (hp : ¬ P d.size) : Kept d P d.size [] t := by
  induction h with
  | done => exact .done (Nat.le_refl _)
  | copy h1 | dropBlank h1 => omega
  | addBlank h1 _ _ ih => exact .addBlank h1 hp (ih hq hc)
  | cut => cases hc

theorem kept_slice {d P cs u} : ∀ {n p k v}, p + n ≤ d.size → (∀ c, cs.head? = some c → p + n ≤ c.s) → Thin k (slice d p (p + n)) v →
    (∀ t, t < n → P (p + t) → t < k) → Kept d P (p + n) cs u → Kept d P p cs (v ++ u)
  | 0, p, k, v, _, _, h3, _, h5 => by
    rw [Nat.add_zero, slice_stop (Nat.le_refl p)] at h3
    cases h3; exact h5
  | n + 1, p, k, v, h1, h2, h3, h4, h5 => by
    have hc : ∀ c, cs.head? = some c → p < c.s := fun c hc => by have := h2 c hc; omega
    have e : p + (n + 1) = p + 1 + n := by omega
    rw [slice_cons (by omega) h1] at h3
    rw [e] at h1 h2 h3 h5
    cases h3 with
    | keep h => exact .copy (by omega) hc (kept_slice h1 h2 h (fun t ht hp => by
        have := h4 (t + 1) (by omega) (by rw [show p + (t + 1) = p + 1 + t by omega]; exact hp); omega) h5)
    | drop hb h =>
      refine .dropBlank (by omega) hc hb (fun hp => absurd (h4 0 (by omega) hp) (Nat.lt_irrefl _)) (kept_slice h1 h2 h (fun t ht hp => ?_) h5)
      have := h4 (t + 1) (by omega) (by rw [show p + (t + 1) = p + 1 + t by omega]; exact hp)
      omega

theorem gap_visible {a b : Bytes} : visible (gap a b) = [] := by unfold gap; split <;> rfl

theorem line_le {d : ByteArray} {p e} (h : LineEnd d p e) (hp : p ≤ d.size) : e ≤ d.size := by
  rcases Nat.lt_or_ge d.size e with h1 | h1
  · exact absurd (.inl (Nat.le_refl _)) (h.2.2 d.size hp h1)
  · exact h1

theorem slice_length {d : ByteArray} {a z} (h : z ≤ d.size) : (slice d a z).length = z - a := by
  simp only [slice, ByteArray.data_extract, Array.length_toList, Array.size_extract]
  rw [Nat.min_eq_left (show z ≤ d.data.size from h)]

theorem slice_drop {d : ByteArray} {a z k} : (slice d a z).drop k = slice d (a + k) z := by
  simp only [slice, ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_take, List.drop_drop]
  rw [Nat.sub_sub]

theorem slice_blank {d : ByteArray} : ∀ {n a}, a + n ≤ d.size → (∀ t, t < n → isSp (byte d (a + t)) = true) → allBlank (slice d a (a + n)) = true
  | 0, a, _, _ => by rw [Nat.add_zero, slice_stop (Nat.le_refl a)]; rfl
  | n + 1, a, h1, h2 => by
    rw [slice_cons (by omega) h1, allBlank, List.all_cons, Bool.and_eq_true]
    refine ⟨h2 0 (by omega), ?_⟩
    rw [show a + (n + 1) = a + 1 + n by omega]
    exact slice_blank (by omega) fun t ht => by rw [show a + 1 + t = a + (t + 1) by omega]; exact h2 (t + 1) (by omega)

theorem firm_rest {d G p z} (hz : z ≤ d.size) : allBlank ((slice d p z).drop (firm d G p (z - p))) = true := by
  have h := firm_covers (d := d) (G := G) (p := p) (z - p)
  rw [slice_drop]
  by_cases e : p ≤ z
  · have := slice_blank (d := d) (n := z - p - firm d G p (z - p)) (a := p + firm d G p (z - p)) (by omega) fun t ht => by
      rw [Nat.add_assoc]; exact (h.2.1 _ (by omega) (by omega)).2
    rwa [show p + firm d G p (z - p) + (z - p - firm d G p (z - p)) = z by omega] at this
  · rw [slice_stop (by omega)]; rfl

theorem lead_drop {a t : Bytes} {inner back : Nat} (h : inner ≤ a.length) :
    (a ++ t).drop (lead a.length inner back) = (if back = 0 then a.drop inner else []) ++ t.drop back := by
  unfold lead
  split
  · rename_i e; subst e; rw [List.drop_append_of_le_length h]; rfl
  · rw [List.drop_append, List.drop_eq_nil_of_le (by omega), Nat.add_sub_cancel_left]

theorem allBlank_append {a b : Bytes} : allBlank (a ++ b) = (allBlank a && allBlank b) := List.all_append

theorem lead_rest {a t : Bytes} {inner back : Nat} (h : inner ≤ a.length) (ha : allBlank (a.drop inner) = true) (hr : back ≤ t.length)
    (ht : allBlank (t.drop back) = true) : lead a.length inner back ≤ (a ++ t).length ∧
      allBlank ((a ++ t).drop (lead a.length inner back)) = true := by
  refine ⟨by have := lead_covers (back := back) h; simp only [List.length_append]; omega, ?_⟩
  rw [lead_drop h, allBlank_append, ht]
  split
  · rw [ha]; rfl
  · rfl

theorem row_rest {d G st p cs w} (h : RowOf d G st p cs w) (hf : Fits d p cs) (hp : p ≤ d.size) :
    w.keep ≤ w.text.length ∧ allBlank (w.text.drop w.keep) = true ∧
      (w.nl = true → w.cr = true → ∃ mid, w.text.drop w.keep = mid ++ [13]) := by
  have seg : ∀ {p z}, z ≤ d.size → firm d G p (z - p) ≤ (slice d p z).length := fun {p z} h => by
    rw [slice_length h]; exact (firm_covers _).1
  have tail : ∀ {a t : Bytes} {inner back : Nat}, inner ≤ a.length → (∃ mid, t.drop back = mid ++ [13]) →
      ∃ mid, (a ++ t).drop (lead a.length inner back) = mid ++ [13] := fun h ⟨mid, hm⟩ => by
    rw [lead_drop h, hm, ← List.append_assoc]; exact ⟨_, rfl⟩
  induction h with
  | @stop st p cs e cr h1 _ h3 =>
    have he := line_le h1 hp
    refine ⟨seg he, firm_rest he, fun hn hc => ?_⟩
    obtain ⟨e', g1, g2⟩ := h3
    cases while_unique _ _ h1 g1
    simp only at hn hc
    rw [hc, hn] at g2
    have g2 := of_decide_eq_true g2.symm
    have hpe : p < e := g2.2.2.2.resolve_left (by simp)
    have h := firm_covers (d := d) (G := G) (p := p) (e - p)
    have hk : p + firm d G p (e - p) ≤ e - 1 := by
      rcases Nat.lt_or_ge (e - 1) (p + firm d G p (e - p)) with h4 | h4
      · have h5 := h.2.2 (by omega)
        rw [show p + (firm d G p (e - p) - 1) = e - 1 by omega, g2.2.2.1, g2.2.1] at h5
        rcases h5 with h5 | h5 <;> cases h5
      · exact h4
    refine ⟨slice d (p + firm d G p (e - p)) (e - 1), ?_⟩
    show (slice d p e).drop _ = _
    rw [slice_drop]
    have := slice_snoc hk (show e - 1 < d.size by omega)
    rw [show e - 1 + 1 = e by omega, g2.2.1] at this
    exact this
  | @replace _ p c cs e _ w cr _ _ _ _ _ _ ih =>
    have ih := ih hf.2.2.2 hf.2.2.1
    have hs : c.s ≤ d.size := by have := hf.2.1; have := hf.2.2.1; omega
    have e1 : c.s - p = (slice d p c.s).length := (slice_length hs).symm
    have e2 : c.rep.size = c.rep.data.toList.length := rfl
    have k2 := firm_covers (d := c.rep) (G := fun _ => false) (p := 0) c.rep.size
    have k3 := firm_rest (d := c.rep) (G := fun _ => false) (p := 0) (Nat.le_refl _)
    rw [slice_all] at k3
    have k4 := lead_rest (seg hs) (firm_rest (G := G) (p := p) hs) k2.1 k3
    have k5 := lead_rest k4.1 k4.2 ih.1 ih.2.1
    simp only [List.length_append, ← e1, ← e2] at k4 k5
    refine ⟨by simpa only [List.length_append, ← e1, ← e2] using k5.1, k5.2, fun hn hc => ?_⟩
    simp only at hn hc
    rw [ite_eq_right (by simp [hn])] at hc
    have := tail (a := slice d p c.s ++ c.rep.data.toList) (by simpa only [List.length_append, ← e1, ← e2] using k4.1) (ih.2.2 hn hc)
    simpa only [List.length_append, ← e1, ← e2] using this
  | @remove st p c cs e _ w _ _ _ _ _ _ ih =>
    have ih := ih hf.2.2.2 hf.2.2.1
    have hs : c.s ≤ d.size := by have := hf.2.1; have := hf.2.2.1; omega
    have e1 : c.s - p = (slice d p c.s).length := (slice_length hs).symm
    have k1 := seg (p := p) hs
    have k2 : firm d G p (c.s - p) ≤ (slice d p c.s ++ gap (slice d st c.s) w.text).length := by rw [List.length_append]; omega
    have k3 : allBlank ((slice d p c.s ++ gap (slice d st c.s) w.text).drop (firm d G p (c.s - p))) = true := by
      rw [List.drop_append_of_le_length k1, allBlank_append, firm_rest hs, visible_blank.mpr gap_visible]; rfl
    have k5 := lead_rest k2 k3 ih.1 ih.2.1
    have e3 : c.s - p + (gap (slice d st c.s) w.text).length = (slice d p c.s ++ gap (slice d st c.s) w.text).length := by
      rw [List.length_append, ← e1]
    simp only [e3]
    exact ⟨k5.1, k5.2, fun hn hc => tail k2 (ih.2.2 hn hc)⟩
  | split =>
    have hs := Nat.le_of_lt (Nat.lt_of_lt_of_le hf.2.1 hf.2.2.1)
    exact ⟨seg hs, firm_rest hs, fun hn => nomatch hn⟩

theorem thin_less {k t v} (h : Thin k t v) : ∀ {j}, j ≤ k → Thin j t v := by
  induction h with
  | nil => intro _ _; exact .nil
  | keep _ ih => intro _ hj; exact .keep (ih (Nat.sub_le_sub_right hj 1))
  | drop hb h => intro j hj; cases Nat.le_zero.mp hj; exact .drop hb h

theorem row_fits {d G st p cs w} (h : RowOf d G st p cs w) (hf : Fits d p cs) : Fits d w.next w.rest := by
  induction h with
  | stop _ h2 => exact fits_later hf h2
  | replace _ _ _ _ _ _ ih | remove _ _ _ _ _ _ ih => exact ih hf.2.2.2
  | split => exact hf.2.2.2

theorem row_kept {d G st p cs w v m u} (hG : ∀ t, G t = true → t < d.size) (h : RowOf d G st p cs w) (hf : Fits d p cs) (hp : p ≤ d.size) :
    Thin w.keep w.text v → allBlank m = true → (w.nl = true → m = [10]) →
      Kept d (G · = true) w.next w.rest u → Kept d (G · = true) p cs (v ++ (m ++ u)) := by
  have part : ∀ {p z k v cs u}, p ≤ z → z ≤ d.size → (∀ c, cs.head? = some c → z ≤ c.s) → firm d G p (z - p) ≤ k → Thin k (slice d p z) v →
      Kept d (G · = true) z cs u → Kept d (G · = true) p cs (v ++ u) := by
    intro p z k v cs u h0 h1 h2 h3 h4 h5
    have e : p + (z - p) = z := by omega
    refine kept_slice (n := z - p) (by omega) (by rw [e]; exact h2) (by rw [e]; exact h4) (fun t ht hg => ?_) (by rw [e]; exact h5)
    rcases Nat.lt_or_ge t k with h | h
    · exact h
    · have := ((firm_covers (d := d) (G := G) (p := p) (z - p)).2.1 t (by omega) ht).1; rw [this] at hg; cases hg
  induction h generalizing v with
  | @stop st p cs e cr h1 h2 _ =>
    intro k1 k2 k3 k4
    have he := line_le h1 hp
    refine part h1.1 he (fun c hc => Nat.le_of_lt (h2 c hc)) (Nat.le_refl _) k1 ?_
    simp only at k3 k4
    rcases Nat.lt_or_ge e d.size with h4 | h4
    · by_cases hg : G e = true
      · rw [k3 hg, ← line_byte h1 h4]; exact .copy h4 h2 k4
      · exact kept_blank hg (.dropBlank h4 h2 (by rw [line_byte h1 h4]; rfl) hg k4) k2
    · have e1 : e = d.size := by omega
      subst e1
      have hg : ¬ G d.size = true := fun h => absurd (hG _ h) (Nat.lt_irrefl _)
      have hc : cs = [] := by
        cases cs with
        | nil => rfl
        | cons c cs => have := h2 c rfl; have := hf.2.1; have := hf.2.2.1; omega
      subst hc
      exact kept_blank hg (kept_end k4 (Nat.lt_succ_self _) rfl hg) k2
  | @replace _ p c cs e _ w cr _ _ _ _ _ _ ih =>
    intro k1 k2 k3 k4
    have hs : c.s ≤ d.size := by have := hf.2.1; have := hf.2.2.1; omega
    simp only at k1 k3 k4
    obtain ⟨v1, v3, rfl, t1, t3⟩ := thin_append k1
    obtain ⟨v1, v2, rfl, t1, t2⟩ := thin_append t1
    have l1 := (firm_covers (d := d) (G := G) (p := p) (c.s - p)).1
    have l2 := lead_covers (back := firm c.rep (fun _ => false) 0 c.rep.size) l1
    have l3 := lead_covers (back := w.keep) (Nat.le_trans l2.2.2 (Nat.add_le_add_left (firm_covers _).1 _))
    have e2 : c.rep.size = c.rep.data.toList.length := rfl
    rw [List.length_append, slice_length hs, ← e2] at t3
    simp only [List.append_assoc]
    refine part hf.1 hs (fun x hx => by cases hx; exact Nat.le_refl _) (Nat.le_trans l2.1 l3.1) t1 (.cut (thin_visible t2) ?_)
    exact ih hf.2.2.2 hf.2.2.1 (thin_less t3 l3.2.1) k2 k3 k4
  | @remove st p c cs e _ w _ _ h3 _ _ _ ih =>
    intro k1 k2 k3 k4
    have hs : c.s ≤ d.size := by have := hf.2.1; have := hf.2.2.1; omega
    simp only at k1 k3 k4
    obtain ⟨v1, v3, rfl, t1, t3⟩ := thin_append k1
    obtain ⟨v1, v2, rfl, t1, t2⟩ := thin_append t1
    have l1 := (firm_covers (d := d) (G := G) (p := p) (c.s - p)).1
    have l3 := lead_covers (back := w.keep) (Nat.le_trans l1 (Nat.le_add_right _ (gap (slice d st c.s) w.text).length))
    rw [List.length_append, slice_length hs] at t3
    simp only [List.append_assoc]
    refine part hf.1 hs (fun x hx => by cases hx; exact Nat.le_refl _) l3.1 t1 (.cut (by rw [thin_visible t2, gap_visible, h3]; rfl) ?_)
    exact ih hf.2.2.2 hf.2.2.1 (thin_less t3 l3.2.1) k2 k3 k4
  | @split _ p c cs e st' cr _ _ h3 =>
    intro k1 k2 _ k4
    have hs : c.s ≤ d.size := by have := hf.2.1; have := hf.2.2.1; omega
    exact part hf.1 hs (fun x hx => by cases hx; exact Nat.le_refl _) (Nat.le_refl _) k1 (.cut (by rw [visible_blank.mp k2, h3]; rfl) k4)

theorem holds_after {d G st p cs ts} (h : Lines d G st p cs true ts) : ts ≠ [] := by
  generalize hn : true = nl at h
  induction h with
  | done => subst hn; simp
  | keep => simp
  | dropBlank _ _ _ _ _ ih => exact ih hn

theorem lines_kept {d G st p cs nl ts} (hG : ∀ t, G t = true → t < d.size) (h : Lines d G st p cs nl ts) (hf : Fits d p cs) :
    Kept d (G · = true) p cs (joinLines (ts.map (·.1))) := by
  induction h with
  | done h => split <;> exact .done (Nat.le_of_lt h)
  | @keep st p cs _ w ts h1 h2 h3 ih =>
    have ih := ih (row_fits h2 hf)
    have rest := row_rest h2 hf h1
    have ends : ∃ v m, w.shown = v ++ m ∧ Thin w.keep w.text v ∧ allBlank m = true ∧ (w.nl = true → m = []) := by
      unfold Row.shown
      split
      · split
        · rename_i hc
          by_cases hn : w.nl = true
          · obtain ⟨mid, hm⟩ := rest.2.2 hn hc
            have hb := rest.2.1
            rw [hm, allBlank_append, Bool.and_eq_true] at hb
            exact ⟨_, [], (List.append_nil _).symm, thin_take hb.1 hm, rfl, fun _ => rfl⟩
          · refine ⟨_, _, rfl, ?_, rfl, fun h => absurd h hn⟩
            have := thin_take (tail := []) rest.2.1 (List.append_nil _).symm
            rwa [List.append_nil] at this
        · exact ⟨_, [], rfl, by
            have := thin_take (tail := []) rest.2.1 (List.append_nil _).symm
            rwa [List.append_nil] at this, rfl, fun _ => rfl⟩
      · exact ⟨_, [], (List.append_nil _).symm, thin_refl, rfl, fun _ => rfl⟩
    obtain ⟨v, m, e, k1, k2, k3⟩ := ends
    cases ts with
    | nil =>
      have hn : ¬ w.nl = true := fun hn => holds_after (hn ▸ h3) rfl
      have := row_kept hG h2 hf h1 k1 k2 (fun h => absurd h hn) ih
      simpa [joinLines, e] using this
    | cons x ts =>
      have := row_kept (m := m ++ [10]) hG h2 hf h1 k1 (by rw [allBlank_append, k2]; rfl) (fun h => by rw [k3 h]; rfl) ih
      simpa [joinLines, e] using this
  | @dropBlank st p cs _ w ts h1 h2 h3 h4 _ ih =>
    have ih := ih (row_fits h2 hf)
    simp only [Row.holds, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h4
    have k1 : Thin w.keep w.text [] := by
      have := thin_take (t := w.text) (tail := []) (k := 0) h3 (List.append_nil _).symm
      rw [h4.1]; simpa using this
    exact row_kept (m := []) hG h2 hf h1 k1 rfl (fun h => by rw [h4.2] at h; cases h) ih

theorem reads_inside {L d i m ps} (h : Reads L d i m ps) : ∀ p ∈ ps, i ≤ p.start ∧ p.start < p.stop ∧ p.stop ≤ d.size := by
  induction h with
  | done => intro p h; cases h
  | piece h1 _ h3 _ ih =>
    intro p h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Nat.le_refl _, by simp only; omega, by simp only; omega⟩
    · have := ih p h; omega

theorem protected_inside {lang d t} (h : Protected lang d t) : t < d.size := by
  rcases h with ⟨r, -, h1, ps, h2, p, h3, -, -, h4⟩ | ⟨-, ps, h2, p, h3, -, -, h4⟩
  · have := (reads_inside h2 p h3).2.2
    rw [ByteArray.size_extract] at this
    have := h1.1
    omega
  · have := (reads_inside h2 p h3).2.2; omega

theorem tidied_kept {d P cs new} (h : Tidied d P cs new) (hP : ∀ t, P t → t < d.size) (hf : Fits d 0 cs) : Kept d P 0 cs new.data.toList := by
  rcases h with ⟨rfl, rfl⟩ | ⟨-, G, ts, h1, h2, h3⟩
  · have := kept_slice (d := new) (P := P) (cs := []) (u := []) (n := new.size) (p := 0) (k := new.size) (by omega) (fun _ h => nomatch h)
      thin_refl (fun _ h _ => h) (.done (by omega))
    rwa [Nat.zero_add, slice_all, List.append_nil] at this
  · have := lines_kept (fun t h => hP t ((h1 t).mp h)) h2 hf
    rwa [← h3, show (G · = true) = P from funext fun t => propext (h1 t)] at this

theorem kept_text {d P p cs t} (h : Kept d P p cs t) (hf : Fits d p cs) : visible t = visible (without d p cs) := by
  have next : ∀ {p cs}, p < d.size → Fits d p cs → (∀ c, cs.head? = some c → p < c.s) →
      visible (without d p cs) = visible [byte d p] ++ visible (without d (p + 1) cs) := by
    intro p cs h1 h2 h3
    rw [← visible_append]
    cases cs with
    | nil => rw [without, slice_cons h1 (Nat.le_refl _)]; rfl
    | cons c cs =>
      have := h3 c rfl; have := h2.2.1; have := h2.2.2.1
      rw [without, slice_cons (by omega) (by omega)]; rfl
  induction h with
  | done h => rw [without, slice_stop h]
  | copy h1 h2 _ ih => rw [next h1 hf h2, ← ih (fits_later hf h2), ← visible_append]; rfl
  | dropBlank h1 h2 h3 _ _ ih => rw [next h1 hf h2, ← ih (fits_later hf h2)]; simp [visible, h3]
  | addBlank h1 _ _ ih => rw [← ih hf]; simp [visible, h1]
  | cut h1 _ ih => rw [without, slice_stop (Nat.le_refl _), visible_append, h1, ih hf.2.2.2]; simp

theorem fits_after {d cs} : ∀ {p}, Fits d p cs → ∀ c ∈ cs, p < c.e := by
  induction cs with
  | nil => intro _ _ c h; cases h
  | cons x cs ih =>
    intro p hf c h
    have := hf.1; have := hf.2.1
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih hf.2.2.2 c h; omega

theorem fits_wide {d cs} : ∀ {p}, Fits d p cs → ∀ c ∈ cs, c.s < c.e := by
  induction cs with
  | nil => intro _ _ c h; cases h
  | cons x cs ih =>
    intro p hf c h
    rcases List.mem_cons.mp h with rfl | h
    · exact hf.2.1
    · exact ih hf.2.2.2 c h

theorem run_kept {d P p cs t a z} (h : Kept d P p cs t) (hf : Fits d p cs) (h1 : p ≤ a) (h2 : a < z) (h3 : z ≤ d.size)
    (h4 : ∀ x, a ≤ x → x < z → P x) (h5 : ∀ c ∈ cs, c.e ≤ a ∨ z ≤ c.s) :
    ∃ front back later, t = front ++ slice d a z ++ back ∧ (∀ c ∈ later, c ∈ cs) ∧ Fits d z later ∧ Kept d P z later back := by
  have inside : ∀ {n p cs t}, Kept d P p cs t → Fits d p cs → a ≤ p → p + n = z → (∀ c ∈ cs, z ≤ c.s) →
      ∃ back, t = slice d p z ++ back ∧ Fits d z cs ∧ Kept d P z cs back := by
    intro n
    induction n with
    | zero => intro p cs t h hf _ e _; subst e; exact ⟨t, by rw [Nat.add_zero, slice_stop (Nat.le_refl p)]; rfl, hf, h⟩
    | succ n ih =>
      intro p cs t h hf hp e hc
      cases h with
      | done => omega
      | copy g1 g2 g3 =>
        obtain ⟨back, rfl, k⟩ := ih g3 (fits_later hf g2) (by omega) (by omega) hc
        exact ⟨back, by rw [slice_cons (a := p) (by omega) h3]; rfl, k⟩
      | dropBlank _ _ _ g | addBlank _ g => exact absurd (h4 p hp (by omega)) g
      | cut => have := hc _ List.mem_cons_self; omega
  induction h with
  | done => omega
  | @copy p cs t g1 g2 g3 ih =>
    by_cases e : p = a
    · subst e
      have hc : ∀ c ∈ cs, z ≤ c.s := by
        intro c hc
        have := fits_after hf c hc
        rcases h5 c hc with h | h <;> omega
      obtain ⟨back, k⟩ := inside (n := z - p) (.copy g1 g2 g3) hf (Nat.le_refl _) (by omega) hc
      exact ⟨[], back, cs, k.1, fun _ h => h, k.2⟩
    · obtain ⟨front, back, later, rfl, k⟩ := ih (fits_later hf g2) (by omega) h5
      exact ⟨_ :: front, back, later, rfl, k⟩
  | @dropBlank p cs _ _ g2 _ g3 _ ih =>
    have : p ≠ a := fun e => g3 (e ▸ h4 a (Nat.le_refl _) h2)
    exact ih (fits_later hf g2) (by omega) h5
  | @addBlank p cs b t _ _ _ ih =>
    obtain ⟨front, back, later, rfl, k⟩ := ih hf h1 h5
    exact ⟨b :: front, back, later, rfl, k⟩
  | @cut c cs m t _ _ ih =>
    have := h5 c List.mem_cons_self
    have := hf.2.1
    obtain ⟨front, back, later, rfl, k1, k⟩ := ih hf.2.2.2 (by omega) fun x hx => h5 x (List.mem_cons_of_mem _ hx)
    exact ⟨m ++ front, back, later, by simp only [List.append_assoc], fun x hx => List.mem_cons_of_mem _ (k1 x hx), k⟩

theorem picks_fit {d ns cs p rest out} (h : Picks d ns cs p rest out) : Fits d p out := by
  induction h with
  | done => trivial
  | keep _ _ ih => exact ih
  | covered _ _ _ ih => exact ih
  | replace _ _ h3 h4 h5 _ h7 _ ih =>
    have := h7.1
    exact ⟨h3, h4, h5, fits_weaken (by simp only; split <;> omega) ih⟩
  | remove _ _ h3 h4 h5 h6 _ ih =>
    have := h6.2.1
    split
    · exact ⟨h3, by assumption, by simp only; omega, fits_weaken (by simp only; omega) ih⟩
    · exact fits_weaken (by omega) ih

theorem strings_are_kept {lang d new} (h : Cleaned lang d new) :
    ∃ ns cs, Scan.Found lang d ns ∧ Picks d (ns.map toRw) (containers lang d).1.toList 0 (ns.map toRw) cs ∧
      Kept d (Protected lang d) 0 cs new.data.toList := by
  obtain ⟨ns, cs, h1, h2, h3⟩ := h
  exact ⟨ns, cs, h1, h2, tidied_kept h3 (fun _ => protected_inside) (picks_fit h2)⟩

theorem only_cuts_change_text {lang d new} (h : Cleaned lang d new) :
    ∃ ns cs, Scan.Found lang d ns ∧ Picks d (ns.map toRw) (containers lang d).1.toList 0 (ns.map toRw) cs ∧
      visible new.data.toList = visible (without d 0 cs) := by
  obtain ⟨ns, cs, h1, h2, h3⟩ := strings_are_kept h
  exact ⟨ns, cs, h1, h2, kept_text h3 (picks_fit h2)⟩

theorem eol_unique {d s e} : Unique (BeforeEol d s e) := by
  have key : ∀ {a b}, BeforeEol d s e a → BeforeEol d s e b → a < b → False := fun {a b} ha hb h => by
    rcases hb.2.2.2 with h1 | h1
    · have := ha.1; omega
    · have := ha.2.2.1 (b - 1) (by omega) (by have := hb.2.1; omega)
      rw [h1] at this; cases this
  intro a b ha hb
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (key ha hb h).elim
  · exact h
  · exact (key hb ha h).elim

theorem picks_unique {d ns cs p rest} : Unique (Picks d ns cs p rest) := by
  intro a b ha
  induction ha generalizing b with
  | done => intro hb; cases hb; rfl
  | keep h _ ih => intro hb; cases hb with
    | keep _ g => exact ih _ g
    | covered g | replace g | remove g => rw [h] at g; cases g
  | covered h h1 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ _ g => exact ih _ g
    | replace _ _ g1 g2 g3 | remove _ _ g1 g2 g3 => exact absurd ⟨g1, g2, g3⟩ h1
  | replace h h1 h2 h3 h4 h5 h6 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ g => exact absurd ⟨h2, h3, h4⟩ g
    | replace _ _ _ _ _ g5 g6 g7 => cases while_unique _ _ h5 g5; cases while_unique _ _ h6 g6; rw [ih _ g7]
    | remove _ g => exact absurd g h1
  | remove h h1 h2 h3 h4 h5 _ ih => intro hb; cases hb with
    | keep g => rw [h] at g; cases g
    | covered _ g => exact absurd ⟨h2, h3, h4⟩ g
    | replace _ g => exact absurd h1 g
    | remove _ _ _ _ _ g5 g6 => cases eol_unique _ _ h5 g5; rw [ih _ g6]

theorem found_unique {lang d} : Unique (Scan.Found lang d) := by
  rintro a b ⟨ps, h, rfl⟩ ⟨qs, g, rfl⟩
  rw [reading_unique _ _ _ _ h g]

theorem lines_loose {d G st p cs nl ts} (h : Lines d G st p cs nl ts) (hf : Fits d p cs) : ∀ x ∈ ts, x.2 = false → allBlank x.1 = true := by
  induction h with
  | done => split <;> simp [allBlank]
  | @keep st p cs _ w ts h1 h2 _ ih =>
    intro x hx hn
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [Row.holds, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hn
      have := (row_rest h2 hf h1).2.1
      rw [hn.1, List.drop_zero] at this
      unfold Row.shown
      split
      · rw [hn.1, List.take_zero]; split <;> rfl
      · exact this
    · exact ih (row_fits h2 hf) x hx hn
  | dropBlank _ h2 _ _ _ ih => exact ih (row_fits h2 hf)

theorem one_result_up_to_loose_blank_lines {lang d a b} (ha : Cleaned lang d a) (hb : Cleaned lang d b) :
    a = b ∨ ∃ G cs ts us, (∀ t, G t = true ↔ Protected lang d t) ∧ Lines d G 0 0 cs false ts ∧ Lines d G 0 0 cs false us ∧
      a.data.toList = joinLines (ts.map (·.1)) ∧ b.data.toList = joinLines (us.map (·.1)) ∧ solid ts = solid us ∧
      ∀ x ∈ ts ++ us, x.2 = false → allBlank x.1 = true := by
  obtain ⟨ns, cs, h1, h2, h3⟩ := ha
  obtain ⟨ms, es, g1, g2, g3⟩ := hb
  cases found_unique _ _ h1 g1
  cases picks_unique _ _ h2 g2
  rcases h3 with ⟨h, rfl⟩ | ⟨h, G, ts, h4, h5, h6⟩ <;> rcases g3 with ⟨g, rfl⟩ | ⟨g, F, us, g4, g5, g6⟩
  · exact .inl rfl
  · exact absurd h g
  · exact absurd g h
  · have e : G = F := funext fun t => Bool.eq_iff_iff.mpr ((h4 t).trans (g4 t).symm)
    subst e
    refine .inr ⟨G, cs, ts, us, h4, h5, g5, h6, g6, lines_unique h5 g5, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact lines_loose h5 (picks_fit h2) x hx
    · exact lines_loose g5 (picks_fit h2) x hx

def inked (ts : List Bytes) : List Bytes := ts.filter fun t => !allBlank t

theorem one_result_up_to_blank_lines {lang d a b} (ha : Cleaned lang d a) (hb : Cleaned lang d b) :
    ∃ ts us, a.data.toList = joinLines ts ∧ b.data.toList = joinLines us ∧ inked ts = inked us := by
  rcases one_result_up_to_loose_blank_lines ha hb with rfl | ⟨G, cs, ts, us, -, -, -, h1, h2, h3, h4⟩
  · exact ⟨[_], [_], rfl, rfl, rfl⟩
  · have key : ∀ {ts : List (Bytes × Bool)}, (∀ x ∈ ts, x.2 = false → allBlank x.1 = true) →
        inked (ts.map (·.1)) = inked ((solid ts).map (·.1)) := by
      intro ts
      induction ts with
      | nil => intro _; rfl
      | cons x ts ih =>
        intro h
        have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
        cases hx : x.2 with
        | true => simp only [inked, solid, List.map_cons, List.filter_cons, hx] at ih ⊢; rw [ih]; simp [List.filter_cons]
        | false => simp only [inked, solid, List.map_cons, List.filter_cons, hx, h x List.mem_cons_self hx] at ih ⊢; exact ih
    refine ⟨_, _, h1, h2, ?_⟩
    rw [key fun x hx => h4 x (List.mem_append_left _ hx), key fun x hx => h4 x (List.mem_append_right _ hx), h3]

def Plain (lang : String) : Prop := lang ≠ "Html" ∧ lang ≠ "Python" ∧ lang ≠ "Tsx"

def removable (d : ByteArray) (x : Nat × Nat) : Bool := !isKeep (nodeAt d 0 x).text

def Ordered (d : ByteArray) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | p, x :: xs => p ≤ x.1 ∧ x.1 < x.2 ∧ x.2 ≤ d.size ∧ Ordered d x.2 xs

theorem ordered_weaken {d p q xs} (h : p ≤ q) (hx : Ordered d q xs) : Ordered d p xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.le_trans h hx.1, hx.2⟩

theorem reads_ordered {L d i m ps} (h : Reads L d i m ps) : Ordered d i (comments ps) := by
  induction h with
  | done => trivial
  | piece h1 _ h3 _ ih =>
    unfold comments
    rw [List.filter_cons]
    split
    · exact ⟨Nat.le_refl _, by simp only; omega, by simp only; omega, ih⟩
    · exact ordered_weaken (by omega) ih

def CutsAre (d : ByteArray) (xs : List (Nat × Nat)) (cs : List Cut) : Prop :=
  (∀ x ∈ xs, visible (slice d x.1 x.2) ≠ [] → ∃ c ∈ cs, c.s = x.1 ∧ BeforeEol d x.1 x.2 c.e) ∧
    ∀ c ∈ cs, c.rep = ByteArray.empty ∧ ∃ x ∈ xs, c.s = x.1 ∧ BeforeEol d x.1 x.2 c.e

theorem eol_blank {d : ByteArray} {a z} (hz : z ≤ d.size) (h : ∀ t, a ≤ t → t < z → isEol (byte d t) = true) : visible (slice d a z) = [] := by
  by_cases e : a < z
  · rw [slice_cons e hz]
    have h1 := h a (Nat.le_refl _) e
    have h2 : isSp (byte d a) = true := by simp only [isEol, Bool.or_eq_true, beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> rw [h1] <;> rfl
    have := eol_blank (a := a + 1) hz fun t h3 h4 => h t (by omega) h4
    simp only [visible, List.filter_cons, h2] at this ⊢; exact this
  · rw [slice_stop (by omega)]; rfl
termination_by z - a

theorem picks_exact {d ns} : ∀ {xs p cs}, Picks d ns [] p (xs.map fun x => toRw (nodeAt d 0 x)) cs → Ordered d p xs →
    CutsAre d (xs.filter (removable d)) cs
  | [], _, _, h, _ => by cases h; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | x :: xs, p, cs, h, ho => by
    have sp : (spanOf d ns [] (toRw (nodeAt d 0 x)).s (toRw (nodeAt d 0 x)).e).1 = x := by
      show (0 + x.1, 0 + x.2) = x
      rw [Nat.zero_add, Nat.zero_add]
    have hr : removable d x = !(toRw (nodeAt d 0 x)).keep := by simp only [removable, toRw]
    cases h with
    | keep h1 h2 =>
      rw [List.filter_cons, hr, h1]
      exact picks_exact h2 (ordered_weaken (by have := ho.1; have := ho.2.1; omega) ho.2.2.2)
    | covered h1 h2 =>
      rw [sp] at h2
      exact absurd ⟨ho.1, ho.2.1, ho.2.2.1⟩ h2
    | replace h1 h2 => exact absurd (congrArg (·.data.toList) (show (toRw (nodeAt d 0 x)).rep = ByteArray.empty from rfl)) (by simpa using h2)
    | @remove _ _ _ out k h1 h2 h3 h4 h5 h6 h7 =>
      rw [sp] at h6 h7
      have ih := picks_exact h7 ho.2.2.2
      rw [List.filter_cons, hr, h1, sp]
      simp only [Bool.not_false, ↓reduceIte]
      split
      · refine ⟨fun y hy hv => ?_, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨_, List.mem_cons_self, rfl, h6⟩
          · obtain ⟨c, h8, h9⟩ := ih.1 y hy hv
            exact ⟨c, List.mem_cons_of_mem _ h8, h9⟩
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨rfl, x, List.mem_cons_self, rfl, h6⟩
          · obtain ⟨h8, y, h9, h10⟩ := ih.2 c hc
            exact ⟨h8, y, List.mem_cons_of_mem _ h9, h10⟩
      · refine ⟨fun y hy hv => ?_, fun c hc => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · refine absurd (eol_blank ho.2.2.1 fun t h8 h9 => h6.2.2.1 t (by omega) h9) hv
          · exact ih.1 y hy hv
        · obtain ⟨h8, y, h9, h10⟩ := ih.2 c hc
          exact ⟨h8, y, List.mem_cons_of_mem _ h9, h10⟩

theorem exactly_the_comments {lang d new} (hl : Plain lang) (h : Cleaned lang d new) :
    ∃ ps cs, Reading (specOf lang) d ps ∧ CutsAre d ((comments ps).filter (removable d)) cs ∧ Fits d 0 cs ∧ Tidied d (Protected lang d) cs new ∧
      visible new.data.toList = visible (without d 0 cs) := by
  obtain ⟨ns, cs, ⟨ps, h1, h2⟩, h3, h4⟩ := h
  have hm : ¬ mixed lang := fun hm => hm.elim hl.1 hl.2.1
  have hc : (containers lang d).1.toList = [] := by simp [containers, hl.2.2]
  rw [ite_eq_right hm] at h2
  rw [hc, h2, List.map_map] at h3
  exact ⟨ps, cs, h1, picks_exact h3 (reads_ordered h1), picks_fit h3, h4, kept_text (tidied_kept h4 (fun _ => protected_inside) (picks_fit h3)) (picks_fit h3)⟩

theorem apart {L d i m ps} (h : Reads L d i m ps) : ∀ p ∈ ps, ∀ q ∈ ps, p = q ∨ p.stop ≤ q.start ∨ q.stop ≤ p.start := by
  induction h with
  | done => intro p h; cases h
  | piece _ _ _ h4 ih =>
    intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl rfl
    · exact .inr (.inl (reads_inside h4 q hq).1)
    · exact .inr (.inr (reads_inside h4 p hp).1)
    · exact ih p hp q hq

theorem protected_run_is_kept {lang d new a z} (hl : Plain lang) (h : Cleaned lang d new) (h1 : a < z) (h2 : z ≤ d.size)
    (h3 : ∀ t, a ≤ t → t < z → Protected lang d t) : ∃ ps front back cs later, Reading (specOf lang) d ps ∧
      CutsAre d ((comments ps).filter (removable d)) cs ∧ (∀ c ∈ later, c ∈ cs) ∧ Fits d z later ∧
      new.data.toList = front ++ slice d a z ++ back ∧ visible back = visible (without d z later) := by
  obtain ⟨ns, cs, ⟨ps, g1, rfl⟩, g2, g3⟩ := strings_are_kept h
  have hm : ¬ mixed lang := fun hh => hh.elim hl.1 hl.2.1
  have hb : (containers lang d).1.toList = [] := by rw [containers, ite_eq_right hl.2.2]
  have hr : regions lang d = [] := by rw [regions, ite_eq_right hl.1]
  rw [ite_eq_right hm, hb, List.map_map] at g2
  have hc := picks_exact g2 (reads_ordered g1)
  have clear : ∀ c ∈ cs, ∀ t, c.s ≤ t → t < c.e → ¬ (a ≤ t ∧ t < z) := by
    intro c h4 t h5 h6 h7
    obtain ⟨-, x, h8, h9, h10⟩ := hc.2 c h4
    obtain ⟨q, h11, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h8).1
    have h12 := List.mem_filter.mp h11
    have := h10.2.1
    rcases h3 t h7.1 h7.2 with ⟨r, h, -⟩ | ⟨-, qs, h13, p, h14, h15, h16, h17⟩
    · rw [hr] at h; cases h
    · cases reading_unique _ _ _ _ g1 h13
      simp only at h9 this
      rcases apart g1 p h14 q h12.1 with e | e | e
      · subst e; have := of_decide_eq_true h12.2; rw [h15] at this; cases this
      · omega
      · omega
  have hf := picks_fit g2
  obtain ⟨front, back, later, k1, k2, k3, k4⟩ := run_kept g3 hf (Nat.zero_le _) h1 h2 h3 fun c h4 => by
    have h5 := clear c h4 c.s (Nat.le_refl _)
    have h6 := clear c h4 a
    have := fits_wide hf c h4
    omega
  exact ⟨ps, front, back, cs, later, g1, hc, k2, k3, k1, kept_text k4 k3⟩

theorem each_string_is_kept {lang d new ps p} (hl : Plain lang) (h : Cleaned lang d new) (hp : Reading (specOf lang) d ps) (hm : p ∈ ps)
    (hk : p.kind = .lit) : ∃ front back cs later, CutsAre d ((comments ps).filter (removable d)) cs ∧ (∀ c ∈ later, c ∈ cs) ∧
      Fits d p.stop later ∧ new.data.toList = front ++ slice d p.start p.stop ++ back ∧ visible back = visible (without d p.stop later) := by
  have hi := reads_inside hp p hm
  obtain ⟨qs, front, back, cs, later, h1, h2⟩ := protected_run_is_kept hl h hi.2.1 hi.2.2 fun t h4 h5 =>
    .inr ⟨by rw [regions, ite_eq_right hl.1]; exact (fun ⟨_, h, _⟩ => nomatch h), ps, hp, p, hm, hk, h4, h5⟩
  cases reading_unique _ _ _ _ hp h1
  exact ⟨front, back, cs, later, h2⟩

theorem changing_a_string_fails {lang d new a z} (hl : Plain lang) (h1 : a < z) (h2 : z ≤ d.size)
    (h3 : ∀ t, a ≤ t → t < z → Protected lang d t) (h4 : ¬ slice d a z <:+: new.data.toList) : ¬ Cleaned lang d new := fun h => by
  obtain ⟨_, front, back, _, _, _, _, _, _, h5, _⟩ := protected_run_is_kept hl h h1 h2 h3
  exact h4 ⟨front, back, h5.symm⟩

theorem count_removed {d : ByteArray} : ∀ {cs p}, p ≤ d.size → Fits d p cs → (∀ c ∈ cs, c.rep = ByteArray.empty) →
    (visible (slice d p d.size)).length = (visible (without d p cs)).length + (visible (cs.flatMap fun c => slice d c.s c.e)).length
  | [], _, _, _, _ => by simp [without, visible]
  | c :: cs, p, _, hf, hr => by
    have h1 := hf.1; have h2 := hf.2.1; have h3 := hf.2.2.1
    have ih := count_removed h3 hf.2.2.2 fun x hx => hr x (List.mem_cons_of_mem _ hx)
    rw [slice_split h1 (by omega) (Nat.le_refl _), slice_split (a := c.s) (m := c.e) (by omega) h3 (Nat.le_refl _)]
    simp only [without, hr c List.mem_cons_self, visible_append, List.flatMap_cons, List.length_append]
    simp only [visible] at ih ⊢
    simp; omega

theorem doing_nothing_fails {lang d ps x} (hl : Plain lang) (hp : Reading (specOf lang) d ps) (hx : x ∈ comments ps)
    (hk : removable d x = true) (hv : visible (slice d x.1 x.2) ≠ []) : ¬ Cleaned lang d d := by
  intro h
  obtain ⟨qs, cs, h1, h2, h3, -, h4⟩ := exactly_the_comments hl h
  cases reading_unique _ _ _ _ hp h1
  obtain ⟨c, h5, h6, h7⟩ := h2.1 x (List.mem_filter.mpr ⟨hx, hk⟩) hv
  have h8 := count_removed (Nat.zero_le _) h3 fun c hc => (h2.2 c hc).1
  rw [slice_all, h4] at h8
  have h9 : visible (cs.flatMap fun c => slice d c.s c.e) = [] := List.length_eq_zero_iff.mp (by omega)
  have h10 : visible (slice d c.s c.e) = [] := by
    rw [← visible_blank, allBlank, List.all_eq_true] at h9 ⊢
    exact fun b hb => h9 b (List.mem_flatMap.mpr ⟨c, h5, hb⟩)
  have h11 : x.2 ≤ d.size := by
    have : ∀ {xs p}, Ordered d p xs → x ∈ xs → x.2 ≤ d.size := by
      intro xs
      induction xs with
      | nil => intro _ _ h; cases h
      | cons y ys ih =>
        intro p ho h
        rcases List.mem_cons.mp h with rfl | h
        · exact ho.2.2.1
        · exact ih ho.2.2.2 h
    exact this (reads_ordered hp) hx
  rw [slice_split h7.1 h7.2.1 h11, visible_append, ← h6, h10, eol_blank h11 h7.2.2.1] at hv
  exact hv rfl

theorem first_line_kept {L : Spec} {d ps j} (h1 : L.shebang = true) (h2 : L.php = false) (h3 : Has d 0 [35, 33]) (h4 : byte d 2 ≠ 91)
    (h5 : LineEnd d 0 j) (h : Reading L d ps) : ∃ rest, ps = ⟨.lit, 0, min (max j 1) d.size⟩ :: rest := by
  cases h with
  | done h => have := h3.1; omega
  | piece h6 h7 h8 =>
    have : FirstRule 0 (rules L d 0 {}) (lit j) := .inr ⟨fun _ h => (by have := h.1; rw [h2] at this; cases this), .inl ⟨h1, rfl, h3, h4, j, h5, rfl⟩⟩
    cases firstRule_unique rules_unique _ _ h7 this
    exact ⟨_, by rw [h8]; rfl⟩

end Cleanker.Laws
