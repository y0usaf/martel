import Cleanker.Token

namespace Cleanker.Read

open Cleanker.Core Cleanker.Meaning

def opensWith (b : UInt8) : Bytes → Bool
  | [] => true
  | x :: _ => b == x

theorem has_opens {d : ByteArray} : ∀ {p i}, Has d i p → opensWith (byte d i) p = true
  | [], _, _ => rfl
  | _ :: _, _, h => by simp [opensWith, h.2.1]

def hot (L : Spec) (b : UInt8) : Bool :=
  L.line.any (opensWith b) || L.blocks.any (opensWith b ·.op) || L.strs.any (opensWith b ·.op) || L.istrs.any (opensWith b ·.op) ||
    L.chars.any (opensWith b) || L.lineStrs.any (opensWith b) || (L.escape != [] && opensWith b L.escape) ||
    L.here.any (opensWith b ·.1) || L.cdata.any (opensWith b ·.1) ||
    (L.heredoc && b == 60) || (L.longBracket && (b == 91 || b == 45)) || (L.dollar && b == 36) || (L.url && lower b == 117) ||
    (L.tabsRecipe && b == 9) || (L.charLit && b == 39) || (L.rawStr && (b == 114 || b == 98)) || (L.cppRaw && b == 82) ||
    (L.regex && b == 47) || (L.yaml && (b == 124 || b == 62)) || ((L.php || L.qmark) && b == 63) ||
    (L.sigils && b == 126) || (L.rubyDoc && b == 61)

def Quiet (L : Spec) (m : Mode) (i : Nat) (b : UInt8) : Prop :=
  i ≠ 0 ∧ m.recipe = false ∧ (L.php = true → m.php = true) ∧ hot L b = false ∧ (b = 10 → m.yblk = none) ∧
    ∀ q, m.ip.head? = some q → b ≠ q.2.ob ∧ b ≠ q.2.cb

theorem find_any {α : Type} {xs : List α} {p : α → Prop} [DecidablePred p] {g : α → Bool} {x}
    (h : xs.find? (fun a => decide (p a)) = some x) (hg : p x → g x = true) : xs.any g = true :=
  List.any_eq_true.mpr ⟨x, List.mem_of_find?_eq_some h, hg (by simpa using List.find?_some h)⟩

theorem quiet_code {L d i m} (h : Quiet L m i (byte d i)) : FirstRule i (rules L d i m) (code (i + 1)) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  simp only [hot, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_eq_false_iff_ne] at h3
  have key : ∀ r ∈ rules L d i m, ∀ t, ¬ r t := by
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro t ht
    · have := h2 ht.1; rw [ht.2.1] at this; cases this
    · exact h0 ht.2.1
    · rcases ht.2.1 with h | h
      · rw [h1] at h; cases h
      · have := ht.1; grind
    · obtain ⟨b, hb, hh, -⟩ := ht; rw [h4 hh] at hb; cases hb
    · have := ht.2.1.2.1; have := ht.1; grind
    · have := ht.2.1.2.1; have := ht.1; grind
    · obtain ⟨x, hx, -⟩ := ht
      have := find_any (g := fun q => opensWith (byte d i) q.1) hx fun hp => has_opens hp.1; grind
    · obtain ⟨x, hx, -⟩ := ht
      have := find_any (g := opensWith (byte d i)) hx fun hp => has_opens hp; grind
    · obtain ⟨⟨x, hx, hh⟩, -⟩ := ht
      have : L.lineStrs.any (opensWith (byte d i)) = true := List.any_eq_true.mpr ⟨x, hx, has_opens hh⟩; grind
    · have := ht.2.1.2.1; have := ht.1; grind
    · obtain ⟨h, j, hj, -⟩ := ht; have := hj.1.2.1; grind
    · obtain ⟨x, hx, -⟩ := ht
      have := find_any (g := fun q => opensWith (byte d i) q.1) hx fun hp => has_opens hp; grind
    · obtain ⟨h, e, he, -⟩ := ht; have := he.1.2.1; grind
    · have := ht.2.1; have := ht.1; grind
    · have := has_opens ht.2.1; have := ht.1; grind
    · have := ht.2.2.1.2.1; have := ht.1; grind
    · have := ht.2.1; have := ht.1; grind
    · obtain ⟨h, -, r, k, j, hr, -⟩ := ht
      rcases hr with hr | hr
      · have := hr.1.2.1; grind
      · have := hr.1.2.1; grind
    · have := ht.2.2.1.2.1; have := ht.1; grind
    · have := ht.2.1; have := ht.1; grind
    · have := ht.2.1; have := ht.1; grind
    · obtain ⟨dep, q, rest, hq, hh⟩ := ht
      have := h5 (dep, q) (by rw [hq]; rfl)
      rcases hh with hh | hh
      · exact this.1 hh.1
      · exact this.2 hh.2.1
    · obtain ⟨x, hx, -⟩ := ht
      have := find_any (g := fun q => opensWith (byte d i) q.op) hx fun hp => has_opens hp.1; grind
    · obtain ⟨-, x, hx, -⟩ := ht
      have := find_any (g := fun q => opensWith (byte d i) q.op) hx fun hp => has_opens hp; grind
    · obtain ⟨x, hx, -⟩ := ht
      have := find_any (g := fun q => opensWith (byte d i) q.op) hx fun hp => has_opens hp; grind
    · obtain ⟨p, a, b, hl, hp, -⟩ := ht
      have : L.line.any (opensWith (byte d i)) = true := List.any_eq_true.mpr ⟨p, by rw [hl]; simp, has_opens hp.1⟩; grind
    · have := ht.2.1; have := ht.1; grind
    · have := ht.2.1; have := ht.1; grind
  generalize rules L d i m = rs at key
  induction rs with
  | nil => rfl
  | cons r rs ih => exact .inr ⟨key r List.mem_cons_self, ih fun q hq => key q (List.mem_cons_of_mem _ hq)⟩

def hotTable (L : Spec) : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false} :=
  ⟨ByteArray.mk (Array.ofFn (n := 256) fun k => if hot L (UInt8.ofNat k) then 1 else 0), fun b hb => by
    have hs : b.toNat < 256 := b.toNat_lt
    have : b.toNat < (ByteArray.mk (Array.ofFn (n := 256) fun k => if hot L (UInt8.ofNat k) then 1 else 0)).size := by
      simp [ByteArray.size, hs]
    rw [byte_eq this] at hb
    simp only [ByteArray.getElem_eq_getElem_data, Array.getElem_ofFn, UInt8.ofNat_toNat] at hb
    by_cases h : hot L b = true
    · simp [h] at hb
    · simpa using h⟩

instance (L : Spec) (m : Mode) (i : Nat) (b : UInt8) (t : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false}) :
    Decidable (byte t.1 b.toNat = 0 ∧ i ≠ 0 ∧ m.recipe = false ∧ (L.php = true → m.php = true) ∧ (b = 10 → m.yblk = none)) :=
  inferInstance

@[inline] def quiet (L : Spec) (t : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false}) (m : Mode) (i : Nat) (b : UInt8) :
    {r : Bool // r = true → Quiet L m i b} :=
  if h : byte t.1 b.toNat = 0 ∧ i ≠ 0 ∧ m.recipe = false ∧ (L.php = true → m.php = true) ∧ (b = 10 → m.yblk = none) then
    match hm : m.ip with
    | [] => ⟨true, fun _ => ⟨h.2.1, h.2.2.1, h.2.2.2.1, t.2 b h.1, h.2.2.2.2, by simp [hm]⟩⟩
    | (_, q) :: _ =>
      if h1 : b ≠ q.ob ∧ b ≠ q.cb then
        ⟨true, fun _ => ⟨h.2.1, h.2.2.1, h.2.2.2.1, t.2 b h.1, h.2.2.2.2, by simp [hm, h1]⟩⟩
      else ⟨false, fun h => nomatch h⟩
  else ⟨false, fun h => nomatch h⟩

def usesWords (L : Spec) : Bool := L.regex || L.istrs.any (·.word != 0)

structure Same (L : Spec) (m n : Mode) : Prop where
  php : m.php = n.php
  recipe : m.recipe = n.recipe
  yblk : m.yblk = n.yblk
  ip : m.ip = n.ip
  words : usesWords L = true → m = n

theorem find_congr {α : Type} {xs : List α} {p q : α → Bool} (h : ∀ x ∈ xs, p x = q x) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem same_rules {L d i m n} (h : Same L m n) : rules L d i m = rules L d i n := by
  by_cases hw : usesWords L = true
  · rw [h.words hw]
  · simp only [usesWords, Bool.or_eq_true, not_or, List.any_eq_true, not_exists, not_and, bne_iff_ne, ne_eq,
      Decidable.not_not, Bool.not_eq_true] at hw
    have e1 : outsidePhp L d i m = outsidePhp L d i n := by unfold outsidePhp; rw [h.php]
    have e2 : recipe L d i m = recipe L d i n := by unfold recipe; rw [h.recipe]
    have e3 : yamlBlock d i m = yamlBlock d i n := by unfold yamlBlock; rw [h.yblk]
    have e4 : holeEdge d i m = holeEdge d i n := by unfold holeEdge; rw [h.ip]
    have e5 : holeString L d i m = holeString L d i n := by
      unfold holeString
      rw [h.ip, find_congr (q := fun q => decide (Has d i q.op ∧ WordFits d n q.word))]
      intro q hq
      simp only [WordFits, hw.2 q hq]
    have e6 : regexLiteral L d i m = regexLiteral L d i n := by
      funext t; unfold regexLiteral; simp [hw.1]
    unfold rules
    rw [e1, e2, e3, e4, e5, e6]

theorem see_keeps {d k} (m : Mode) (i : Nat) :
    (see d k m i).php = m.php ∧ (see d k m i).recipe = m.recipe ∧ (see d k m i).yblk = m.yblk ∧ (see d k m i).ip = m.ip := by
  unfold see; split
  · simp
  · split <;> simp

theorem sees_keep {d k} : ∀ (l : List Nat) (m : Mode), (l.foldl (see d k) m).php = m.php ∧ (l.foldl (see d k) m).recipe = m.recipe ∧
    (l.foldl (see d k) m).yblk = m.yblk ∧ (l.foldl (see d k) m).ip = m.ip
  | [], _ => ⟨rfl, rfl, rfl, rfl⟩
  | i :: l, m => by
    have h1 := sees_keep (d := d) (k := k) l (see d k m i)
    have h2 := see_keeps (d := d) (k := k) m i
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

def seeAll (d : ByteArray) (k : Kind) (m : Mode) (i j : Nat) : {n // n = (List.range' i (j - i)).foldl (see d k) m} :=
  if h : i < j then
    let r := seeAll d k (see d k m i) (i + 1) j
    ⟨r.1, by rw [r.2, show j - i = (j - (i + 1)) + 1 by omega, List.range'_succ, List.foldl_cons]⟩
  else ⟨m, by rw [show j - i = 0 by omega]; rfl⟩
termination_by j - i

@[inline] def step (L : Spec) (words : Bool) (hw : words = usesWords L) (d : ByteArray) (m : Mode) (t : Tok) (i j : Nat) :
    {n // ∀ m', Same L m m' → Same L n (after d m' t i j)} :=
  let m1 : Mode := { m with recipe := t.recipe, php := t.php.getD m.php, yblk := t.yblk.getD m.yblk, ip := t.ip.getD m.ip }
  if h : words = true then
    let r := seeAll d t.kind m1 i j
    ⟨r.1, fun m' hm => by
      have e : m = m' := hm.words (hw ▸ h)
      subst e
      have : r.1 = after d m t i j := r.2
      rw [this]; exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
  else ⟨m1, fun m' hm => by
    have k := sees_keep (d := d) (k := t.kind) (List.range' i (j - i))
      { m' with recipe := t.recipe, php := t.php.getD m'.php, yblk := t.yblk.getD m'.yblk, ip := t.ip.getD m'.ip }
    exact ⟨by rw [after, k.1, hm.php.symm], by rw [after, k.2.1], by rw [after, k.2.2.1, hm.yblk.symm],
      by rw [after, k.2.2.2, hm.ip.symm], fun hh => absurd (hw.trans hh) h⟩⟩

@[specialize f] def readFrom {α : Type} (f : α → Piece → α) (L : Spec)
    (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false})
    (words : Bool) (hw : words = usesWords L) (d : ByteArray) (i : Nat) (m : Mode) (a : α) :
    {r // ∀ m', Same L m m' → ∃ ps, Reads L d i m' ps ∧ r = ps.foldl f a} :=
  if h : i < d.size then
    let q := quiet L hots m i d[i]
    if hq : q.1 = true then
      let n := step L words hw d m (code (i + 1)) i (i + 1)
      let r := readFrom f L hots words hw d (i + 1) n.1 (f a ⟨.code, i, i + 1⟩)
      ⟨r.1, fun m' hm => by
        obtain ⟨ps, h1, h2⟩ := r.2 _ (n.2 m' hm)
        have hc := quiet_code (d := d) (by rw [byte_eq h]; exact q.2 hq)
        simp only [same_rules hm] at hc
        exact ⟨_, .piece h hc (by simp only [code]; omega) h1, h2⟩⟩
    else
      let t := token L d i m
      let j := min (max t.1.stop (i + 1)) d.size
      let n := step L words hw d m t.1 i j
      let r := readFrom f L hots words hw d j n.1 (f a ⟨t.1.kind, i, j⟩)
      ⟨r.1, fun m' hm => by
        obtain ⟨ps, h1, h2⟩ := r.2 _ (n.2 m' hm)
        have hc : FirstRule i (rules L d i m) t.1 := t.2
        have hc : FirstRule i (rules L d i m') t.1 := same_rules hm ▸ hc
        exact ⟨_, .piece h hc rfl h1, h2⟩⟩
  else ⟨a, fun _ _ => ⟨[], .done (by omega), rfl⟩⟩
termination_by d.size - i

def comments (ps : List Piece) : List (Nat × Nat) := (ps.filter (·.kind = .com)).map fun p => (p.start, p.stop)

def scanWith (L : Spec) (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false}) (d : ByteArray) :
    {a : Array (Nat × Nat) // ∃ ps, Reading L d ps ∧ a.toList = comments ps} :=
  let r := readFrom (fun a p => if p.kind = .com then a.push (p.start, p.stop) else a) L hots (usesWords L) rfl d 0 {} #[]
  ⟨r.1, by
    obtain ⟨ps, h1, h2⟩ := r.2 {} ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    refine ⟨ps, h1, ?_⟩
    rw [h2]
    suffices ∀ (a : Array (Nat × Nat)), (ps.foldl (fun a p => if p.kind = .com then a.push (p.start, p.stop) else a) a).toList =
        a.toList ++ comments ps by simpa using this #[]
    clear h1 h2
    induction ps with
    | nil => simp [comments]
    | cons p ps ih =>
      intro a
      simp only [List.foldl_cons, ih, comments, List.filter_cons]
      split <;> simp_all [comments]⟩

def pushMany (n : Nat) (b : UInt8) (a : ByteArray) : {r : ByteArray // r.data.toList = a.data.toList ++ List.replicate n b} :=
  match n with
  | 0 => ⟨a, by simp⟩
  | n + 1 =>
    let r := pushMany n b (a.push b)
    ⟨r.1, by rw [r.2]; simp [List.replicate_succ]⟩

def marks (k : Kind) (ps : List Piece) : Bytes := ps.flatMap fun p => List.replicate (p.stop - p.start) (if p.kind = k then 1 else 0)

def kindMask (k : Kind) (L : Spec) (d : ByteArray) : {a : ByteArray // ∃ ps, Reading L d ps ∧ a.data.toList = marks k ps} :=
  let r := readFrom (fun a p => (pushMany (p.stop - p.start) (if p.kind = k then 1 else 0) a).1) L (hotTable L) (usesWords L) rfl d 0 {}
    (ByteArray.emptyWithCapacity d.size)
  ⟨r.1, by
    obtain ⟨ps, h1, h2⟩ := r.2 {} ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
    refine ⟨ps, h1, ?_⟩
    rw [h2]
    suffices ∀ (a : ByteArray), (ps.foldl (fun a p => (pushMany (p.stop - p.start) (if p.kind = k then 1 else 0) a).1) a).data.toList =
        a.data.toList ++ marks k ps by
      rw [this]; rfl
    clear h1 h2
    induction ps with
    | nil => simp [marks]
    | cons p ps ih =>
      intro a
      simp only [List.foldl_cons, ih, marks, List.flatMap_cons]
      rw [(pushMany (p.stop - p.start) (if p.kind = k then 1 else 0) a).2, List.append_assoc]⟩

def codeMask (L : Spec) (d : ByteArray) : {a : ByteArray // ∃ ps, Reading L d ps ∧ a.data.toList = marks .code ps} := kindMask .code L d

def InString (L : Spec) (d : ByteArray) (t : Nat) : Prop := ∃ ps, Reading L d ps ∧ ∃ p ∈ ps, p.kind = .lit ∧ p.start ≤ t ∧ t < p.stop

theorem marks_at {L d i m ps} (h : Reads L d i m ps) (k : Kind) (t : Nat) :
    (marks k ps)[t]? = some 1 ↔ ∃ p ∈ ps, p.kind = k ∧ p.start ≤ i + t ∧ i + t < p.stop := by
  induction h generalizing t with
  | done => simp [marks]
  | @piece i j m u ps h1 _ h3 h4 ih =>
    have hj : i < j := by omega
    have starts : ∀ {a n qs}, Reads L d a n qs → ∀ q ∈ qs, a ≤ q.start := by
      intro a n qs h
      induction h with
      | done => intro q h; cases h
      | piece h1 _ h3 _ ih =>
        intro q h
        rcases List.mem_cons.mp h with rfl | h
        · exact Nat.le_refl _
        · have := ih q h; omega
    have e : marks k (⟨u.kind, i, j⟩ :: ps) = List.replicate (j - i) (if u.kind = k then 1 else 0) ++ marks k ps := by simp [marks]
    rw [e]
    simp only [List.mem_cons, exists_eq_or_imp]
    rcases Nat.lt_or_ge t (j - i) with h | h
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_replicate, ite_eq_left h]
      constructor
      · intro hh
        split at hh
        · rename_i hk; exact .inl ⟨hk, by omega, by omega⟩
        · simp at hh
      · rintro (⟨hk, -, -⟩ | ⟨q, hq, -, h5, -⟩)
        · rw [ite_eq_left hk]
        · have := starts h4 q hq; omega
    · rw [List.getElem?_append_right (by simpa using h), List.length_replicate, ih, show j + (t - (j - i)) = i + t by omega]
      exact ⟨.inr, fun hh => hh.resolve_left fun h5 => by omega⟩

def strings (L : Spec) (d : ByteArray) : {a : ByteArray // ∀ t, byte a t = 1 ↔ InString L d t} :=
  let a := kindMask .lit L d
  ⟨a.1, fun t => by
    obtain ⟨ps, h1, h2⟩ := a.2
    have h3 := marks_at h1 .lit t
    rw [← h2, Nat.zero_add] at h3
    have h4 : byte a.1 t = 1 ↔ a.1.data.toList[t]? = some 1 := by
      unfold byte
      split
      · rename_i h; rw [List.getElem?_eq_getElem (by simpa using h)]; simp [ByteArray.getElem_eq_getElem_data]
      · rename_i h; rw [List.getElem?_eq_none (by simpa using h)]; simp
    rw [h4, h3]
    exact ⟨fun h => ⟨ps, h1, h⟩, fun ⟨qs, g1, g2⟩ => reading_unique _ _ _ _ h1 g1 ▸ g2⟩⟩

end Cleanker.Read
