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

def codes (i j : Nat) : List Piece := (List.range' i (j - i)).map fun t => ⟨.code, t, t + 1⟩

theorem codes_cons {i j} (h : i < j) : codes i j = ⟨.code, i, i + 1⟩ :: codes (i + 1) j := by
  unfold codes; rw [show j - i = (j - (i + 1)) + 1 by omega, List.range'_succ]; rfl

structure Stop where
  at_ : Nat
  sig : UInt8
  wordFrom : Nat
  wordTo : Nat
  inWord : Bool

@[inline] def Stop.mode (s : Stop) (m : Mode) : Mode :=
  { m with sig := s.sig, wordFrom := s.wordFrom, wordTo := s.wordTo, inWord := s.inWord }

def Glides (L : Spec) (d : ByteArray) (m : Mode) (s r : Stop) : Prop :=
  s.at_ ≤ r.at_ ∧ ∀ m', Same L (s.mode m) m' → ∃ n, Same L (r.mode m) n ∧
    ∀ ps, Reads L d r.at_ n ps → Reads L d s.at_ m' (codes s.at_ r.at_ ++ ps)

theorem glides_refl {L d m s} : Glides L d m s s := ⟨Nat.le_refl _, fun m' h => ⟨m', h, fun ps hp => by simpa [codes] using hp⟩⟩

theorem after_code {d i} {m : Mode} (h : m.recipe = false) : after d m (code (i + 1)) i (i + 1) = see d .code m i := by
  cases m; simp_all [after, code]

theorem glides_step {L d m s r u} (h : s.at_ < d.size) (hu : u.at_ = s.at_ + 1) (hq : Quiet L m s.at_ (byte d s.at_))
    (hw : usesWords L = true → u.mode m = see d .code (s.mode m) s.at_) (g : Glides L d m u r) : Glides L d m s r := by
  refine ⟨by have := g.1; omega, fun m' hm => ?_⟩
  have hr : m'.recipe = false := hm.recipe.symm.trans hq.2.1
  have k := see_keeps (d := d) (k := .code) m' s.at_
  obtain ⟨n, h1, h2⟩ := g.2 (see d .code m' s.at_)
    ⟨hm.php.trans k.1.symm, hm.recipe.trans k.2.1.symm, hm.yblk.trans k.2.2.1.symm, hm.ip.trans k.2.2.2.symm, fun hh => by rw [hw hh, hm.words hh]⟩
  refine ⟨n, h1, fun ps hp => ?_⟩
  have h3 := h2 ps hp
  rw [codes_cons (by have := g.1; omega), List.cons_append]
  have hc := quiet_code (d := d) (show Quiet L (s.mode m) s.at_ (byte d s.at_) from hq)
  rw [same_rules hm] at hc
  exact .piece h hc (by simp only [code]; omega) (by rw [after_code hr, ← hu]; exact h3)

def glide (L : Spec) (t : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false}) (words : Bool) (hw : words = usesWords L)
    (d : ByteArray) (m : Mode) (nl hole : Bool) (o c : UInt8)
    (ok : ∀ j b, j ≠ 0 → byte t.1 b.toNat = 0 → (b = 10 → nl = true) → (hole = true → b ≠ o ∧ b ≠ c) → Quiet L m j b)
    (i : Nat) (h0 : i ≠ 0) (sig : UInt8) (a z : Nat) (w : Bool) : {r // Glides L d m ⟨i, sig, a, z, w⟩ r} :=
  if h : i < d.size then
    let b := d[i]
    if h1 : byte t.1 b.toNat = 0 then
      if h2 : b = 10 ∧ nl = false then ⟨_, glides_refl⟩
      else if h3 : hole = true ∧ (b = o ∨ b = c) then ⟨_, glides_refl⟩
      else
        have hq : Quiet L m i (byte d i) := by
          rw [byte_eq h]; exact ok i _ h0 h1 (fun e => by simpa using fun hh => h2 ⟨e, hh⟩) fun e => by simpa using fun hh => h3 ⟨e, hh⟩
        if hx : words = true then
          if h4 : isWs b = true then
            let r := glide L t words hw d m nl hole o c ok (i + 1) (by omega) sig a z false
            ⟨r.1, glides_step h rfl hq (fun _ => by simp [see, Stop.mode, byte_eq h, show isWs d[i] = true from h4]) r.2⟩
          else if h5 : isIdent b = true then
            let r := glide L t words hw d m nl hole o c ok (i + 1) (by omega) b (if w = true then a else i) (i + 1) true
            ⟨r.1, glides_step h rfl hq (fun _ => by simp [see, Stop.mode, byte_eq h, show isWs d[i] = false by simpa using h4, show isIdent d[i] = true from h5, b]; grind) r.2⟩
          else
            let r := glide L t words hw d m nl hole o c ok (i + 1) (by omega) b 0 0 false
            ⟨r.1, glides_step h rfl hq (fun _ => by simp [see, Stop.mode, byte_eq h, show isWs d[i] = false by simpa using h4, show isIdent d[i] = false by simpa using h5, b]) r.2⟩
        else
          let r := glide L t words hw d m nl hole o c ok (i + 1) (by omega) sig a z w
          ⟨r.1, glides_step h rfl hq (fun hh => absurd (hw.trans hh) hx) r.2⟩
    else ⟨_, glides_refl⟩
  else ⟨_, glides_refl⟩
termination_by d.size - i

def coast (L : Spec) (t : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false}) (words : Bool)
    (hw : words = usesWords L) (d : ByteArray) (i : Nat) (m : Mode) :
    {s // Glides L d m ⟨i, m.sig, m.wordFrom, m.wordTo, m.inWord⟩ s} :=
  if h0 : i ≠ 0 ∧ m.recipe = false ∧ (!L.php || m.php) = true then
    glide L t words hw d m m.yblk.isNone (!m.ip.isEmpty) ((m.ip.head?.map (·.2.ob)).getD 0) ((m.ip.head?.map (·.2.cb)).getD 0)
      (fun j b g0 g1 g2 g3 => ⟨g0, h0.2.1, fun hp => by simpa [hp] using h0.2.2, t.2 b g1, fun e => by simpa using g2 e, fun q hq => by
        cases hm : m.ip with
        | nil => simp [hm] at hq
        | cons x xs => simp only [hm, List.head?_cons, Option.some.injEq] at hq; subst hq; simpa [hm] using g3 (by simp [hm])⟩)
      i h0.1 m.sig m.wordFrom m.wordTo m.inWord
  else ⟨_, glides_refl⟩

theorem foldl_still {α β : Type} (a : α) (l : List β) : l.foldl (fun x _ => x) a = a := by induction l <;> simp_all

@[specialize f g] def readFrom {α : Type} (f : α → Piece → α) (g : α → Nat → Nat → α)
    (hg : ∀ a i j, i ≤ j → g a i j = (codes i j).foldl f a) (L : Spec)
    (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false})
    (words : Bool) (hw : words = usesWords L) (d : ByteArray) (i : Nat) (m : Mode) (a : α) :
    {r // ∀ m', Same L m m' → ∃ ps, Reads L d i m' ps ∧ r = ps.foldl f a} :=
  if h : i < d.size then
    let ⟨s, hc⟩ := coast L hots words hw d i m
    if hs : i < s.at_ then
      let r := readFrom f g hg L hots words hw d s.at_ (s.mode m) (g a i s.at_)
      ⟨r.1, fun m' hm => by
        obtain ⟨n, h1, h2⟩ := hc.2 m' hm
        obtain ⟨ps, h3, h4⟩ := r.2 n h1
        exact ⟨_, h2 ps h3, by rw [h4, hg _ _ _ hc.1, List.foldl_append]⟩⟩
    else
      let t := token L d i m
      let j := min (max t.1.stop (i + 1)) d.size
      let n := step L words hw d m t.1 i j
      let r := readFrom f g hg L hots words hw d j n.1 (f a ⟨t.1.kind, i, j⟩)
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
  let r := readFrom (fun a p => if p.kind = .com then a.push (p.start, p.stop) else a) (fun a _ _ => a)
    (fun a i j _ => by simp [codes, List.foldl_map, foldl_still]) L hots (usesWords L) rfl d 0 {} #[]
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

theorem pushes_codes (k : Kind) (a : ByteArray) (i j : Nat) (h : i ≤ j) : (pushMany (j - i) (if .code = k then 1 else 0) a).1 =
    (codes i j).foldl (fun a p => (pushMany (p.stop - p.start) (if p.kind = k then 1 else 0) a).1) a := by
  by_cases e : i = j
  · subst e; rw [Nat.sub_self]; simp [codes]; rfl
  · rw [codes_cons (by omega), List.foldl_cons, ← pushes_codes k _ (i + 1) j (by omega), show j - i = (j - (i + 1)) + 1 by omega]
    show _ = (pushMany _ _ (pushMany (i + 1 - i) _ a).1).1
    rw [show i + 1 - i = 1 by omega]; rfl
termination_by j - i

def marks (k : Kind) (ps : List Piece) : Bytes := ps.flatMap fun p => List.replicate (p.stop - p.start) (if p.kind = k then 1 else 0)

def kindMask (k : Kind) (L : Spec) (d : ByteArray) (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false} := hotTable L) : {a : ByteArray // ∃ ps, Reading L d ps ∧ a.data.toList = marks k ps} :=
  let r := readFrom (fun a p => (pushMany (p.stop - p.start) (if p.kind = k then 1 else 0) a).1)
    (fun a i j => (pushMany (j - i) (if .code = k then 1 else 0) a).1) (pushes_codes k) L hots (usesWords L) rfl d 0 {}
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

theorem kindMask_hots {k L d} (t u) : (kindMask k L d t).1 = (kindMask k L d u).1 := by
  obtain ⟨ps, h1, h2⟩ := (kindMask k L d t).2
  obtain ⟨qs, h3, h4⟩ := (kindMask k L d u).2
  cases reading_unique _ _ _ _ h1 h3
  exact ByteArray.ext (Array.toList_inj.mp (h2.trans h4.symm))

def codeMask (L : Spec) (d : ByteArray) (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false} := hotTable L) :
    {a : ByteArray // ∃ ps, Reading L d ps ∧ a.data.toList = marks .code ps} := kindMask .code L d hots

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

def strings (L : Spec) (d : ByteArray) (hots : {t : ByteArray // ∀ b : UInt8, byte t b.toNat = 0 → hot L b = false} := hotTable L) :
    {a : ByteArray // ∀ t, byte a t = 1 ↔ InString L d t} :=
  let a := kindMask .lit L d hots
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
