import Cleanker.Meaning

namespace Cleanker.Meaning

open Cleanker.Core

def Unique (r : α → Prop) : Prop := ∀ a b, r a → r b → a = b

theorem first_unique {P : Nat → Prop} {i} : Unique (First P i) := by
  intro a b ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd h2 (g3 a h1 h)
  · exact h
  · exact absurd g2 (h3 b g1 h)

theorem while_unique {d p i} : Unique (While d p i) := first_unique

theorem past_unique {d p i} : Unique (Past d p i) := by
  intro a b ha hb
  rcases ha with ⟨k, hk, rfl⟩ | ⟨hn, rfl⟩ <;> rcases hb with ⟨k', hk', rfl⟩ | ⟨hn', rfl⟩
  · rw [first_unique _ _ hk hk']
  · exact absurd hk.2.1 (hn' _ hk.1)
  · exact absurd hk'.2.1 (hn _ hk'.1)
  · rfl

theorem walk_unique {σ ρ : Type} {next : σ → Nat → Move σ ρ} {s i} : Unique (Walk next s i) := by
  intro a b ha
  induction ha with
  | stop h =>
    intro hb
    cases hb with
    | stop h' => rw [h] at h'; cases h'; rfl
    | go h' _ => rw [h] at h'; cases h'
  | go h _ ih =>
    intro hb
    cases hb with
    | stop h' => rw [h] at h'; cases h'
    | go h' w => rw [h] at h'; cases h'; exact ih w

theorem line_unique {d i} : Unique (LineOf d i) := by
  intro a b ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
  have key : ∀ {a b}, a ≤ i → StartsLine d b → (∀ t, a ≤ t → t < i → byte d t ≠ 10) → b ≤ i → ¬ a < b := by
    intro a b _ hb ha hbi hlt
    rcases hb with rfl | hb
    · omega
    · have : b ≠ 0 := by omega
      simp only [before, this, ↓reduceIte] at hb
      exact ha (b - 1) (by omega) (by omega) hb
  have := key h1 g2 h3 g1
  have := key g1 h2 g3 h1
  omega

theorem split_unique {α : Type} {P : α → Prop} {xs a b : List α} {x y a' b'} (h : xs = a ++ x :: a') (h' : xs = b ++ y :: b')
    (hx : P x) (hy : P y) (ha : ∀ q ∈ a, ¬ P q) (hb : ∀ q ∈ b, ¬ P q) : x = y := by
  subst h
  induction a generalizing b with
  | nil => cases b with
    | nil => simp at h'; exact h'.1
    | cons z b => simp at h'; exact absurd (h'.1 ▸ hx) (hb z List.mem_cons_self)
  | cons z a ih => cases b with
    | nil => simp at h'; exact absurd (h'.1 ▸ hy) (ha z List.mem_cons_self)
    | cons w b =>
      simp at h'
      exact ih (fun q hq => ha q (List.mem_cons_of_mem _ hq)) (fun q hq => hb q (List.mem_cons_of_mem _ hq)) h'.2

theorem outsidePhp_unique {L d i m} : Unique (outsidePhp L d i m) := by
  rintro a b ⟨-, -, ha⟩ ⟨-, -, hb⟩
  rcases ha with ⟨k, hk, rfl⟩ | ⟨hn, rfl⟩ <;> rcases hb with ⟨k', hk', rfl⟩ | ⟨hn', rfl⟩
  · rw [first_unique _ _ hk hk']
  · exact absurd hk.2.1 (hn' _ hk.1)
  · exact absurd hk'.2.1 (hn _ hk'.1)
  · rfl

theorem shebang_unique {L d i} : Unique (shebang L d i) := by
  rintro a b ⟨-, -, -, -, j, hj, rfl⟩ ⟨-, -, -, -, k, hk, rfl⟩
  rw [while_unique _ _ hj hk]

theorem recipe_unique {L d i m} : Unique (recipe L d i m) := by
  rintro a b ⟨-, -, j, hj, rfl⟩ ⟨-, -, k, hk, rfl⟩
  rw [while_unique _ _ hj hk]

theorem yamlBlock_unique {d i m} : Unique (yamlBlock d i m) := by
  rintro a b ⟨x, hx, -, j, hj, rfl⟩ ⟨y, hy, -, k, hk, rfl⟩
  rw [hx] at hy; cases hy
  rw [first_unique _ _ hj hk]

theorem phpClose_unique {L d i} : Unique (phpClose L d i) := by
  rintro a b ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; rfl

theorem closes_unique {d marker tabs p} : Unique (ClosesHere d marker tabs p) := by
  rintro a b ⟨e, s, he, -, rfl, -⟩ ⟨e', s', he', -, rfl, -⟩
  rw [while_unique _ _ he he']

theorem has_ext {d : ByteArray} : ∀ {p q : Bytes} {i}, p.length = q.length → Has d i p → Has d i q → p = q
  | [], [], _, _, _, _ => rfl
  | a :: p, b :: q, i, hl, hp, hq => by
    obtain ⟨_, h1, h2⟩ := hp
    obtain ⟨_, g1, g2⟩ := hq
    rw [← h1, ← g1, has_ext (by simpa using hl) h2 g2]

theorem heredoc_unique {L d i} : Unique (heredoc L d i) := by
  rintro a b ⟨-, -, -, tabs, f, t, mk, q, rfl, rfl, h1, h2, h3, -, -, -, h4, -, h5⟩
    ⟨-, -, -, tabs', f', t', mk', q', rfl, rfl, g1, g2, g3, -, -, -, g4, -, g5⟩
  cases while_unique _ _ h1 g1
  have hm : mk = mk' := has_ext (by omega) h3 g3
  subst hm
  cases while_unique _ _ h4 g4
  rcases h5 with ⟨p, j, hp, hj, rfl⟩ | ⟨hn, rfl⟩ <;> rcases g5 with ⟨p', j', hp', hj', rfl⟩ | ⟨hn', rfl⟩
  · cases first_unique _ _ hp hp'
    rw [closes_unique _ _ hj hj']
  · exact absurd hj (hn' _ _ (by have := hp.1; omega) hp.2.1.1)
  · exact absurd hj' (hn _ _ (by have := hp'.1; omega) hp'.2.1.1)
  · rfl

theorem hereString_unique {L d i} : Unique (hereString L d i) := by
  rintro a b ⟨h, hh, ha⟩ ⟨h', hh', hb⟩
  rw [hh] at hh'; cases hh'
  rcases ha with ⟨k, hk, rfl⟩ | ⟨hn, rfl⟩ <;> rcases hb with ⟨k', hk', rfl⟩ | ⟨hn', rfl⟩
  · rw [first_unique _ _ hk hk']
  · exact absurd hk.2.1.2 (hn' _ (by have := hk.1; omega) hk.2.1.1)
  · exact absurd hk'.2.1.2 (hn _ (by have := hk'.1; omega) hk'.2.1.1)
  · rfl

theorem charPrefix_unique {L d i} : Unique (charPrefix L d i) := by
  rintro a b ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  rw [hp] at hq; cases hq; rfl

theorem lineString_unique {L d i} : Unique (lineString L d i) := by
  rintro a b ⟨-, j, hj, rfl⟩ ⟨-, k, hk, rfl⟩
  rw [while_unique _ _ hj hk]

theorem longBracket_unique {d i} : Unique (LongBracket d i) := by
  rintro a b ⟨-, k, hk, -, h⟩ ⟨-, k', hk', -, h'⟩
  cases while_unique _ _ hk hk'
  exact past_unique _ _ h h'

theorem longComment_unique {L d i} : Unique (longComment L d i) := by
  rintro a b ⟨-, -, j, hj, rfl⟩ ⟨-, -, k, hk, rfl⟩
  rw [longBracket_unique _ _ hj hk]

theorem longString_unique {L d i} : Unique (longString L d i) := by
  rintro a b ⟨-, j, hj, rfl⟩ ⟨-, k, hk, rfl⟩
  rw [longBracket_unique _ _ hj hk]

theorem cdata_unique {L d i} : Unique (cdata L d i) := by
  rintro a b ⟨p, hp, j, hj, rfl⟩ ⟨q, hq, k, hk, rfl⟩
  rw [hp] at hq; cases hq
  rw [past_unique _ _ hj hk]

theorem dollarTag_unique {d i} : Unique (DollarTag d i) := by
  rintro a b ⟨-, -, k, hk, -, rfl⟩ ⟨-, -, k', hk', -, rfl⟩
  rw [while_unique _ _ hk hk']

theorem dollarString_unique {L d i} : Unique (dollarString L d i) := by
  rintro a b ⟨-, e, he, j, hj, rfl⟩ ⟨-, e', he', k, hk, rfl⟩
  cases dollarTag_unique _ _ he he'
  rw [past_unique _ _ hj hk]

theorem urlCall_unique {L d i} : Unique (urlCall L d i) := by
  rintro a b ⟨-, -, -, -, -, j, hj, rfl⟩ ⟨-, -, -, -, -, k, hk, rfl⟩
  rw [walk_unique _ _ hj hk]

theorem escaped_unique {L d i} : Unique (escaped L d i) := by
  rintro a b ⟨-, -, rfl⟩ ⟨-, -, rfl⟩; rfl

theorem rubyBlock_unique {L d i} : Unique (rubyBlock L d i) := by
  rintro a b ⟨-, -, -, ha⟩ ⟨-, -, -, hb⟩
  rcases ha with ⟨k, j, hk, hj, rfl⟩ | ⟨hn, rfl⟩ <;> rcases hb with ⟨k', j', hk', hj', rfl⟩ | ⟨hn', rfl⟩
  · cases first_unique _ _ hk hk'
    rw [while_unique _ _ hj hj']
  · exact absurd hk.2.1 (hn' _ hk.1)
  · exact absurd hk'.2.1 (hn _ hk'.1)
  · rfl

theorem charEnd_unique {d i} : Unique (CharEnd d i) := by
  rintro a b (⟨h, k, hk, -, -, rfl⟩ | ⟨h, -, -, rfl, -⟩) (⟨h', k', hk', -, -, rfl⟩ | ⟨h', -, -, rfl, -⟩)
  · rw [first_unique _ _ hk hk']
  · exact absurd h h'
  · exact absurd h' h
  · rfl

theorem charLiteral_unique {L d i} : Unique (charLiteral L d i) := by
  rintro a b ⟨-, -, -, j, hj, rfl⟩ ⟨-, -, -, k, hk, rfl⟩
  rw [charEnd_unique _ _ hj hk]

theorem rawString_unique {L d i} : Unique (rawString L d i) := by
  rintro a b ⟨-, -, r, k, j, hr, hk, -, hj, rfl⟩ ⟨-, -, r', k', j', hr', hk', -, hj', rfl⟩
  have : r = r' := by
    rcases hr with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hr' with ⟨h', rfl⟩ | ⟨h', rfl⟩
    · rfl
    · have := h.2.1.symm.trans h'.2.1; exact absurd this (by decide)
    · have := h.2.1.symm.trans h'.2.1; exact absurd this (by decide)
    · rfl
  subst this
  cases while_unique _ _ hk hk'
  rw [past_unique _ _ hj hj']

theorem cppRawString_unique {L d i} : Unique (cppRawString L d i) := by
  rintro a b ⟨-, -, -, k, j, hk, -, -, hj, rfl⟩ ⟨-, -, -, k', j', hk', -, -, hj', rfl⟩
  cases while_unique _ _ hk hk'
  rw [past_unique _ _ hj hj']

theorem questionChar_unique {L d i} : Unique (questionChar L d i) := by
  rintro a b ⟨-, -, -, -, rfl⟩ ⟨-, -, -, -, rfl⟩; rfl

theorem sigilEnd_unique {d o s} : Unique (SigilEnd d o s) := by
  intro a b ha hb
  unfold SigilEnd at ha hb
  split at ha
  · rename_i h; simp only [h, and_self, ↓reduceIte] at hb
    rcases ha with ⟨k, hk, hj⟩ | ⟨hn, rfl⟩ <;> rcases hb with ⟨k', hk', hj'⟩ | ⟨hn', rfl⟩
    · cases first_unique _ _ hk hk'
      exact while_unique _ _ hj hj'
    · exact absurd hk.2.1 (hn' _ hk.1)
    · exact absurd hk'.2.1 (hn _ hk'.1)
    · rfl
  · rename_i h; simp only [h, ↓reduceIte] at hb
    obtain ⟨-, e, he, hj⟩ := ha
    obtain ⟨-, e', he', hj'⟩ := hb
    cases walk_unique _ _ he he'
    exact while_unique _ _ hj hj'

theorem sigil_unique {L d i} : Unique (sigil L d i) := by
  rintro a b ⟨-, -, -, k, j, hk, hj, rfl⟩ ⟨-, -, -, k', j', hk', hj', rfl⟩
  cases while_unique _ _ hk hk'
  rw [sigilEnd_unique _ _ hj hj']

theorem holeEdge_unique {d i m} : Unique (holeEdge d i m) := by
  rintro a b ⟨dep, q, rest, hm, ha⟩ ⟨dep', q', rest', hm', hb⟩
  rw [hm] at hm'; cases hm'
  rcases ha with ⟨h, rfl⟩ | ⟨h, -, ha⟩ <;> rcases hb with ⟨h', rfl⟩ | ⟨h', -, hb⟩
  · rfl
  · exact absurd h h'
  · exact absurd h' h
  · rcases ha with ⟨o, h1, rfl⟩ | ⟨h1, j, g, hj, rfl⟩ <;> rcases hb with ⟨o', h1', rfl⟩ | ⟨h1', j', g', hj', rfl⟩
    · have : o = o' := by omega
      rw [this]
    · omega
    · omega
    · cases walk_unique _ _ hj hj'; rfl

theorem holeString_unique {L d i m} : Unique (holeString L d i m) := by
  rintro a b ⟨q, hq, j, g, hj, rfl⟩ ⟨q', hq', j', g', hj', rfl⟩
  rw [hq] at hq'; cases hq'
  cases walk_unique _ _ hj hj'; rfl

theorem quotedString_unique {L d i} : Unique (quotedString L d i) := by
  rintro a b ⟨-, q, hq, j, hj, rfl⟩ ⟨-, q', hq', j', hj', rfl⟩
  rw [hq] at hq'; cases hq'
  rw [walk_unique _ _ hj hj']

theorem blockComment_unique {L d i} : Unique (blockComment L d i) := by
  rintro a b ⟨q, hq, j, hj, rfl⟩ ⟨q', hq', j', hj', rfl⟩
  rw [hq] at hq'; cases hq'
  rw [walk_unique _ _ hj hj']

theorem lineComment_unique {L d i} : Unique (lineComment L d i) := by
  rintro a b ⟨p, x, y, hl, hp, hx, ha⟩ ⟨p', x', y', hl', hp', hx', hb⟩
  cases split_unique (P := MarkerFits L d i) hl hl' hp hp' hx hx'
  split at ha
  · rename_i h; simp only [h, ↓reduceIte] at hb
    obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨j', hj', rfl⟩ := hb
    rw [walk_unique _ _ hj hj']
  · rename_i h; simp only [h] at hb
    obtain ⟨j, hj, rfl⟩ := ha
    obtain ⟨j', hj', rfl⟩ := hb
    rw [while_unique _ _ hj hj']

theorem regexLiteral_unique {L d i m} : Unique (regexLiteral L d i m) := by
  rintro a b ⟨-, -, -, k, j, hk, hj, rfl⟩ ⟨-, -, -, k', j', hk', hj', rfl⟩
  cases walk_unique _ _ hk hk'
  rw [while_unique _ _ hj hj']

theorem keyColumn_unique {d i} : Unique (KeyColumn d i) := by
  rintro a b ⟨s, k, hs, hk, rfl⟩ ⟨s', k', hs', hk', rfl⟩
  cases line_unique _ _ hs hs'
  rw [first_unique _ _ hk hk']

theorem yamlHeader_unique {L d i} : Unique (yamlHeader L d i) := by
  rintro a b ⟨-, -, -, -, c, hc, rfl⟩ ⟨-, -, -, -, c', hc', rfl⟩
  rw [keyColumn_unique _ _ hc hc']

theorem rules_unique {L d i m} : ∀ r ∈ rules L d i m, Unique r := by
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨outsidePhp_unique, shebang_unique, recipe_unique, yamlBlock_unique, phpClose_unique, heredoc_unique, hereString_unique,
    charPrefix_unique, lineString_unique, longComment_unique, longString_unique, cdata_unique, dollarString_unique, urlCall_unique,
    escaped_unique, rubyBlock_unique, charLiteral_unique, rawString_unique, cppRawString_unique, questionChar_unique, sigil_unique,
    holeEdge_unique, holeString_unique, quotedString_unique, blockComment_unique, lineComment_unique, regexLiteral_unique,
    yamlHeader_unique⟩

theorem firstRule_unique {i} : ∀ {rs : List Rule}, (∀ r ∈ rs, Unique r) → Unique (FirstRule i rs)
  | [], _, _, _, ha, hb => ha.trans hb.symm
  | r :: rs, h, a, b, ha, hb => by
    rcases ha with ha | ⟨hn, ha⟩ <;> rcases hb with hb | ⟨hn', hb⟩
    · exact h r List.mem_cons_self a b ha hb
    · exact absurd ha (hn' a)
    · exact absurd hb (hn b)
    · exact firstRule_unique (fun r hr => h r (List.mem_cons_of_mem _ hr)) a b ha hb

theorem reads_unique {L d i m} : Unique (Reads L d i m) := by
  intro a b ha
  induction ha generalizing b with
  | done h => intro hb; cases hb with
    | done => rfl
    | piece h' => omega
  | piece h ht hj _ ih => intro hb; cases hb with
    | done h' => omega
    | piece h' ht' hj' hr' =>
      cases firstRule_unique rules_unique _ _ ht ht'
      subst hj hj'
      rw [ih _ hr']

theorem reading_unique (L : Spec) (d : ByteArray) : Unique (Reading L d) := reads_unique

end Cleanker.Meaning
