import Leash.ShellArith

namespace Leash.ShellArith

open Leash.ArithRules

theorem BinOp.one_answer {op : BinOp} {a b v w : Num} (hv : op.Answers a b (.ok v)) (hw : op.Answers a b (.ok w)) : v = w := by
  cases op with
  | rule => exact Subtype.ext (ArithRules.one_answer hv hw)
  | other => exact Except.ok.inj (hv.trans hw.symm)

theorem unread_right {L : Level} {t : Tok} {op : BinOp} {l r r' v v' : Num} (hop : opAt L t = some op)
    (hr : rightRuns t true l = true → r = r') (hv : op.Answers l r (.ok v)) (hv' : op.Answers l r' (.ok v')) : v = v' := by
  by_cases h : rightRuns t true l = true
  · exact BinOp.one_answer hv (hr h ▸ hv')
  · cases t <;> try exact absurd rfl h
    all_goals
      cases L <;> cases hop
      obtain rfl := Except.ok.inj hv
      obtain rfl := Except.ok.inj hv'
      simp only [rightRuns, Bool.true_and, Bool.not_eq_true, bne] at h
      simp only [bne, h, Bool.not_false, Bool.true_or, Bool.false_and]

inductive Place.Alike (d : Bool) : Place → Place → Prop where
  | same {p} : Alike d p p
  | after {L l l'} : (d = true → l = l') → Alike d (.after L l) (.after L l')

theorem Place.Alike.after_inv {d : Bool} {L : Level} {l : Num} {q : Place} (h : Place.Alike d (.after L l) q) :
    ∃ l', q = .after L l' ∧ (d = true → l = l') := by
  cases h with
  | same => exact ⟨_, rfl, fun _ => rfl⟩
  | after hl => exact ⟨_, rfl, hl⟩

theorem rightRuns_alike {t : Tok} {d : Bool} {l l' : Num} (h : d = true → l = l') : rightRuns t d l = rightRuns t d l' := by
  cases d with
  | true => rw [h rfl]
  | false => cases t <;> rfl

theorem Follows.one_result {cx : Ctx} {p : Place} {d : Bool} {vs : AState} {ts : List Tok} {out : Res} (h : Follows cx p d vs ts out) :
    ∀ {q : Place} {v vs1 rest w vs2 rest2}, out = .ok (v, vs1, rest) → Follows cx q d vs ts (.ok (w, vs2, rest2)) → p.Alike d q →
      vs1 = vs2 ∧ rest = rest2 ∧ (d = true → v = w) := by
  induction h with
  | first hL _ _ ih1 ih2 =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases hs
    cases hq with
    | first _ h1 h2 =>
      obtain ⟨rfl, rfl, hl⟩ := ih1 rfl h1 .same
      exact ih2 e h2 (.after hl)
    | _ => cases hL
  | done hn =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs with
    | same => cases hq with
      | done => exact ⟨rfl, rfl, fun _ => rfl⟩
      | step hop => simp [heads, hop] at hn
    | after hl => cases hq with
      | done => exact ⟨rfl, rfl, hl⟩
      | step hop => simp [heads, hop] at hn
  | step hop _ hv _ ih1 ih2 =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    obtain ⟨l', rfl, hl⟩ := hs.after_inv
    cases hq with
    | done hn => simp [heads, hop] at hn
    | step hop' h1 hv' h2 =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      rw [← rightRuns_alike hl] at h1
      obtain ⟨rfl, rfl, hr⟩ := ih1 rfl h1 .same
      refine ih2 e h2 (.after fun hd => ?_)
      subst hd
      obtain rfl := hl rfl
      exact unread_right hop hr (hv rfl) (hv' rfl)
  | assign ht ho hg _ hv ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | assign _ ho' hg' h1 hv' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      obtain ⟨rfl, rfl, hr⟩ := ih rfl h1 .same
      obtain rfl := hr rfl
      obtain rfl := BinOp.one_answer hv hv'
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | noAssign hn => simp [assigns, ht, isAssignOp_eq, ho] at hn
  | assignSkipped ha _ ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | assignSkipped _ h1 =>
      obtain ⟨rfl, rfl, _⟩ := ih rfl h1 .same
      exact ⟨rfl, rfl, fun _ => rfl⟩
    | noAssign hn => rw [ha] at hn; cases hn
  | noAssign ha _ ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases hs
    cases hq with
    | first h => cases h
    | assign ht ho => simp [assigns, ht, isAssignOp_eq, ho] at ha
    | assignSkipped hn => rw [ha] at hn; cases hn
    | noAssign _ h1 => exact ih e h1 .same
  | noCond _ hn ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | noCond h1 => exact ih rfl h1 .same
    | cond h1 =>
      obtain ⟨_, rfl, _⟩ := ih rfl h1 .same
      cases hn
  | cond _ _ _ ih1 ih2 ih3 =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | noCond h1 hn =>
      obtain ⟨_, rfl, _⟩ := ih1 rfl h1 .same
      cases hn
    | @cond _ _ _ c' _ _ a' _ _ b' _ _ h1 h2 h3 =>
      obtain ⟨rfl, e, hc⟩ := ih1 rfl h1 .same
      cases e
      rename Bool => d
      cases d with
      | false =>
        obtain ⟨rfl, e, _⟩ := ih2 rfl h2 .same
        cases e
        obtain ⟨rfl, rfl, _⟩ := ih3 rfl h3 .same
        exact ⟨rfl, rfl, nofun⟩
      | true =>
        obtain rfl := hc rfl
        obtain ⟨rfl, e, ha⟩ := ih2 rfl h2 .same
        cases e
        obtain ⟨rfl, rfl, hb⟩ := ih3 rfl h3 .same
        refine ⟨rfl, rfl, fun _ => ?_⟩
        split
        · next h => exact ha (by simpa using h)
        · next h => exact hb (by simpa using h)
  | noPower _ hn ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | noPower h1 => exact ih rfl h1 .same
    | power h1 =>
      obtain ⟨_, rfl, _⟩ := ih rfl h1 .same
      cases hn
  | power _ _ hv ih1 ih2 =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | noPower h1 hn =>
      obtain ⟨_, rfl, _⟩ := ih1 rfl h1 .same
      cases hn
    | power h1 h2 hv' =>
      obtain ⟨rfl, e, hl⟩ := ih1 rfl h1 .same
      cases e
      obtain ⟨rfl, rfl, hr⟩ := ih2 rfl h2 .same
      exact ⟨rfl, rfl, fun hd => by rw [(hv hd).2, (hv' hd).2, hl hd, hr hd]⟩
  | sign hop _ hv ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | sign hop' h1 hv' =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      obtain ⟨rfl, rfl, ha⟩ := ih rfl h1 .same
      exact ⟨rfl, rfl, fun hd => BinOp.one_answer hv (ha hd ▸ hv')⟩
    | noSign hn => simp [heads, hop] at hn
  | noSign hn _ ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases hs
    cases hq with
    | first h => cases h
    | sign hop => simp [heads, hop] at hn
    | noSign _ h1 => exact ih e h1 .same
  | group _ ih =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases e
    cases hs
    cases hq with
    | first h => cases h
    | group h1 =>
      obtain ⟨rfl, e, hv⟩ := ih rfl h1 .same
      cases e
      exact ⟨rfl, rfl, hv⟩
    | leaf hn => cases hn
  | leaf hn he =>
    intro q v vs1 rest w vs2 rest2 e hq hs
    cases hs
    cases hq with
    | first h => cases h
    | group => cases hn
    | leaf _ he' =>
      cases (e.symm.trans he.symm).trans he'
      exact ⟨rfl, rfl, fun _ => rfl⟩
  | _ => intro _ _ _ _ _ _ _ e; cases e

theorem one_value {cx : Ctx} {vs : AState} {ts : List Tok} {x y : Num × AState × List Tok}
    (hx : Follows cx (.whole .comma) true vs ts (.ok x)) (hy : Follows cx (.whole .comma) true vs ts (.ok y)) : x = y := by
  obtain ⟨h1, h2, h3⟩ := hx.one_result rfl hy .same
  exact Prod.ext (h3 rfl) (Prod.ext h1 h2)

def tenMinusThreeMinusTwo : List Tok :=
  [.num ⟨10, by decide⟩, .minus, .num ⟨3, by decide⟩, .minus, .num ⟨2, by decide⟩]

theorem grouped_from_the_left {x : Num × AState × List Tok}
    (h : Follows {} (.whole .comma) true [] tenMinusThreeMinusTwo (.ok x)) : x.1.1 = 5 := by
  have five : Follows {} (.whole .comma) true [] tenMinusThreeMinusTwo (.ok (⟨5, by decide⟩, [], [])) :=
    (pCommaIn {} true [] tenMinusThreeMinusTwo).2
  rw [one_value h five]

end Leash.ShellArith
