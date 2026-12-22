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

inductive Same (d : Bool) : Res → Res → Prop where
  | value {v w vs rest} : (d = true → v = w) → Same d (.ok (v, vs, rest)) (.ok (w, vs, rest))
  | failure {e} : Same d (.error e) (.error e)
  | leftGaveUp {vs out} : Same d (.error (vs, tooComplex)) out
  | rightGaveUp {vs out} : Same d out (.error (vs, tooComplex))

macro "gave_up" : tactic => `(tactic| first | exact .leftGaveUp | exact .rightGaveUp)

theorem same_self {d : Bool} (out : Res) : Same d out out := by
  rcases out with _ | ⟨_, _, _⟩
  · exact .failure
  · exact .value fun _ => rfl

theorem ends_same {cx : Ctx} {d : Bool} {v w : Num} {vs : AState} {rest : List Tok} (h : d = true → v = w) :
    Same d (ends cx d v vs rest) (ends cx d w vs rest) := by
  unfold ends
  split
  · exact .value h
  · exact .failure

theorem skips_then {d : Bool} {c c' : Num} (h : d = true → c = c') : (d && c.1 != 0) = (d && c'.1 != 0) := by
  cases d with
  | false => rfl
  | true => rw [h rfl]

theorem skips_else {d : Bool} {c c' : Num} (h : d = true → c = c') : (d && c.1 == 0) = (d && c'.1 == 0) := by
  cases d with
  | false => rfl
  | true => rw [h rfl]

theorem BinOp.answer_or_error {op : BinOp} {a b v : Num} {e : String} (hv : op.Answers a b (.ok v)) (he : op.Answers a b (.error e)) : False := by
  cases op with
  | rule => exact refused_has_no_answer he.1 hv
  | other => cases he

theorem BinOp.one_error {op : BinOp} {a b : Num} {e e' : String} (h : op.Answers a b (.error e)) (h' : op.Answers a b (.error e')) : e = e' := by
  cases op with
  | rule => exact h.2.trans h'.2.symm
  | other => cases h

theorem sign_never_fails {t : Tok} {op : BinOp} {a : Num} {e : String} (hop : signAt t = some op) : ¬ op.Answers 0 a (.error e) := by
  cases t <;> cases hop <;> intro h
  · exact h.1
  · exact h.1
  · cases h
  · cases h

theorem unread_right_fails {L : Level} {t : Tok} {op : BinOp} {l r r' v : Num} {e : String} (hop : opAt L t = some op)
    (hr : rightRuns t true l = true → r = r') (hv : op.Answers l r (.ok v)) (he : op.Answers l r' (.error e)) : False := by
  by_cases h : rightRuns t true l = true
  · exact BinOp.answer_or_error hv (hr h ▸ he)
  · cases t <;> try exact h rfl
    all_goals
      cases L <;> cases hop
      cases he

theorem unread_right_error {L : Level} {t : Tok} {op : BinOp} {l r r' : Num} {e e' : String} (hop : opAt L t = some op)
    (hr : rightRuns t true l = true → r = r') (h1 : op.Answers l r (.error e)) (h2 : op.Answers l r' (.error e')) : e = e' := by
  by_cases h : rightRuns t true l = true
  · exact BinOp.one_error h1 (hr h ▸ h2)
  · cases t <;> try exact absurd rfl h
    all_goals
      cases L <;> cases hop
      cases h1

theorem Follows.one_result {cx : Ctx} {p : Place} {d : Bool} {vs : AState} {ts : List Tok} {out : Res} (h : Follows cx p d vs ts out) :
    ∀ {q : Place} {out' : Res}, Follows cx q d vs ts out' → p.Alike d q → Same d out out' := by
  induction h with
  | tooLong => intros; exact .leftGaveUp
  | first hL _ _ ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first _ h1 h2 =>
      cases ih1 h1 .same with
      | value hl => exact ih2 h2 (.after hl)
    | firstFails _ h1 => cases ih1 h1 .same; exact .rightGaveUp
    | _ => cases hL
  | firstFails hL _ ih1 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first _ h1 _ => cases ih1 h1 .same; exact .leftGaveUp
    | firstFails _ h1 => cases ih1 h1 .same <;> first | exact .failure | gave_up
    | _ => cases hL
  | done hn =>
    intro q out' hq hs
    cases hs with
    | same => cases hq with
      | tooLong => exact .rightGaveUp
      | done => exact .value fun _ => rfl
      | step hop | stepFails hop | stepRefused hop => simp [heads, hop] at hn
    | after hl => cases hq with
      | tooLong => exact .rightGaveUp
      | done => exact .value hl
      | step hop | stepFails hop | stepRefused hop => simp [heads, hop] at hn
  | step hop _ hv _ ih1 ih2 =>
    intro q out' hq hs
    obtain ⟨l', rfl, hl⟩ := hs.after_inv
    cases hq with
    | tooLong => exact .rightGaveUp
    | done hn => simp [heads, hop] at hn
    | step hop' h1 hv' h2 =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      rw [← rightRuns_alike hl] at h1
      cases ih1 h1 .same with
      | value hr =>
        refine ih2 h2 (.after fun hd => ?_)
        subst hd
        obtain rfl := hl rfl
        exact unread_right hop hr (hv rfl) (hv' rfl)
    | stepFails hop' h1 =>
      rw [← rightRuns_alike hl] at h1
      cases ih1 h1 .same
      exact .rightGaveUp
    | stepRefused hop' h1 he =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      obtain rfl := hl rfl
      cases ih1 h1 .same with
      | value hr => exact (unread_right_fails hop hr (hv rfl) he).elim
  | stepFails hop _ ih1 =>
    intro q out' hq hs
    obtain ⟨l', rfl, hl⟩ := hs.after_inv
    cases hq with
    | tooLong => exact .rightGaveUp
    | done hn => simp [heads, hop] at hn
    | step _ h1 | stepFails _ h1 =>
      rw [← rightRuns_alike hl] at h1
      cases ih1 h1 .same <;> first | exact .failure | gave_up
    | stepRefused _ h1 =>
      obtain rfl := hl rfl
      cases ih1 h1 .same
      exact .leftGaveUp
  | stepRefused hop _ he ih1 =>
    intro q out' hq hs
    obtain ⟨l', rfl, hl⟩ := hs.after_inv
    obtain rfl := hl rfl
    cases hq with
    | tooLong => exact .rightGaveUp
    | done hn => simp [heads, hop] at hn
    | step hop' h1 hv' =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      cases ih1 h1 .same with
      | value hr => exact (unread_right_fails hop (fun h => (hr h).symm) (hv' rfl) he).elim
    | stepFails _ h1 =>
      cases ih1 h1 .same
      exact .rightGaveUp
    | stepRefused hop' h1 he' =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      cases ih1 h1 .same with
      | value hr =>
        obtain rfl := unread_right_error hop hr he he'
        exact .failure
  | assign ht ho hg _ hv hp ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign _ ho' hg' h1 hv' hp' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        obtain rfl := BinOp.one_answer hv hv'
        cases hp.symm.trans hp'
        exact .value fun _ => rfl
    | storeFails _ ho' hg' h1 hv' hp' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        obtain rfl := BinOp.one_answer hv hv'
        cases hp.symm.trans hp'
    | assignRefused _ ho' hg' h1 he =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        exact (BinOp.answer_or_error hv he).elim
    | assignFails _ hg' h1 =>
      cases hg.symm.trans hg'
      cases ih h1 .same
      exact .rightGaveUp
    | targetFails _ hg' => cases hg.symm.trans hg'
    | noAssign hn => simp [assigns, ht, isAssignOp_eq, ho] at hn
  | storeFails ht ho hg _ hv hp ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign _ ho' hg' h1 hv' hp' | storeFails _ ho' hg' h1 hv' hp' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        obtain rfl := BinOp.one_answer hv hv'
        cases hp.symm.trans hp' <;> exact .failure
    | assignRefused _ ho' hg' h1 he =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        exact (BinOp.answer_or_error hv he).elim
    | assignFails _ hg' h1 =>
      cases hg.symm.trans hg'
      cases ih h1 .same
      exact .rightGaveUp
    | targetFails _ hg' => cases hg.symm.trans hg'
    | noAssign hn => simp [assigns, ht, isAssignOp_eq, ho] at hn
  | assignRefused ht ho hg _ he ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign _ ho' hg' h1 hv' | storeFails _ ho' hg' h1 hv' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        exact (BinOp.answer_or_error hv' he).elim
    | assignRefused _ ho' hg' h1 he' =>
      obtain rfl := Option.some.inj (ho.symm.trans ho')
      cases hg.symm.trans hg'
      cases ih h1 .same with
      | value hr =>
        obtain rfl := hr rfl
        obtain rfl := BinOp.one_error he he'
        exact .failure
    | assignFails _ hg' h1 =>
      cases hg.symm.trans hg'
      cases ih h1 .same
      exact .rightGaveUp
    | targetFails _ hg' => cases hg.symm.trans hg'
    | noAssign hn => simp [assigns, ht, isAssignOp_eq, ho] at hn
  | assignFails ha hg _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign _ _ hg' h1 | storeFails _ _ hg' h1 | assignRefused _ _ hg' h1 | assignFails _ hg' h1 =>
      cases hg.symm.trans hg'
      cases ih h1 .same <;> first | exact .failure | gave_up
    | targetFails _ hg' => cases hg.symm.trans hg'
    | noAssign hn => rw [ha] at hn; cases hn
  | targetFails ha hg =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign _ _ hg' | storeFails _ _ hg' | assignRefused _ _ hg' | assignFails _ hg' | targetFails _ hg' =>
      cases hg.symm.trans hg' <;> exact .failure
    | noAssign hn => rw [ha] at hn; cases hn
  | assignSkipped ha _ ih | assignSkippedFails ha _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assignSkipped _ h1 | assignSkippedFails _ h1 =>
      cases ih h1 .same <;> first | exact .value nofun | exact .failure | gave_up
    | noAssign hn => rw [ha] at hn; cases hn
  | noAssign ha _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | assign ht ho | storeFails ht ho | assignRefused ht ho => simp [assigns, ht, isAssignOp_eq, ho] at ha
    | assignSkipped hn | assignSkippedFails hn | assignFails hn | targetFails hn => rw [ha] at hn; cases hn
    | noAssign _ h1 => exact ih h1 .same
  | noCond _ hn ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 | condFails h1 =>
      cases ih h1 .same
      first | exact .value ‹_› | gave_up
    | cond h1 | thenFails h1 | noColon h1 | elseFails h1 =>
      cases ih h1 .same
      cases hn
  | condFails _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 | condFails h1 | cond h1 | thenFails h1 | noColon h1 | elseFails h1 =>
      cases ih h1 .same <;> first | exact .failure | gave_up
  | @cond d _ _ c _ _ a _ _ b _ _ _ _ _ ih1 ih2 ih3 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 hn => cases ih1 h1 .same; cases hn
    | condFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | @cond _ _ _ c' _ _ a' _ _ b' _ _ h1 h2 h3 =>
      cases ih1 h1 .same with
      | value hc =>
        cases d with
        | false =>
          cases ih2 h2 .same
          cases ih3 h3 .same
          exact .value nofun
        | true =>
          obtain rfl := hc rfl
          cases ih2 h2 .same with
          | value ha =>
            cases ih3 h3 .same with
            | value hb =>
              refine .value fun _ => ?_
              split
              · next h => exact ha (by simpa using h)
              · next h => exact hb (by simpa using h)
    | thenFails h1 h2 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        exact .rightGaveUp
    | noColon h1 h2 hn =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        cases hn
    | elseFails h1 h2 h3 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        rw [← skips_else hc] at h3
        cases ih2 h2 .same
        cases ih3 h3 .same
        exact .rightGaveUp
  | thenFails _ _ ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 hn => cases ih1 h1 .same; cases hn
    | condFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | cond h1 h2 | thenFails h1 h2 | noColon h1 h2 | elseFails h1 h2 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same <;> first | exact .failure | gave_up
  | noColon _ _ hn ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 hn => cases ih1 h1 .same; cases hn
    | condFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | cond h1 h2 | elseFails h1 h2 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        cases hn
    | thenFails h1 h2 | noColon h1 h2 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        first | exact .failure | gave_up
  | elseFails _ _ _ ih1 ih2 ih3 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noCond h1 hn => cases ih1 h1 .same; cases hn
    | condFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | cond h1 h2 h3 | elseFails h1 h2 h3 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        rw [← skips_else hc] at h3
        cases ih2 h2 .same
        cases ih3 h3 .same <;> first | exact .failure | gave_up
    | thenFails h1 h2 =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        exact .rightGaveUp
    | noColon h1 h2 hn =>
      cases ih1 h1 .same with
      | value hc =>
        rw [← skips_then hc] at h2
        cases ih2 h2 .same
        cases hn
  | noPower _ hn ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noPower h1 | baseFails h1 =>
      cases ih h1 .same
      first | exact .value ‹_› | gave_up
    | power h1 | exponentFails h1 | exponentNegative h1 =>
      cases ih h1 .same
      cases hn
  | baseFails _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noPower h1 | baseFails h1 | power h1 | exponentFails h1 | exponentNegative h1 =>
      cases ih h1 .same <;> first | exact .failure | gave_up
  | power _ _ hv ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noPower h1 hn => cases ih1 h1 .same; cases hn
    | baseFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | power h1 h2 hv' =>
      cases ih1 h1 .same with
      | value hl =>
        cases ih2 h2 .same with
        | value hr => exact .value fun hd => by rw [(hv hd).2, (hv' hd).2, hl hd, hr hd]
    | exponentFails h1 h2 =>
      cases ih1 h1 .same
      cases ih2 h2 .same
      exact .rightGaveUp
    | exponentNegative h1 h2 hn =>
      cases ih1 h1 .same
      cases ih2 h2 .same with
      | value hr =>
        obtain rfl := hr rfl
        exact absurd (hv rfl).1 (Int.not_le.mpr hn)
  | exponentFails _ _ ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noPower h1 hn => cases ih1 h1 .same; cases hn
    | baseFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | power h1 h2 | exponentFails h1 h2 | exponentNegative h1 h2 =>
      cases ih1 h1 .same
      cases ih2 h2 .same <;> first | exact .failure | gave_up
  | exponentNegative _ _ hn ih1 ih2 =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | noPower h1 hn => cases ih1 h1 .same; cases hn
    | baseFails h1 => cases ih1 h1 .same; exact .rightGaveUp
    | power h1 h2 hv =>
      cases ih1 h1 .same
      cases ih2 h2 .same with
      | value hr =>
        obtain rfl := hr rfl
        exact absurd (hv rfl).1 (Int.not_le.mpr hn)
    | exponentFails h1 h2 | exponentNegative h1 h2 =>
      cases ih1 h1 .same
      cases ih2 h2 .same
      first | exact .failure | gave_up
  | sign hop _ hv ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | sign hop' h1 hv' =>
      obtain rfl := Option.some.inj (hop.symm.trans hop')
      cases ih h1 .same with
      | value ha => exact .value fun hd => BinOp.one_answer hv (ha hd ▸ hv')
    | signFails _ h1 => cases ih h1 .same; exact .rightGaveUp
    | noSign hn => simp [heads, hop] at hn
  | signFails hop _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | sign _ h1 | signFails _ h1 => cases ih h1 .same <;> first | exact .failure | gave_up
    | noSign hn => simp [heads, hop] at hn
  | noSign hn _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | sign hop | signFails hop => simp [heads, hop] at hn
    | noSign _ h1 => exact ih h1 .same
  | group _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | group h1 => cases ih h1 .same with
      | value hv => exact ends_same hv
    | groupFails h1 => cases ih h1 .same; exact .rightGaveUp
    | groupOpen h1 hn => cases ih h1 .same; cases hn
    | leaf hn => cases hn
  | groupFails _ ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | group h1 | groupFails h1 | groupOpen h1 => cases ih h1 .same <;> first | exact .failure | gave_up
    | leaf hn => cases hn
  | groupOpen _ hn ih =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | group h1 => cases ih h1 .same; cases hn
    | groupFails h1 | groupOpen h1 =>
      cases ih h1 .same
      first | exact .failure | gave_up
    | leaf hn => cases hn
  | leaf hn he =>
    intro q out' hq hs
    cases hs
    cases hq with
    | tooLong => exact .rightGaveUp
    | first h | firstFails h => cases h
    | group | groupFails | groupOpen => cases hn
    | leaf _ he' =>
      subst he he'
      exact same_self _

theorem one_outcome {cx : Ctx} {vs : AState} {ts : List Tok} {x y : Res}
    (hx : Follows cx (.whole .comma) true vs ts x) (hy : Follows cx (.whole .comma) true vs ts y) :
    x = y ∨ (∃ vs, x = .error (vs, tooComplex)) ∨ ∃ vs, y = .error (vs, tooComplex) := by
  cases hx.one_result hy .same with
  | value h => exact .inl (by rw [h rfl])
  | failure => exact .inl rfl
  | leftGaveUp => exact .inr (.inl ⟨_, rfl⟩)
  | rightGaveUp => exact .inr (.inr ⟨_, rfl⟩)

theorem one_value {cx : Ctx} {vs : AState} {ts : List Tok} {x y : Num × AState × List Tok}
    (hx : Follows cx (.whole .comma) true vs ts (.ok x)) (hy : Follows cx (.whole .comma) true vs ts (.ok y)) : x = y := by
  rcases one_outcome hx hy with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  rfl

def tenMinusThreeMinusTwo : List Tok :=
  [.num ⟨10, by decide⟩, .minus, .num ⟨3, by decide⟩, .minus, .num ⟨2, by decide⟩]

theorem grouped_from_the_left {x : Num × AState × List Tok}
    (h : Follows {} (.whole .comma) true [] tenMinusThreeMinusTwo (.ok x)) : x.1.1 = 5 := by
  have five : Follows {} (.whole .comma) true [] tenMinusThreeMinusTwo (.ok (⟨5, by decide⟩, [], [])) :=
    (pCommaIn {} true [] tenMinusThreeMinusTwo).2
  rw [one_value h five]

end Leash.ShellArith
