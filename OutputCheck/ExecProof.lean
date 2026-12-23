import OutputCheck.AluProof

namespace OutputCheck

theorem shr_sound {n a s : Nat} {ok ofOk u : Bool} {c t : Fl} (h : FR ok ofOk c t) (ha : a < 2 ^ 64) :
    (shrVal n a s t u).1 = (shrVal n a s c false).1 ∧ (shrVal n a s c false).1 < 2 ^ 64 ∧
    FR (if s == 0 then ok else true) (if s == 0 then ofOk else s == 1) (shrVal n a s c false).2 (shrVal n a s t u).2 := by
  by_cases h0 : s = 0
  · subst h0
    exact ⟨rfl, ha, h⟩
  · have e : (s == 0) = false := by simp [h0]
    simp only [shrVal, ite_eq_right h0, e, Bool.false_eq_true, ite_false]
    refine ⟨by first | rfl | trivial, ?_, fun _ => ⟨rfl, rfl, rfl, fun h1 => ?_⟩⟩
    · rw [Nat.shiftRight_eq_div_pow]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
    · simp only [beq_iff_eq] at h1
      simp only [ite_eq_left h1]

theorem shl_sound {n a s : Nat} {ok ofOk u : Bool} {c t : Fl} (h : FR ok ofOk c t) (ha : a < 2 ^ 64) (hn : n ≤ 8) :
    (shlVal n a s t u).1 = (shlVal n a s c false).1 ∧ (shlVal n a s c false).1 < 2 ^ 64 ∧
    FR (if s == 0 then ok else true) (if s == 0 then ofOk else s == 1) (shlVal n a s c false).2 (shlVal n a s t u).2 := by
  by_cases h0 : s = 0
  · subst h0
    exact ⟨rfl, ha, h⟩
  · have e : (s == 0) = false := by simp [h0]
    simp only [shlVal, ite_eq_right h0, e, Bool.false_eq_true, ite_false]
    refine ⟨by first | rfl | trivial, and_mw_lt hn, fun _ => ⟨rfl, rfl, rfl, fun h1 => ?_⟩⟩
    simp only [beq_iff_eq] at h1
    simp only [ite_eq_left h1]

theorem shift_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {n k next : Nat} {dst : Op} {val : Nat → Nat × Fl} {val' : Nat → Nat × Fl}
    (hv : ∀ a, a < 2 ^ 64 → n ≤ 8 → (val' a).1 = (val a).1 ∧ (val a).1 < 2 ^ 64 ∧
      FR (if k == 0 then c.flOk else true) (if k == 0 then c.ofOk else k == 1) (val a).2 (val' a).2)
    (hc : cshift p c n dst k next val = some c2) :
    ∃ s2, (match getOp w p s n dst with
      | none => none
      | some a => if 8 * n ≤ k then none
        else putOp w p { s with rip := next, fl := (val' a).2 } n dst (val' a).1) = some s2 ∧ SR w p c2 s2 := by
  simp only [cshift] at hc
  split at hc
  · cases hc
  rename_i a ha
  obtain ⟨a', ha', hva⟩ := get_sound f h ha
  split at hc
  · cases hc
  rename_i hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.ble_eq, not_or, Decidable.not_not,
    Bool.not_eq_false] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  obtain ⟨a, t⟩ := a
  simp only at h2 hva hc
  subst h2
  have := vr_eq hva
  subst this
  obtain ⟨e1, e2, e3⟩ := hv a' hva.1 h3
  rw [ha']
  simp only [ite_eq_right h1]
  refine put_sound f ?_ (v := ((val a').1, 0)) ?_ hc
  · exact ⟨h.regs, e3, rfl, h.mem, h.heap, h.events, h.outcome⟩
  · rw [e1]; exact vr_num e2

theorem sub8 {w : World} {p : Prog} {m : Bool} {t r r' : Nat} (f : Facts w p) (h : VR w t r r')
    (hr : region p m t (r - 8) 8 = true) : VR w t (r - 8) (r' - 8) := by
  have l := region_low f hr
  obtain ⟨_, _, _, _, _, _, l⟩ := f
  obtain ⟨l1, l2, l3, l4, l5, _, _, _, _, _, _, _⟩ := l
  unfold VR move at *
  rcases tag_cases hr with e | e | e | e <;> subst e <;>
    simp only [base, base0, sp0, mmap0, strs0, region0, region1, region2, region3] at * <;> omega

theorem push_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {v : V} {v' : Nat} (hv : VR w v.2 v.1 v') (hc : cpush p c v = some c2) :
    ∃ s2, push w p s v' = some s2 ∧ SR w p c2 s2 := by
  have hrsp := h.regs .rsp
  have hr : region p c.mapped c.tags.rsp (c.regs.rsp - 8) 8 = true := by
    unfold cpush cstore at hc
    split at hc
    · rename_i hg
      simp only [Bool.and_eq_true] at hg
      exact (writable_of (s := s) f h.heap hg.2).1
    · cases hc
  have h8 := sub8 f hrsp hr
  refine store_sound f ?_ h8 hv hc
  refine ⟨?_, h.fl, h.rip, h.mem, h.heap, h.events, h.outcome⟩
  intro r
  have := h.regs r
  cases r <;> first | exact this | exact h8

theorem add8 {w : World} {p : Prog} {c : CSt} {s : St} (h : SR w p c s) :
    ∀ r, VR w (regsGet c.tags r) (regsGet { c.regs with rsp := (c.regs.rsp + 8) &&& m64 } r)
      (regsGet { s.regs with rsp := (s.regs.rsp + 8) &&& m64 } r) := by
  intro r
  have := h.regs r
  cases r <;> first
    | exact this
    | (simp only [regsGet] at this ⊢
       rw [and_m64, and_m64]
       unfold VR at *
       omega)

theorem mr_map {w : World} {p : Prog} {ws slots ws' : Mem} (f : Facts w p) (h : MR w p false ws slots ws') :
    MR w p true ws slots ws' := by
  constructor
  · intro t a hr hw h0
    by_cases ht : t = 2
    · subst ht
      obtain ⟨f1, f2, f3⟩ := h.fresh rfl a hr
      have hl := region_low f hr
      rw [region2] at hr
      obtain ⟨l1, l2, _, _, l5, l6, l7, l8, l9, _, _, _⟩ := f.l
      have := f.text; have := f.data; have := f.data2; have := f.data3
      have e1 : stackLo w + 0x10000 = w.sp := Nat.sub_add_cancel (by omega)
      have b1 : cbg p a = 0 := by
        simp only [cbg, within_iff]
        rw [ite_eq_right (by omega)]
      have b2 : bg w p (move w 2 a) = 0 := by
        simp only [base, base0, mmap0] at hl
        simp only [bg, within_iff]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [readByte, f1, f3, b1, b2]
    · apply h.bytes t a _ hw h0
      rcases tag_cases hr with e | e | e | e <;> subst e
      · exact hr
      · exact hr
      · exact absurd rfl ht
      · exact hr
  · intro t a hr h8 h0
    by_cases ht : t = 2
    · subst ht
      have := (h.fresh rfl a (region_part hr (by omega) (by omega))).2.1
      exact absurd this h0
    · apply h.words t a _ h8 h0
      rcases tag_cases hr with e | e | e | e <;> subst e
      · exact hr
      · exact hr
      · exact absurd rfl ht
      · exact hr
  · intro h; cases h

theorem after_regs {w : World} {p : Prog} {c : CSt} {s : St} (h : SR w p c s) {rcx r11 v v' t : Nat}
    (hn : rcx < 2 ^ 64) (h11 : r11 < 2 ^ 64) (hv : VR w t v v') :
    ∀ r, VR w (regsGet { c.tags with rcx := 4, r11 := 4, rax := t } r)
      (regsGet { c.regs with rcx := 0, r11 := 0, rax := v } r)
      (regsGet { s.regs with rcx := rcx, r11 := r11, rax := v' } r) := by
  intro r
  have := h.regs r
  cases r <;> first
    | exact this
    | exact hv
    | exact ⟨by simp only [regsGet]; omega, hn, Or.inl rfl⟩
    | exact ⟨by simp only [regsGet]; omega, h11, Or.inl rfl⟩

theorem and_m64_lt (x : Nat) : x &&& m64 < 2 ^ 64 := by rw [and_m64]; omega

theorem syscall_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s)
    {next : Nat} (hc : csyscall p c next = some c2) :
    ∃ s2, syscallStep w p s next = some s2 ∧ SR w p c2 s2 := by
  have num : ∀ r, regsGet c.tags r = 0 → regsGet s.regs r = regsGet c.regs r := by
    intro r hr
    have := h.regs r
    rw [hr] at this
    exact vr_eq this
  have lt : ∀ r, regsGet c.regs r < 2 ^ 64 := fun r => (h.regs r).1
  unfold csyscall at hc
  simp only at hc
  split at hc
  · cases hc
  rename_i h0
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at h0
  obtain ⟨⟨tax, tdi⟩, tdx⟩ := h0
  have eax := num .rax tax
  have edi := num .rdi tdi
  have edx := num .rdx tdx
  simp only [regsGet] at eax edi edx
  split at hc
  · rename_i h9
    simp only [beq_iff_eq] at h9
    split at hc
    case isFalse => cases hc
    rename_i hg
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨tsi, t10⟩, t8⟩, t9⟩, vdi⟩, vdx⟩, v10⟩, vsi⟩, hmp⟩, v9⟩ := hg
    have esi := num .rsi tsi
    have e10 := num .r10 t10
    have e8 := num .r8 t8
    have e9 := num .r9 t9
    simp only [regsGet] at esi e10 e8 e9
    cases hc
    have hl := f.l.mmap_high
    have hm : w.reply c.events (.mmap 0 0x1000000 3 0x22 c.regs.r8 c.regs.r9) &&& m64 = w.mmap := by
      rw [f.l.mmap_reply _ _ _ v9, and_m64]
      exact Nat.mod_eq_of_lt (by omega)
    have e : syscallStep w p s next = some { s with
        regs := { s.regs with rcx := w.rcx c.events &&& m64, r11 := w.r11 c.events &&& m64, rax := w.mmap }, rip := next,
        events := c.events ++ [.mmap 0 0x1000000 3 0x22 c.regs.r8 c.regs.r9],
        heap := (w.mmap, 0x1000000) :: s.heap } := by
      simp [syscallStep, h.events, eax, edi, edx, esi, e10, e8, e9, h9, vdi, vdx, v10, vsi, hm]
    refine ⟨_, e, ?_, h.fl, rfl, ?_, ?_, rfl, h.outcome⟩
    · refine after_regs h (and_m64_lt _) (and_m64_lt _) ⟨by simp only [mmap0]; omega, by omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
      simp only [base, base0]
      rw [Nat.add_comm]
    · have hme := h.mem
      rw [hmp] at hme
      exact mr_map f hme
    · have := h.heap
      rw [hmp] at this
      simp only [this, Bool.false_eq_true, ite_false, ite_true]
  · rename_i h9
    simp only [beq_iff_eq] at h9
    split at hc
    · rename_i h1
      simp only [beq_iff_eq] at h1
      split at hc
      case isFalse => cases hc
      rename_i vdi
      simp only [beq_iff_eq] at vdi
      split at hc
      · cases hc
      rename_i v hv
      have hb := buffer_sound f h (a := (c.regs.rsi, c.tags.rsi)) (h.regs .rsi) hv
      simp only [regsGet] at hb
      cases hc
      have ld : c.regs.rdx < 2 ^ 64 := lt .rdx
      have hm : w.reply c.events (.write 1 v c.regs.rdx) &&& m64 = c.regs.rdx := by
        rw [f.l.write_reply, and_m64]
        exact Nat.mod_eq_of_lt ld
      have e : syscallStep w p s next = some { s with
          regs := { s.regs with rcx := w.rcx c.events &&& m64, r11 := w.r11 c.events &&& m64, rax := c.regs.rdx }, rip := next,
          events := c.events ++ [.write 1 v c.regs.rdx] } := by
        simp [syscallStep, h.events, eax, edi, edx, h1, vdi, hb, hm]
      exact ⟨_, e, after_regs h (and_m64_lt _) (and_m64_lt _) (vr_num ld), h.fl, rfl, h.mem, h.heap, rfl, h.outcome⟩
    · rename_i h1
      simp only [beq_iff_eq] at h1
      split at hc
      · rename_i h72
        simp only [beq_iff_eq] at h72
        split at hc
        case isFalse => cases hc
        rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hg
        obtain ⟨⟨tsi, vsi⟩, vdi⟩ := hg
        have esi := num .rsi tsi
        simp only [regsGet] at esi
        cases hc
        have e : syscallStep w p s next = some { s with
            regs := { s.regs with rcx := w.rcx c.events &&& m64, r11 := w.r11 c.events &&& m64, rax := 0 }, rip := next,
            events := c.events ++ [.fcntl c.regs.rdi 1 c.regs.rdx] } := by
          simp [syscallStep, h.events, eax, edi, edx, esi, h72, vsi, f.l.fcntl_reply _ _ _ vdi]
        exact ⟨_, e, after_regs h (and_m64_lt _) (and_m64_lt _) (vr_num (by omega)), h.fl, rfl, h.mem, h.heap, rfl, h.outcome⟩
      · split at hc
        · rename_i h60
          simp only [beq_iff_eq] at h60
          cases hc
          have e : syscallStep w p s next = some { s with
              events := c.events ++ [.exit (c.regs.rdi &&& 0xff)], outcome := some (c.regs.rdi &&& 0xff) } := by
            simp [syscallStep, h.events, eax, edi, h60]
          exact ⟨_, e, h.regs, h.fl, h.rip, h.mem, h.heap, rfl, rfl⟩
        · cases hc

theorem same_reg {a b : Op} (h : sameReg a b = true) : ∃ r, a = .reg r ∧ b = .reg r := by
  cases a <;> cases b <;> simp only [sameReg] at h <;> try cases h
  rename_i x y
  refine ⟨x, rfl, ?_⟩
  cases x <;> cases y <;> first | rfl | (simp [Reg.idx] at h)

theorem rip_sr {w : World} {p : Prog} {c : CSt} {s : St} (h : SR w p c s) (n : Nat) :
    SR w p { c with rip := n } { s with rip := n } := ⟨h.regs, h.fl, rfl, h.mem, h.heap, h.events, h.outcome⟩

theorem fl_sr {w : World} {p : Prog} {c : CSt} {s : St} (h : SR w p c s) (n : Nat) {ok ofOk : Bool} {x y : Fl}
    (hf : FR ok ofOk x y) :
    SR w p { c with rip := n, fl := x, flOk := ok, ofOk := ofOk } { s with rip := n, fl := y } :=
  ⟨h.regs, hf, rfl, h.mem, h.heap, h.events, h.outcome⟩

theorem exec_sound {w : World} {p : Prog} {c c2 : CSt} {s : St} (f : Facts w p) (h : SR w p c s) {i : Ins}
    {next : Nat} (hn : next < 2 ^ 64) (hc : cexec p c i next = some c2) :
    ∃ s2, exec w p s i next = some s2 ∧ SR w p c2 s2 := by
  cases i with
  | mov n dst src =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i v hv
    obtain ⟨v', e, hvr⟩ := get_sound f h hv
    simp only [exec, e]
    exact put_sound f (rip_sr h next) hvr hc
  | movzx n dst src =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i v hv
    obtain ⟨v', e, hvr⟩ := get_sound f h hv
    simp only [exec, e]
    split at hc
    · exact put_sound f (rip_sr h next) hvr hc
    · cases hc
  | lea dst m =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i a ha
    exact ⟨_, rfl, setReg_sound (rip_sr h next) (addr_sound h ha) hc⟩
  | alu op n dst src =>
    simp only [cexec] at hc
    split at hc
    · rename_i hg
      simp only [Bool.and_eq_true, Nat.ble_eq] at hg
      obtain ⟨⟨hx, hs⟩, h4⟩ := hg
      obtain ⟨r, e1, e2⟩ := same_reg hs
      subst e1; subst e2
      cases op <;> try cases hx
      simp only [exec, getOp, alu, Nat.xor_self]
      refine put_sound f ?_ (v := (0, 0)) (vr_num (by omega)) hc
      apply fl_sr h
      have : flagsLogic n 0 = ⟨false, true, false, false⟩ := by
        have : Nat.ble (mh n) 0 = false := by
          rw [← Bool.not_eq_true, Nat.ble_eq]
          have : 0 < mh n := by
            unfold mh
            split <;> first | omega | exact Nat.two_pow_pos _
          omega
        simp [flagsLogic, this]
      rw [this]
      exact fr_same _ _ _
    · split at hc
      · rename_i a b ha hb
        obtain ⟨a', ea, hva⟩ := get_sound f h ha
        obtain ⟨b', eb, hvb⟩ := get_sound f h hb
        split at hc
        · cases hc
        rename_i t ok ht
        obtain ⟨v1, v2⟩ := alu_sound f hva hvb ht
        have hf : FR ok ok (alu op n a.1 b.1).2 (alu op n a' b').2 := by
          intro hok
          rw [v2 hok]
          exact ⟨rfl, rfl, rfl, fun _ => rfl⟩
        simp only [exec, ea, eb]
        split at hc
        · rename_i hcm
          cases op <;> try cases hcm
          cases hc
          exact ⟨_, rfl, fl_sr h next hf⟩
        · rename_i hcm
          simp only [Bool.not_eq_true] at hcm
          have := put_sound f (fl_sr h next hf) (v := ((alu op n a.1 b.1).1, t)) (v1 hcm) hc
          cases op <;> first | exact this | cases hcm
      · cases hc
  | test n dst src =>
    simp only [cexec] at hc
    split at hc
    · rename_i a b ha hb
      obtain ⟨a', ea, hva⟩ := get_sound f h ha
      obtain ⟨b', eb, hvb⟩ := get_sound f h hb
      split at hc
      · rename_i ht
        cases hc
        simp only [exec, ea, eb]
        refine ⟨_, rfl, fl_sr h next ?_⟩
        rw [test_sound f hva hvb ht]
        exact fr_same _ _ _
      · cases hc
    · cases hc
  | shr n dst k => exact shift_sound f h (fun a ha _ => shr_sound h.fl ha) hc
  | shl n dst k => exact shift_sound f h (fun a ha hn => shl_sound h.fl ha hn) hc
  | inc n dst =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i a ha
    obtain ⟨a', ea, hva⟩ := get_sound f h ha
    split at hc
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hg
      obtain ⟨h0, h8⟩ := hg
      rw [h0] at hva
      have := vr_eq hva
      subst this
      simp only [exec, ea]
      refine put_sound f (fl_sr h next ?_) (v := ((a.1 + 1) &&& mw n, 0)) (vr_num (and_mw_lt h8)) hc
      intro hok
      exact ⟨(h.fl hok).1, rfl, rfl, fun _ => rfl⟩
    · cases hc
  | dec n dst =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i a ha
    obtain ⟨a', ea, hva⟩ := get_sound f h ha
    split at hc
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hg
      obtain ⟨h0, h8⟩ := hg
      rw [h0] at hva
      have := vr_eq hva
      subst this
      simp only [exec, ea]
      refine put_sound f (fl_sr h next ?_) (v := ((a.1 + mw n) &&& mw n, 0)) (vr_num (and_mw_lt h8)) hc
      intro hok
      exact ⟨(h.fl hok).1, rfl, rfl, fun _ => rfl⟩
    · cases hc
  | hint => cases hc; exact ⟨_, rfl, rip_sr h next⟩
  | jcc cc target =>
    simp only [cexec] at hc
    split at hc
    · rename_i hk
      cases hc
      simp only [exec, cond_sound h.fl hk]
      exact ⟨_, rfl, rip_sr h _⟩
    · cases hc
  | jmp target => cases hc; exact ⟨_, rfl, rip_sr h _⟩
  | call target =>
    exact push_sound f (rip_sr h target) (v := (next, 0)) (vr_num hn) hc
  | callReg r =>
    simp only [cexec] at hc
    split at hc
    · rename_i h0
      simp only [beq_iff_eq] at h0
      have := h.regs r
      rw [h0] at this
      simp only [exec, vr_eq this]
      exact push_sound f (rip_sr h _) (v := (next, 0)) (vr_num hn) hc
    · cases hc
  | ret =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i v hv
    obtain ⟨v', e, hvr⟩ := load_sound f h (a := (c.regs.rsp, c.tags.rsp)) (h.regs .rsp) hv
    simp only [regsGet] at e
    split at hc
    · rename_i h0
      simp only [beq_iff_eq] at h0
      rw [h0] at hvr
      have := vr_eq hvr
      subst this
      cases hc
      simp only [exec, e]
      exact ⟨_, rfl, add8 h, h.fl, rfl, h.mem, h.heap, h.events, h.outcome⟩
    · cases hc
  | push src =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i v hv
    obtain ⟨v', e, hvr⟩ := get_sound f h hv
    simp only [exec, e]
    exact push_sound f (rip_sr h next) hvr hc
  | pop dst =>
    simp only [cexec] at hc
    split at hc
    · cases hc
    rename_i v hv
    obtain ⟨v', e, hvr⟩ := load_sound f h (a := (c.regs.rsp, c.tags.rsp)) (h.regs .rsp) hv
    simp only [regsGet] at e
    simp only [exec, e]
    refine put_sound f ?_ hvr hc
    exact ⟨add8 h, h.fl, rfl, h.mem, h.heap, h.events, h.outcome⟩
  | syscall => exact syscall_sound f h hc
  | xchg32 a b =>
    simp only [cexec] at hc
    split at hc
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      cases hc
      have va := h.regs a
      have vb := h.regs b
      rw [hg.1] at va
      rw [hg.2] at vb
      simp only [exec, vr_eq va, vr_eq vb]
      refine ⟨_, rfl, ?_, h.fl, rfl, h.mem, h.heap, h.events, h.outcome⟩
      intro r
      simp only [setRegW, get_set, merge]
      by_cases e1 : r = b
      · simp only [ite_eq_left e1]
        rw [e1, hg.2]
        exact vr_num (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))
      · simp only [ite_eq_right e1]
        by_cases e2 : r = a
        · simp only [ite_eq_left e2]
          rw [e2, hg.1]
          exact vr_num (Nat.lt_of_le_of_lt Nat.and_le_right (by omega))
        · simp only [ite_eq_right e2]
          exact h.regs r
    · cases hc
  | setcc cc dst =>
    simp only [cexec] at hc
    split at hc
    · rename_i hk
      simp only [exec, cond_sound h.fl hk]
      refine put_sound f (rip_sr h next) (v := (if cond c.fl cc then 1 else 0, 0)) ?_ hc
      refine vr_num ?_
      split <;> omega
    · cases hc

end OutputCheck
