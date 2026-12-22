import Martel.Semantics.Preserve.Clobbers

namespace Martel.Semantics

open Martel.Ir

variable {pl : Placement} {ct : Certificate pl}

theorem flow {f : FnId} {cert : Array Owners} {own : Nat → Owners} {pc : Nat} (good : Certified pl f cert own)
    (h : pc < (pl.program.func f).insts.size) (clean : Clean (own pc)) :
    Clean (ownersBeforeWrite (pl.ctx f) (pl.program.func f).insts[pc]
        (ownersBeforeControl (pl.ctx f) cert (pl.program.func f).insts[pc] (own (pc + 1)))) ∧
      Grows (ownersBeforeWrite (pl.ctx f) (pl.program.func f).insts[pc]
        (ownersBeforeControl (pl.ctx f) cert (pl.program.func f).insts[pc] (own (pc + 1)))) (own pc) ∧
      ∀ v ∈ instReads (pl.program.func f).callArgs (pl.program.func f).insts[pc], Owns (pl.cells f) (own pc) v := by
  have e := good.before pc h
  rw [ownersBefore, foldUsesRw_eq] at e
  rw [e] at clean ⊢
  exact foldClaim_clean (positive good.located) _ clean

theorem finish_agrees {f : FnId} {pc : Nat} {vr : Virtual} {lr : Located} {o : Owners} (junk : Junk)
    (h : pc < (pl.program.func f).insts.size) (now : Regs pl ct f pc vr lr)
    (quiet : (pl.program.func f).insts[pc].defV.isSome = false)
    (grows : Grows o (ownersBeforeControl (pl.ctx f) (ct.cert f) (pl.program.func f).insts[pc] (ct.own f (pc + 1)))) :
    Agrees pl f o vr (pl.clobber junk f (pl.program.func f).insts[pc] lr) := by
  have good := ct.good f now.inRange
  obtain ⟨clean, grow, _⟩ := flow good h now.clean
  obtain ⟨e, calls, shifts⟩ := released_free clean
  rw [e, quiet] at grow calls shifts
  simp only [Bool.false_eq_true, ite_false] at grow calls shifts
  intro w x own hx
  have own := own.grow grows
  rw [clobber_read junk ct.keeps good.located calls shifts own]
  exact now.agrees w x (own.grow grow) hx

theorem write_defined {f : FnId} {vr vr' : Virtual} {d : VReg} {value : Option Val} (narrow : (pl.program.func f).nVRegs < 4294967296)
    (width : vr.size = (pl.program.func f).nVRegs) (hw : Virtual.write (pl.program.func f) vr d value = .ok vr') : d.isSome = true := by
  unfold Virtual.write at hw
  split at hw
  · rename_i lt
    simp only [VReg.isSome, bne_iff_ne]
    intro e
    rw [VReg.idx, e, width] at lt
    have : (4294967295 : UInt32).toNat = 4294967295 := rfl
    omega
  · cases hw

theorem after_regs (junk : Junk) {f : FnId} {pc : Nat} {vr : Virtual} {lr : Located} (h : pc < (pl.program.func f).insts.size)
    (next : falls (pl.program.func f).insts[pc] = true) (now : Regs pl ct f pc vr lr)
    (quiet : (pl.program.func f).insts[pc].defV.isSome = false) :
    Regs pl ct f (pc + 1) vr (pl.clobber junk f (pl.program.func f).insts[pc] lr) := by
  obtain ⟨clean, _, _⟩ := flow (ct.good f now.inRange) h now.clean
  have e := (released_free clean).1
  rw [quiet] at e
  simp only [Bool.false_eq_true, ite_false] at e
  rw [e] at clean
  obtain ⟨clean, grows⟩ := control_falls next clean
  exact ⟨now.inRange, clean, finish_agrees junk h now quiet grows, clobber_kept junk now.kept⟩

theorem write_regs (junk other : Junk) {f : FnId} {pc : Nat} {vr vr' : Virtual} {lr : Located} {value : Option Val}
    (h : pc < (pl.program.func f).insts.size) (next : falls (pl.program.func f).insts[pc] = true) (now : Regs pl ct f pc vr lr)
    (hw : Virtual.write (pl.program.func f) vr (pl.program.func f).insts[pc].defV value = .ok vr') :
    ∃ lr', pl.write other f (pl.clobber junk f (pl.program.func f).insts[pc] lr) (pl.program.func f).insts[pc].defV value = .ok lr' ∧
      Regs pl ct f (pc + 1) vr' lr' ∧ lr'.entry = lr.entry := by
  have good := ct.good f now.inRange
  obtain ⟨clean, grow, _⟩ := flow good h now.clean
  obtain ⟨e, calls, shifts⟩ := released_free clean
  rw [write_defined good.narrow now.kept.width hw, ite_eq_left rfl] at e
  rw [e] at grow calls shifts clean
  obtain ⟨clean, usable, was, other_cells⟩ := release_clean (positive good.located) clean
  obtain ⟨clean, grows⟩ := control_falls next clean
  have agrees : Agrees pl f _ vr (pl.clobber junk f (pl.program.func f).insts[pc] lr) := fun w x own hx => by
    rw [clobber_read junk ct.keeps good.located calls shifts own]
    exact now.agrees w x (own.grow grow) hx
  obtain ⟨lr', hl, agrees', kept', entry⟩ := write_agrees (o := ownersBeforeControl (pl.ctx f) (ct.cert f) (pl.program.func f).insts[pc] (ct.own f (pc + 1)))
    other good.located usable hw agrees (clobber_kept junk now.kept) (by
    intro w ne own
    have apart : ∀ c ∈ codeCells (codeOf (pl.cells f) w), c ∉ codeCells (codeOf (pl.cells f) (pl.program.func f).insts[pc].defV) := by
      intro c hc hd
      have := own.held c hc
      have := was c hd
      omega
    exact ⟨⟨own.usable, fun c hc => (other_cells c (apart c hc)).trans (own.held c hc)⟩, apart⟩)
  exact ⟨lr', hl, ⟨now.inRange, clean, agrees'.grow grows, kept'⟩, entry.trans (clobber_entry ..)⟩

theorem bind_agrees {f : FnId} {o : Owners} (junk : Junk) (args : Array Word) (located : (pl.alloc f).locs.size = (pl.program.func f).nVRegs) :
    ∀ (ps : List (VReg × Ty)) (i : Nat) {vr vr' : Virtual} {lr : Located}, (∀ v ∈ ps.map (·.1), Owns (pl.cells f) o v) →
      bindParams (Virtual.write (pl.program.func f)) args ps i vr = .ok vr' → Agrees pl f o vr lr → Kept pl f vr lr →
      ∃ lr', bindParams (pl.write junk f) args ps i lr = .ok lr' ∧ Agrees pl f o vr' lr' ∧ Kept pl f vr' lr' ∧ lr'.entry = lr.entry
  | [], _, _, _, lr, _, hv, agrees, kept => by
    cases hv
    exact ⟨lr, rfl, agrees, kept, rfl⟩
  | (v, _) :: ps, i, vr, vr', lr, owned, hv, agrees, kept => by
    rw [bindParams] at hv
    have own := owned v (List.mem_cons_self ..)
    cases hw : Virtual.write (pl.program.func f) vr v (args[i]?.map .word) with
    | error e => rw [hw] at hv; cases hv
    | ok vr1 =>
      rw [hw] at hv
      obtain ⟨lr1, hl, agrees1, kept1, entry1⟩ := write_agrees junk located own.usable hw agrees kept (by
        intro w ne ownw
        refine ⟨ownw, fun c hc hd => ne ?_⟩
        have := ownw.held c hc
        have := own.held c hd
        omega)
      obtain ⟨lr', hl', agrees', kept', entry'⟩ := bind_agrees junk args located ps (i + 1)
        (fun w hw => owned w (List.mem_cons_of_mem _ hw)) hv agrees1 kept1
      refine ⟨lr', ?_, agrees', kept', entry'.trans entry1⟩
      rw [bindParams, hl]
      exact hl'

theorem enter_regs (junk : Junk) {callee : FnId} (args : Array Word) (gpr : Vector Word 16) {vr : Virtual}
    (h : callee.toNat < pl.program.funcs.size) (hv : Virtual.enter (pl.program.func callee) args = .ok vr) :
    ∃ lr, pl.enter junk callee args gpr = .ok lr ∧ Regs pl ct callee 0 vr lr ∧ lr.entry = gpr := by
  have good := ct.good callee h
  have entry := good.entry
  rw [paramsDisjoint_fold] at entry
  obtain ⟨clean, grows, owned⟩ := foldClaim_clean (positive good.located) _ entry
  let start : Located :=
    { gpr, vec := junk.vec, mask := junk.mask, slots := Array.ofFn (n := pl.slotCount callee) fun i => junk.slot i.val, entry := gpr }
  obtain ⟨lr, hl, agrees, kept, e⟩ := bind_agrees (lr := start) junk args good.located _ 0 owned hv
    (by
      intro v x _ hx
      unfold arrGetD arrReplicate at hx
      split at hx
      · rw [Array.getElem_replicate] at hx; cases hx
      · cases hx)
    ⟨Array.size_replicate, Array.size_ofFn, fun _ _ _ => rfl⟩
  exact ⟨lr, hl, ⟨h, clean, agrees.grow grows, kept⟩, e⟩

theorem call_falls {inst : Inst} (h : isCall inst = true) : falls inst = true := by
  cases inst <;> first | rfl | cases h

theorem Suspended.retarget {e e' : Vector Word 16} {vs ls} (s : Suspended pl ct e vs ls)
    (h : ∀ r ∈ calleeSavedGprs, vget e' r = vget e r) : Suspended pl ct e' vs ls := by
  cases s with
  | nil => exact .nil
  | cons lt call regs link rest => exact .cons lt call regs (fun r hr => (h r hr).trans (link r hr)) rest

theorem enterFrame_follows (c : Choice) (m : Memory) (callee : FnId) (top : Nat) {vs ls} (args : Array Word) (gpr : Vector Word 16)
    (sus : Suspended pl ct gpr vs ls) :
    Follows pl ct (enterFrame pl.program c m callee top vs (Virtual.enter (pl.program.func callee) args))
      (enterFrame pl.program c m callee top ls (pl.enter c.junk callee args gpr)) := by
  unfold enterFrame
  split
  · rename_i h
    split
    · exact .halt
    · dsimp only
      split
      · cases hv : Virtual.enter (pl.program.func callee) args with
        | error e => exact .stuck
        | ok vr =>
          obtain ⟨lr, hl, regs, he⟩ := enter_regs (ct := ct) c.junk args gpr h hv
          rw [hl]
          exact .next (.mk regs (he ▸ sus))
      · exact .impossible
  · exact .halt

theorem call_follows (c : Choice) (m : Memory) {f : FnId} {pc base top : Nat} {vr lr vs ls} (callee : FnId) (args : Array Word)
    (h : pc < (pl.program.func f).insts.size) (call : isCall (pl.program.func f).insts[pc] = true)
    (now : Regs pl ct f pc vr lr) (sus : Suspended pl ct lr.entry vs ls) :
    Follows pl ct
      (enterFrame pl.program c m callee base (⟨f, pc, base, top, vr⟩ :: vs) ((virtualFiles pl.program).call c.junk f vr callee args))
      (enterFrame pl.program c m callee base (⟨f, pc, base, top, lr⟩ :: ls) ((locatedFiles pl).call c.junk f lr callee args)) := by
  refine enterFrame_follows c m callee base args _ (.cons h call now ?_ sus)
  simp [calleeSavedGprs, copyRegs, vget, vset]

theorem tail_follows (c : Choice) (m : Memory) {f : FnId} {pc top : Nat} {vr lr vs ls} (callee : FnId) (args : Array Word)
    (now : Regs pl ct f pc vr lr) (sus : Suspended pl ct lr.entry vs ls) :
    Follows pl ct
      (enterFrame pl.program c m callee top vs ((virtualFiles pl.program).tail c.junk f vr callee args))
      (enterFrame pl.program c m callee top ls ((locatedFiles pl).tail c.junk f lr callee args)) :=
  enterFrame_follows c m callee top args _ (sus.retarget (leaveRegs_callee now.kept _))

theorem leave_follows (c : Choice) (m : Memory) {f : FnId} {pc : Nat} {vr lr vs ls} (value : Option Word)
    (now : Regs pl ct f pc vr lr) (sus : Suspended pl ct lr.entry vs ls) :
    Follows pl ct (leaveFrame pl.program (virtualFiles pl.program) c m f vr value vs)
      (leaveFrame pl.program (locatedFiles pl) c m f lr value ls) := by
  cases sus with
  | nil => exact .halt
  | @cons _ g pc base top sv sl vs ls h call regs link rest =>
    have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
    have same : (pl.program.func g).insts[pc].dstV = (pl.program.func g).insts[pc].defV := by
      revert call
      cases (pl.program.func g).insts[pc] <;> simp [isCall, Inst.defV]
    unfold leaveFrame
    dsimp only
    rw [inst, same, back_eq c.junk now.kept link]
    split
    · generalize hw : (virtualFiles pl.program).write _ _ _ _ _ = ev
      cases ev with
      | error e => exact .stuck
      | ok vr' =>
        obtain ⟨lr', hl, regs', he⟩ := write_regs { c.junk with gpr := vset c.junk.gpr 5 (vget sl.gpr 5) } c.junk h (call_falls call) regs hw
        have hl : (locatedFiles pl).write _ _ _ _ _ = _ := hl
        rw [hl]
        exact .next (.mk regs' (he ▸ rest))
    · rename_i no
      exact .next (.mk (after_regs _ h (call_falls call) regs (by simpa using no)) (by rw [clobber_entry]; exact rest))

end Martel.Semantics
