import Martel.Semantics.Calls.Sites

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

theorem isCtor_iff {rc : Option RtStubs} {target : FnId} {len : UInt8} :
    (len == 1 && match rc with | some stubs => stubs.allocCtor == target | none => false) = true → ∃ stubs, rc = some stubs ∧ stubs.allocCtor = target ∧ len = 1 := by
  intro h
  rw [Bool.and_eq_true] at h
  cases rc with
  | none => exact absurd h.2 (by simp)
  | some stubs => exact ⟨stubs, rfl, eq_of_beq h.2, eq_of_beq h.1⟩

theorem unpack_same {rc : Option RtStubs} {target : FnId} {len : UInt8} {xs : Array Word} (size : xs.size = len.toNat)
    (h : (len == 1 && match rc with | some stubs => stubs.allocCtor == target | none => false) = false) : unpackCtorArgs rc target xs = xs := by
  cases rc with
  | none => rfl
  | some stubs =>
    unfold unpackCtorArgs
    dsimp only at h ⊢
    rw [ite_eq_right]
    intro both
    rw [Bool.and_eq_true] at both
    have one : len = 1 := UInt8.toNat_inj.mp (size.symm.trans (eq_of_beq both.1))
    have same : target = stubs.allocCtor := eq_of_beq both.2
    subst one
    subst same
    simp at h

theorem middle_byte (x : Word) : ((x &&& (0xffffffff : UInt64)) >>> (8 : UInt64)) &&& (0xff : UInt64) = (x >>> (8 : UInt64)) &&& (0xff : UInt64) := by
  apply UInt64.toNat_inj.mp
  have e1 : (0xffffffff : Nat) = 2 ^ 32 - 1 := by decide
  have e2 : (0xff : Nat) = 2 ^ 8 - 1 := by decide
  simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.reduceToNat]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from e1, show (255 : Nat) = 2 ^ 8 - 1 from e2, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  simp only [Nat.reduceMod, Nat.reducePow]
  omega

theorem ctor_runs {stubs : RtStubs} (helpers : code.helpers = martelHelpers (some stubs)) (hf : stubs.allocCtor.toNat < pl.program.funcs.size) {u : Mach} (place : u.place = ⟨.ctor, 0⟩) {full : Prop} :
    Does pl.program code words l u full fun t => t.place = ⟨.entry stubs.allocCtor, 0⟩ ∧ t.memory = u.memory ∧ t.vec = u.vec ∧ t.mask = u.mask ∧
      t.reg 7 = u.reg 7 &&& 0xff ∧ t.reg 6 = (u.reg 7 >>> 8) &&& 0xff ∧ t.reg 2 = (u.reg 7 &&& 0xffffffff) >>> 16 ∧ ∀ y, y ≠ 7 → y ≠ 6 → y ≠ 2 → t.reg y = u.reg y := by
  have up := Upcoming.start (l := l) (code := code) place
  have ops : code.ops l.main .ctor = ctorOps stubs := by show code.helpers.ctor = _; rw [helpers]; rfl
  rw [ops] at up
  unfold ctorOps at up
  have set2 {s : Mach} {d : UInt8} {op : Op} {rest : List Op} {w : Word} (hd : d.toNat < 16) (up : Upcoming code l s (op :: rest)) (e : s.exec pl.program words op = .next (s.on.setReg d w)) :
      Does pl.program code words l s full fun t => Upcoming code l t rest ∧ Moved s t ∧ ∀ y, t.reg y = if d = y then w else s.reg y :=
    .one up e (.pure ⟨up.next rfl, ⟨rfl, rfl, rfl, rfl⟩, fun y => reg_setReg _ _ _ _ hd⟩)
  refine (set2 (w := u.reg 7 &&& 0xffffffff) (by decide) up rfl).bind fun t1 ⟨up1, m1, r1⟩ => ?_
  refine (set2 (w := t1.reg 2 >>> 16) (by decide) up1 rfl).bind fun t2 ⟨up2, m2, r2⟩ => ?_
  refine (set2 (w := t2.reg 7 &&& 0xffffffff) (by decide) up2 rfl).bind fun t3 ⟨up3, m3, r3⟩ => ?_
  refine (set2 (w := t3.reg 6 >>> 8) (by decide) up3 rfl).bind fun t4 ⟨up4, m4, r4⟩ => ?_
  refine (set2 (w := t4.reg 6 &&& 0xff) (by decide) up4 rfl).bind fun t5 ⟨up5, m5, r5⟩ => ?_
  refine (set2 (w := t5.reg 7 &&& 0xff) (by decide) up5 rfl).bind fun t6 ⟨up6, m6, r6⟩ => ?_
  have m := ((((m1.trans m2).trans m3).trans m4).trans m5).trans m6
  have block : t6.on.place.block = .ctor := by show t6.place.block = _; rw [m.block, place]
  have next : t6.exec pl.program words (.jump stubs.allocCtor) = .next (t6.on.go (.entry stubs.allocCtor) 0) := by
    show (t6.on.leaving pl.program).enter pl.program _ = _
    unfold Mach.leaving Mach.enter
    rw [block]
    dsimp only
    rw [ite_eq_left hf]
  refine .one up6 next (.pure ⟨rfl, m.memory, m.vec, m.mask, ?_, ?_, ?_, fun y a b c => ?_⟩)
  · show t6.reg 7 = _
    simp [r6, r5, r4, r3, r2, r1]
  · show t6.reg 6 = _
    simp [r6, r5, r4, r3, r2, r1]
    exact middle_byte _
  · show t6.reg 2 = _
    simp [r6, r5, r4, r3, r2, r1]
  · show t6.reg y = _
    simp only [r6, r5, r4, r3, r2, r1, ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm b), ite_eq_right (Ne.symm c)]

theorem Chain.entry_congr {w : Memory} {vs e top low frames} {g g' : Vector Word 16} (h : Chain pl ct K code words l w vs e top g frames low) (same : ∀ r ∈ calleeSavedGprs, vget g' r = vget g r) :
    Chain pl ct K code words l w vs e top g' frames low := by
  cases h with
  | nil ret e8 => exact .nil ret e8
  | call h call plain regs link framed res ret gap quiet rest => exact .call h call plain regs (fun r hr => (same r hr).trans (link r hr)) framed res ret gap quiet rest
  | rc h rc regs link framed drop next backs back slow saves seven ret gap calm rest =>
    exact .rc h rc regs (fun r hr => (same r hr).trans (link r hr)) framed drop next backs back slow saves seven ret gap calm rest

section
variable {m : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem Returning.enters (set : Setting pl K code words l) {t u : Mach} {n : Nat} (r : Returning pl ct K code words l m g pc base top vr vs s t u frames low n) (place : u.place = ⟨.entry f, 0⟩)
    (calm : Calm K low f s.vec s.mask) {args : Array Word} (passed : Passed u (u.sp.toNat + 8) args.size fun i => arrGetD args i 0)
    (above : u.sp.toNat + 8 + 8 * (args.size - 6) ≤ u.memory.stackHigh) :
    Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f base (⟨g, pc, base, top, vr⟩ :: vs) args) u :=
  entry_enters set place rfl r.matched r.align r.floor r.base_ r.stack r.chain (by rw [r.vec, r.mask]; exact calm) r.lows r.highs passed above

theorem frameRoom_most (p : Program) (f : FnId) : outgoingBytes (mostArguments p) + 400 ≤ frameRoom p f := by unfold frameRoom; omega

theorem call_exec {t : Mach} {pc : Nat} (hf : f.toNat < pl.program.funcs.size) (block : t.place.block = .site g pc) :
    t.exec pl.program words (.call f) = t.on.push (words.word ⟨.site g pc, t.place.at_ + 1⟩) fun s => .next (s.go (.entry f) 0) := by
  have : (fun s : Mach => s.enter pl.program f) = fun s => .next (s.go (.entry f) 0) := by
    funext s
    unfold Mach.enter
    rw [ite_eq_left hf]
  show t.on.push _ (fun s => s.enter pl.program f) = _
  rw [this, block]

theorem direct_progress (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (place : s.place = ⟨.site g pc, 0⟩) {dst : VReg} {cls : RegClass} {start : UInt32} {len : UInt8} (is : (pl.program.func g).insts[pc] = .call dst cls f start len)
    (plain : isRcCall pl.program.rc (pl.program.func g).insts[pc] = false) :
    Progress (machine pl.program code words l) (meaning 8 pl.program l) (FairStack pl.program l) (Rel pl ct K code words l) ⟨m, ⟨⟨g, pc, base, top, vr⟩, vs⟩⟩ s := by
  have ev : eval pl.program m base (pl.program.func g).callArgs vr.read (pl.program.func g).insts[pc] =
      (readArgs vr.read (pl.program.func g).callArgs start.toNat len.toNat #[]).bind fun xs => .ok (.enter f (unpackCtorArgs pl.program.rc f xs)) := by
    rw [is] at plain ⊢
    show (readArgs _ _ _ _ _ >>= _) = _
    unfold rcCallArgs
    simp only [plain]
    rfl
  cases read : readArgs vr.read (pl.program.func g).callArgs start.toNat len.toNat #[] with
  | error why => exact undefined_progress (why := why) (means_error h (by rw [ev, read]; rfl))
  | ok xs =>
  rw [read] at ev
  have step (c : Choice) := means_enter (l := l) (top := top) (vs := vs) (c := c) h ev (not_full plain)
  by_cases hf : f.toNat < pl.program.funcs.size
  case neg => exact undefined_progress (why := .badFunction) ((step _).trans (by unfold enterAligned; rw [ite_eq_right hf]))
  have call : isCall (pl.program.func g).insts[pc] = true := by rw [is]; rfl
  obtain ⟨size, count, at_⟩ := here.arguments h (start := start) (len := len) (fun v mem => by rw [is]; exact mem) read
  have most : outgoingBytes (argumentsOf (pl.program.func g) start len).length ≤ outgoingBytes (mostArguments pl.program) := by
    rw [count]; exact outgoing_mono (most_arguments here.regs.inRange h (.inl ⟨_, _, _, _, is⟩))
  have inst : arrGetD (pl.program.func g).insts pc .fence = (pl.program.func g).insts[pc] := by simp [arrGetD, h]
  have site : code.site g pc = some (argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++
      [if (len == 1 && match pl.program.rc with | some stubs => stubs.allocCtor == f | none => false) then .callCtor else .call f] ++
      dropArguments len.toNat ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1, (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).2) := by
    rw [set.ours.site]
    have thunk := thunk_none plain
    unfold siteOps
    rw [inst]
    rw [is] at thunk ⊢
    dsimp only
    rw [thunk]
    rfl
  have ops : code.ops l.main (.site g pc) = argumentOps (pl.alloc g) (argumentsOf (pl.program.func g) start len) ++
      (if (len == 1 && match pl.program.rc with | some stubs => stubs.allocCtor == f | none => false) then .callCtor else .call f) ::
      (dropArguments (argumentsOf (pl.program.func g) start len).length ++ (resultOps (pl.program.func g) (pl.alloc g) pc (pl.program.func g).insts[pc].dstV).1) := by
    show ((code.site g pc).map (·.1)).getD [] = _
    rw [site, count]
    simp
  have up := Upcoming.start (l := l) (code := code) place
  rw [ops] at up
  have quiet : ∀ a, low = some a → K g := fun a ha => (here.calm a ha).1
  have calm : Calm K low f s.vec s.mask := fun a ha => ⟨((set.hush g (here.calm a ha).1).2 _ (Array.getElem_mem h)).2 f (by rw [is]; exact List.mem_cons_self), (here.calm a ha).2⟩
  have room := frameRoom_most pl.program f
  have start_ : s.place.block = .site g pc := by rw [place]
  cases ctor : (len == 1 && match pl.program.rc with | some stubs => stubs.allocCtor == f | none => false) with
  | false =>
    rw [ctor] at up site
    rw [unpack_same size ctor] at step
    refine (call_site set here h call plain (fun i => arrGetD xs i 0) (.refl s) rfl (fun _ _ => rfl) start_ at_ up rfl site quiet most (.entry f) fun t block _ => call_exec hf block).progress
      (fun short => by omega) (fun u ⟨pu, _⟩ same => ?_) step fun u ⟨pu, ⟨t, r⟩, passed, above⟩ => ?_
    · rw [← same, place] at pu; cases pu
    · rw [count, ← size] at passed above
      exact r.enters set pu calm passed above
  | true =>
    rw [ctor] at up site
    obtain ⟨stubs, rc, rfl, rfl⟩ := isCtor_iff ctor
    refine (call_site set here h call plain (fun i => arrGetD xs i 0) (.refl s) rfl (fun _ _ => rfl) start_ at_ up rfl site quiet most .ctor fun t block _ => by rw [← block]; rfl).progress
      (fun short => by omega) (fun u ⟨pu, _⟩ same => ?_) step fun u ⟨pu, ⟨t, r⟩, passed, _above⟩ => ?_
    · rw [← same, place] at pu; cases pu
    · have helpers := set.ours.helpers
      rw [rc] at helpers
      obtain ⟨t', go, pt, mem, vec, mask, r7, r6, r2, others⟩ := (ctor_runs (pl := pl) (words := words) (l := l) (full := False) helpers hf pu).goes'
      refine .after go ?_
      have unpacked : unpackCtorArgs pl.program.rc stubs.allocCtor xs = #[arrGetD xs 0 0 &&& 0xff, (arrGetD xs 0 0 >>> 8) &&& 0xff, (arrGetD xs 0 0 &&& 0xffffffff) >>> 16] := by
        unfold unpackCtorArgs
        rw [rc]
        dsimp only
        rw [ite_eq_left (by rw [size]; simp)]
      rw [unpacked]
      have first : u.reg 7 = arrGetD xs 0 0 := passed.regs 0 (by rw [count]; decide) (by decide)
      rw [first] at r7 r6 r2
      have sp : t'.sp = u.sp := others 4 (by decide) (by decide) (by decide)
      have callee : ∀ r ∈ calleeSavedGprs, vget t'.gpr r = vget u.gpr r := by
        intro r hr
        have lt := calleeSaved_lt hr
        have back : r.toUInt8.toNat = r := by simp; omega
        have ne : ∀ y : UInt8, y.toNat ∉ calleeSavedGprs → r.toUInt8 ≠ y := by rintro y no rfl; rw [back] at no; exact no hr
        have := others r.toUInt8 (ne 7 (by decide)) (ne 6 (by decide)) (ne 2 (by decide))
        unfold Mach.reg at this
        rwa [back] at this
      refine entry_enters (frames := pushed base (pl.program.stackSize g) frames) set pt (by rw [sp]) (mem ▸ r.matched) r.align (by rw [mem]; exact r.floor) (by rw [mem]; exact r.base_) (by rw [mem]; exact r.stack) (by rw [mem]; exact r.chain.entry_congr callee)
        (by rw [vec, mask, r.vec, r.mask]; exact calm) (by rw [mem]; exact r.lows) (by rw [mem]; exact r.highs) ⟨fun i hi six => ?_, fun i hi six => absurd hi (by simp only [List.size_toArray, List.length_cons, List.length_nil]; omega)⟩ (by rw [mem]; simp; omega)
      match i, hi with
      | 0, _ => exact r7
      | 1, _ => exact r6
      | 2, _ => exact r2
      | n + 3, hi => exact absurd hi (by simp)
end

end Martel.Semantics
