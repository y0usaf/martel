import Martel.Semantics.Calls.Counts

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}
variable {m m' : Memory} {g : FnId} {pc base top : Nat} {vr : Virtual} {vs : List (Frame Virtual)} {s : Mach} {lr : Located} {e : Nat} {frames : List (Nat × Nat)} {low : Low}

theorem Here.rax (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) {t : Mach} (regs : ∀ y, y ≠ 0 → t.reg y = s.reg y) (vec : t.vec = s.vec) (mask : t.mask = s.mask)
    (mem : t.memory = s.memory) : Here pl ct K code words l m g pc base top vr vs t { lr with gpr := t.gpr } e frames low := by
  have gprs : ∀ r, r < 16 → r ≠ 0 → vget t.gpr r = vget lr.gpr r := by
    intro r lt ne
    have back : r.toUInt8.toNat = r := by simp; omega
    have := regs r.toUInt8 (fun e => ne (by have := congrArg UInt8.toNat e; rw [back] at this; exact this))
    unfold Mach.reg at this
    rw [back, here.gpr] at this
    exact this
  have good := ct.good g here.regs.inRange
  refine ⟨⟨here.regs.inRange, here.regs.clean, fun v x own is => ?_, here.regs.kept.width, here.regs.kept.slots, fun r hr no => ?_⟩, rfl, vec.trans here.vec, mask.trans here.mask, ?_,
    mem ▸ here.matched, mem ▸ here.stack, mem ▸ here.chain, by rw [vec, mask]; exact here.calm, mem ▸ here.lows, mem ▸ here.highs⟩
  · rw [← here.regs.agrees v x own is]
    have place := place_of good.located own.usable
    generalize codeCells (codeOf (pl.cells g) v) = cs at place
    refine read_congr place (fun r lt mem => gprs r lt ?_) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    rintro rfl
    cases place with
    | gpr r cls loc home =>
      have zero : r = 0 := UInt8.toNat_inj.mp (List.mem_singleton.mp mem).symm
      subst zero
      revert home
      simp [Allocation.gprHome, gprCallerHomes, gprCallee6]
    | vec | mask | word => have := List.mem_singleton.mp mem; omega
    | wide => have := List.mem_range'_1.mp mem; omega
  · exact (gprs r (calleeSaved_lt hr) (by rintro rfl; revert hr; decide)).trans (here.regs.kept.saved r hr no)
  · rw [mem]
    exact here.framed.regs rfl rfl (gprs 4 (by decide) (by decide)) fun _ => gprs 5 (by decide) (by decide)

theorem rc_shape {stubs : RtStubs} {dst : VReg} {cls : RegClass} {target : FnId} {start : UInt32} {len : UInt8} (h : isRcCall (some stubs) (.call dst cls target start len) = true) :
    len = 1 ∧ rcThunkKind (some stubs) (.call dst cls target start len) = some (if target == stubs.dec then 1 else 0) ∧ (target = stubs.inc ∨ target = stubs.dec) := by
  unfold isRcCall at h
  split at h
  · rename_i t dst' cls' target' start' e1 e2
    cases e1
    cases e2
    refine ⟨rfl, ?_, ?_⟩
    · show (if _ then _ else _) = _
      rw [ite_eq_left h]
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      exact h.2.imp eq_of_beq eq_of_beq
  · cases h

theorem rc_step {stubs : RtStubs} (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) {dec : Bool} {r : UInt8} (v : Mach) {k : Nat} {op : Op}
    (at_ : (rcOps stubs dec r)[k]? = some op) (c : Choice) : (machine pl.program code words l).step c (v.go (.rc dec r) k) = (v.go (.rc dec r) k).exec pl.program words op := by
  rw [mach_step]
  have ops : code.ops l.main (.rc dec r) = rcOps stubs dec r := by
    show code.helpers.rc dec r = _
    rw [set.ours.helpers, rc]
    rfl
  show (match (code.ops l.main (.rc dec r))[k]? with | some op => _ | none => _) = _
  rw [ops, at_]

section
variable {stubs : RtStubs} {dec : Bool} {r : UInt8} {u : Mach} {x c w : Word}

theorem walk_null (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) (ux : u.reg r = x) :
    (machine pl.program code words l).Goes (u.go (.rc dec r) 0) (u.go (.rc dec r) (if x = 0 then 4 else 1)) := by
  refine .step (fun ch => (rc_step set rc u (op := .skipNull r 3) (by cases dec <;> rfl) ch).trans ?_) .refl
  show Reached.next (if u.reg r == 0 then u.go (.rc dec r) 4 else u.go (.rc dec r) 1) = _
  rw [ux]
  by_cases h : x = 0 <;> simp [h]

theorem walk_count (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) (ux : u.reg r = x) (four : u.memory.whole.load x 4 = some c) :
    (machine pl.program code words l).Goes (u.go (.rc dec r) 1) (u.go (.rc dec r) (if c = 0 then 4 else if dec = true ∧ c = 1 then 5 else 2)) := by
  refine .step (fun ch => (rc_step set rc u (op := .skipCount dec r 2 3) (by cases dec <;> rfl) ch).trans ?_) .refl
  show (match u.memory.whole.load (u.reg r) 4 with
    | some c => Reached.next (if c == 0 then u.go (.rc dec r) 4 else if dec && c == 1 then u.go (.rc dec r) 5 else u.go (.rc dec r) 2) | _ => _) = _
  rw [ux, four]
  dsimp only
  by_cases h : c = 0
  · simp [h]
  · by_cases k : c = 1 <;> cases dec <;> simp [h, k]

theorem walk_threads (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) (eight : u.memory.whole.load (flagOf pl.program stubs.mtBss) 8 = some w) :
    (machine pl.program code words l).Goes (u.go (.rc dec r) 2) (u.go (.rc dec r) (if w = 0 then 3 else 5)) := by
  refine .step (fun ch => (rc_step set rc u (op := .skipThreads stubs.mtBss 2) (by cases dec <;> rfl) ch).trans ?_) .refl
  show (match u.memory.whole.load (flagOf pl.program stubs.mtBss) 8 with
    | some w => Reached.next (if w != 0 then u.go (.rc dec r) 5 else u.go (.rc dec r) 3) | none => _) = _
  rw [eight]
  by_cases h : w = 0 <;> simp [h]

theorem recount_exec {w' : Memory} {n : Nat} {f : Word → Word} (ux : u.reg r = x) (four : u.memory.whole.load x 4 = some c) (put : u.memory.put x 4 (f c) = some w') :
    (u.go (.rc dec r) n).recount r f = .next (({ u with memory := w' } : Mach).go (.rc dec r) n) := by
  show orBadAddress ((u.memory.whole.load (u.reg r) 4).bind fun c => (u.memory.put (u.reg r) 4 (f c)).bind fun memory => some { u.go (.rc dec r) n with memory }) = _
  rw [ux, four]
  show orBadAddress ((u.memory.put x 4 (f c)).bind _) = _
  rw [put]
  rfl

theorem walk (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) (ux : u.reg r = x) (matched : Matches m u.memory)
    (counted : Counted pl.program stubs.mtBss dec m m' x) (even : x = 0 ∨ x &&& 1 = 0)
    (room : dec = false → x ≠ 0 → x &&& 1 = 0 → ∀ w, m.load (flagOf pl.program stubs.mtBss) 8 = some w → w ≠ 0 → m.load x 4 ≠ some 0xffffffff) :
    ∃ w' k, (machine pl.program code words l).Goes (u.go (.rc dec r) 0) (({ u with memory := w' } : Mach).go (.rc dec r) k) ∧ (rcOps stubs dec r)[k]? = some .ret ∧
      Matches m' w' ∧ Unmoved u.memory w' ∧ w'.frames = u.memory.frames ∧ w'.stackLow = u.memory.stackLow ∧ w'.stackHigh = u.memory.stackHigh := by
  have null := walk_null (dec := dec) set rc ux
  have ret4 : (rcOps stubs dec r)[4]? = some .ret := by cases dec <;> rfl
  cases counted with
  | skip same why =>
    subst same
    have zero : x = 0 := by
      rcases why with h | h
      · exact h
      · exact even.resolve_right h
    rw [ite_eq_left zero] at null
    exact ⟨u.memory, 4, null, ret4, matched, still _, rfl, rfl, rfl⟩
  | @free c same nz _ four cz =>
    subst same
    rw [ite_eq_right nz] at null
    have count := walk_count (dec := dec) set rc ux (matched.load_whole four)
    rw [ite_eq_left cz] at count
    exact ⟨u.memory, 4, null.trans count, ret4, matched, still _, rfl, rfl, rfl⟩
  | @plain c nz _ four cz one eight stored =>
    rw [ite_eq_right nz] at null
    have count := walk_count (dec := dec) set rc ux (matched.load_whole four)
    rw [ite_eq_right cz, ite_eq_right (fun h => one h.1 h.2)] at count
    have threads := walk_threads (r := r) (dec := dec) set rc (matched.load_whole eight)
    rw [ite_eq_left rfl] at threads
    obtain ⟨w', put, e', un⟩ := matched.store stored
    obtain ⟨a, b, c'⟩ := store_stack matched stored e'
    refine ⟨w', 4, null.trans (count.trans (threads.trans (.step (fun c => (rc_step set rc u (op := .count dec r) (by cases dec <;> rfl) c).trans ?_) .refl))), ret4, e', un, a, b, c'⟩
    exact recount_exec (n := 4) (f := fun c => if dec then c - 1 else c + 1) ux (matched.load_whole four) put
  | @locked c w old inc nz ev four cz eight wz loaded stored =>
    subst inc
    rw [ite_eq_right nz] at null
    have count := walk_count (dec := false) set rc ux (matched.load_whole four)
    rw [ite_eq_right cz, ite_eq_right (fun h => nomatch h.1)] at count
    have threads := walk_threads (r := r) (dec := false) set rc (matched.load_whole eight)
    rw [ite_eq_right wz] at threads
    have small : c ≠ 0xffffffff := by rintro rfl; exact room rfl nz ev w eight wz four
    obtain ⟨w', put, e', un⟩ := matched.count_locked loaded four small stored
    obtain ⟨a, b, c'⟩ := store_stack matched stored e'
    refine ⟨w', 6, null.trans (count.trans (threads.trans (.step (fun c => (rc_step set rc u (op := .countLocked r) rfl c).trans ?_) .refl))), rfl, e', un, a, b, c'⟩
    exact recount_exec (n := 6) (f := (· + 1)) ux (matched.load_whole four) put

theorem walk_slow (set : Setting pl K code words l) (rc : pl.program.rc = some stubs) (ux : u.reg r = x) (matched : Matches m u.memory) (slow : Slow pl.program stubs.mtBss m x) :
    (machine pl.program code words l).Goes (u.go (.rc true r) 0) (u.go (.rc true r) 5) := by
  obtain ⟨nz, c, w, four, cz, eight, why⟩ := slow
  have null := walk_null (dec := true) set rc ux
  rw [ite_eq_right nz] at null
  have count := walk_count (dec := true) set rc ux (matched.load_whole four)
  rw [ite_eq_right cz] at count
  by_cases one : c = 1
  · rw [ite_eq_left ⟨rfl, one⟩] at count
    exact null.trans count
  · rw [ite_eq_right (fun h => one h.2)] at count
    have threads := walk_threads (r := r) (dec := true) set rc (matched.load_whole eight)
    rw [ite_eq_right (why.resolve_right one)] at threads
    exact null.trans (count.trans threads)
end

theorem back_at_site (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    (rc : isRcCall pl.program.rc (pl.program.func g).insts[pc] = true) {t : Mach} {ops : List Op} (up : Upcoming code l t []) (block : t.place.block = .site g pc)
    (site : code.site g pc = some (ops, pc + 1)) (regs : ∀ y, t.reg y = s.reg y) (vec : t.vec = s.vec) (mask : t.mask = s.mask) (matched : Matches m' t.memory)
    (frames' : t.memory.frames = s.memory.frames) (lows : t.memory.stackLow = s.memory.stackLow) (highs : t.memory.stackHigh = s.memory.stackHigh)
    (moved : ∀ y, s.memory.InStack y → base ≤ y → ¬InFrames s.memory.frames y → t.memory.byte y = s.memory.byte y) :
    ∃ t', (machine pl.program code words l).GoesOn t t' ∧ Rel pl ct K code words l ⟨m', ⟨⟨g, pc + 1, base, top, vr⟩, vs⟩⟩ t' := by
  obtain ⟨_, noDst, call⟩ := rc_facts rc
  have sized := set.sized g here.regs.inRange
  have framed := here.framed
  have low_ := framed.low
  have high := framed.high
  have room := framed.room
  have data := sized.data
  have small := size_base (pl := pl) (f := g)
  have clear := clear_between sized here.stack (here.chain.above set.sized set.good)
  have gprs : ∀ r, r < 16 → vget t.gpr r = vget lr.gpr r := by
    intro r lt
    have back : r.toUInt8.toNat = r := by simp; omega
    have := regs r.toUInt8
    unfold Mach.reg at this
    rw [back, here.gpr] at this
    exact this
  have vecs : SameVecs lr.vec lr.mask t.vec t.mask := by rw [vec, mask, here.vec, here.mask]; exact .refl _ _
  let junk : Junk := ⟨t.gpr, t.vec, t.mask, fun _ => 0⟩
  have exact_ : pl.clobber junk g (pl.program.func g).insts[pc] lr = { lr with gpr := t.gpr, vec := t.vec, mask := t.mask } := clobber_exact _ _ _ _ (fun r lt _ => gprs r lt) fun _ => vecs
  have regs' := after_regs (ct := ct) junk h (call_falls call) here.regs (by rw [← call_same call]; exact noDst)
  refine arrive (ct := ct) (K := K) (words := words) (top := top) (vr := vr) (vs := vs) (low := low) (e := e) (frames := frames) up block site regs' ?_ (frames'.trans here.stack) ?_ ?_
    (lows.trans here.lows) (highs.trans here.highs)
  · rw [exact_]
    exact ⟨rfl, rfl, rfl, (framed.keep data lows highs fun y lo hi => moved y ⟨by omega, by omega⟩ (by omega) (clear y lo hi)).regs rfl rfl (gprs 4 (by decide)) fun _ => gprs 5 (by decide), matched⟩
  · rw [clobber_entry]
    refine here.chain.moved set here.lows here.highs lows highs (by omega) fun y iny le no => moved y iny (by omega) ?_
    rw [here.stack]
    rintro ⟨fr, mem, lo, hi⟩
    rcases mem_pushed mem with rfl | mem
    · dsimp only at lo hi; omega
    · exact no ⟨fr, mem, lo, hi⟩
  · rw [vec, mask]
    exact here.calm

structure Thunk (m : Memory) (g : FnId) (pc base : Nat) (s u : Mach) (words : ReturnWords) (k : Nat) : Prop where
  sp : u.sp.toNat + 8 = base
  floor : s.memory.stackLow ≤ u.sp.toNat
  regs : ∀ y, y ≠ 4 → u.reg y = s.reg y
  vec : u.vec = s.vec
  mask : u.mask = s.mask
  matched : Matches m u.memory
  holds : Holds u.memory u.sp.toNat (words.word ⟨.site g pc, k⟩)
  beyond : Beyond u.sp.toNat 8 s.memory u.memory

theorem thunk_push (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (at_ : Nat) (target : Spot) :
    (s.push (words.word ⟨.site g pc, at_⟩) (fun s => .next (s.go target 0)) = .halt (.exhausted .stack) ∧ base < l.memory.stackLow + 8) ∨
      ∃ u, s.push (words.word ⟨.site g pc, at_⟩) (fun s => .next (s.go target 0)) = .next (u.go target 0) ∧ Thunk m g pc base s u words at_ := by
  obtain ⟨sps, dead⟩ := here.dead set
  have room := here.framed.room
  have high := here.framed.high
  have lows := here.lows
  have cap := here.matched.right.high
  rcases push_runs (m := m) (s := s) (words.word ⟨.site g pc, at_⟩) (fun s => .next (s.go target 0)) here.matched (by omega) (fun y lt => dead y (by omega)) with
    ⟨stop, no⟩ | ⟨u, next, room', spu, regsu, vecu, masku, _, stored⟩
  · exact .inl ⟨stop, by omega⟩
  · have e : u.sp.toNat = s.sp.toNat - 8 := spu
    exact .inr ⟨u, next, by omega, by omega, regsu, vecu, masku, stored.matched, e ▸ stored.holds, e ▸ stored.beyond⟩

theorem thunk_back (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    {stubs : RtStubs} (some' : pl.program.rc = some stubs) (rc : isRcCall pl.program.rc (pl.program.func g).insts[pc] = true) {u : Mach} {at_ k : Nat} {dec : Bool} {r : UInt8} {ops : List Op}
    (site : code.site g pc = some (ops, pc + 1)) (drop : (code.ops l.main (.site g pc)).drop at_ = []) (back : words.place (words.word ⟨.site g pc, at_⟩) = some ⟨.site g pc, at_⟩)
    (th : Thunk m g pc base s u words at_) {w' : Memory} (ret : (rcOps stubs dec r)[k]? = some .ret) (matched : Matches m' w') (moved : Unmoved u.memory w')
    (frames' : w'.frames = u.memory.frames) (lows : w'.stackLow = u.memory.stackLow) (highs : w'.stackHigh = u.memory.stackHigh) :
    ∃ t', (machine pl.program code words l).GoesOn (({ u with memory := w' } : Mach).go (.rc dec r) k) t' ∧ Rel pl ct K code words l ⟨m', ⟨⟨g, pc + 1, base, top, vr⟩, vs⟩⟩ t' := by
  obtain ⟨sps, dead⟩ := here.dead set
  have room := here.framed.room
  have high := here.framed.high
  obtain ⟨low1, high1, frames1⟩ := same_stack here.matched th.matched
  have floor := th.floor
  have spu := th.sp
  have _cap := here.matched.right.high
  let v : Mach := ({ u with memory := w' } : Mach).go (.rc dec r) k
  have up : Upcoming code l v (.ret :: (rcOps stubs dec r).drop (k + 1)) := by
    unfold Upcoming
    show (code.helpers.rc dec r).drop k = _
    rw [set.ours.helpers, some']
    show (rcOps stubs dec r).drop k = _
    obtain ⟨lt, is⟩ := List.getElem?_eq_some_iff.mp ret
    rw [List.drop_eq_getElem_cons lt, is]
  have holds : Holds v.memory v.sp.toNat (words.word ⟨.site g pc, at_⟩) := by
    intro j jt
    rw [← th.holds j jt]
    exact moved _ ⟨by show u.memory.stackLow ≤ u.sp.toNat + j; omega, by show u.sp.toNat + j < u.memory.stackHigh; omega⟩ (by rw [frames1]; exact dead _ (by show u.sp.toNat + j < base; omega))
  obtain ⟨t, go, place, spt, regs, vec, mask, mem⟩ := ret_step (pl := pl) (to := ⟨.site g pc, at_⟩) up matched.right holds (by show w'.stackLow ≤ u.sp.toNat; omega) (by show u.sp.toNat + 8 ≤ w'.stackHigh; omega) back
  have mem : t.memory = w' := mem
  have spt : t.sp.toNat = u.sp.toNat + 8 := spt
  have same (y : UInt8) : t.reg y = s.reg y := by
    by_cases four : y = 4
    · subst four
      exact UInt64.toNat_inj.mp (show t.sp.toNat = s.sp.toNat by omega)
    · exact (regs y four).trans (th.regs y four)
  have bytes (y : Nat) (iny : s.memory.InStack y) (le : base ≤ y) (no : ¬InFrames s.memory.frames y) : t.memory.byte y = s.memory.byte y := by
    rw [mem]
    exact (moved y (by unfold Memory.InStack at *; omega) (by rw [frames1]; exact no)).trans (th.beyond y iny (by omega))
  obtain ⟨t', go', rel⟩ := back_at_site (t := t) (m' := m') set here h rc (by unfold Upcoming; rw [place]; exact drop) (by rw [place]) site same (vec.trans th.vec) (mask.trans th.mask) (mem ▸ matched)
    (by rw [mem]; exact frames'.trans frames1) (by rw [mem]; omega) (by rw [mem]; omega) bytes
  exact ⟨t', ⟨t, go, .step go'.choose_spec.1 go'.choose_spec.2⟩, rel⟩

theorem saved_order : ∀ i, ∀ h : i < 8, savedAroundRc.reverse[i]'h = savedAroundRc[7 - i]'(Nat.lt_succ_of_le (Nat.sub_le 7 i)) ∧
    savedAroundRc[7 - i]'(Nat.lt_succ_of_le (Nat.sub_le 7 i)) ≠ 4 ∧ savedAroundRc[7 - i]'(Nat.lt_succ_of_le (Nat.sub_le 7 i)) ≠ 7 := by decide

theorem slow_enters (set : Setting pl K code words l) (here : Here pl ct K code words l m g pc base top vr vs s lr e frames low) (h : pc < (pl.program.func g).insts.size)
    {stubs : RtStubs} (some' : pl.program.rc = some stubs) (rc : isRcCall pl.program.rc (pl.program.func g).insts[pc] = true) {u : Mach} {at_ : Nat} {r : UInt8} {ops : List Op} {x : Word}
    (hf : stubs.dec.toNat < pl.program.funcs.size) (r4 : r ≠ 4) (ux : u.reg r = x)
    (site : code.site g pc = some (ops, pc + 1)) (drop : (code.ops l.main (.site g pc)).drop at_ = []) (back : words.place (words.word ⟨.site g pc, at_⟩) = some ⟨.site g pc, at_⟩)
    (th : Thunk m g pc base s u words at_) :
    Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m stubs.dec base (⟨g, pc, base, top, vr⟩ :: vs) #[x, 1]) (u.go (.rc true r) 5) := by
  obtain ⟨_sps, dead⟩ := here.dead set
  have framed := here.framed
  have room := framed.room
  have high := framed.high
  have align := framed.align
  have lows := here.lows
  have highs := here.highs
  have data := (set.sized g here.regs.inRange).data
  obtain ⟨low1, high1, frames1⟩ := same_stack here.matched th.matched
  have floor := th.floor
  have spu := th.sp
  have big := frameRoom_most pl.program stubs.dec
  have helpers := set.ours.helpers
  rw [some'] at helpers
  let v : Mach := u.go (.rc true r) 5
  have vsp : v.sp = u.sp := rfl
  have vmem : v.memory = u.memory := rfl
  have up : Upcoming code l v [.push 7, .mov 7 r, .jumpSlow] := by
    show (code.helpers.rc true r).drop 5 = _
    rw [helpers]
    rfl
  refine (do_push (m := m) (full := base < l.memory.stackLow + frameRoom pl.program stubs.dec) up th.matched (by rw [vsp, vmem]; omega)
    (fun y lt => by rw [vmem, frames1]; exact dead y (by rw [vsp] at lt; omega)) (fun no => by rw [vsp, vmem] at no; omega)).enters id fun a ⟨upa, rooma, spa, regsa, veca, maska, blocka, sta⟩ => ?_
  rw [vsp] at spa rooma sta
  rw [vmem] at rooma
  obtain ⟨lowa, higha, framesa⟩ := same_stack here.matched sta.matched
  refine ((do_mov (d := 7) (full := False) (by decide) upa).goes').elim fun b ⟨gob, upb, movedb, regsb⟩ => .after gob ?_
  have spb : b.sp = a.sp := regsb 4
  let c : Mach := b.go .slow 0
  have goc : (machine pl.program code words l).Goes b c := .step (fun ch => (upb.step ch).trans rfl) .refl
  refine .after goc ?_
  have csp : c.sp = a.sp := spb
  have cmem : c.memory = a.memory := movedb.memory
  have upc : Upcoming code l c (savedAroundRc.map .push ++ [.const 6 1, .call stubs.dec, ] ++ savedAroundRc.reverse.map .pop ++ [.pop 7, .ret]) := by
    show code.helpers.slow.drop 0 = _
    rw [helpers]
    rfl
  rw [List.append_assoc, List.append_assoc] at upc
  refine (pushes_run (m := m) (full := base < l.memory.stackLow + frameRoom pl.program stubs.dec) savedAroundRc (by decide) upc (cmem ▸ sta.matched) (by rw [csp, cmem]; omega) (by rw [csp, cmem]; omega)
    (fun y lt => by rw [cmem, framesa]; exact dead y (by rw [csp] at lt; omega)) (fun no => by rw [csp, cmem, show savedAroundRc.length = 8 from rfl] at no; omega)).enters id
    fun d ⟨upd, spd, roomd, regsd, vecd, maskd, blockd, matchedd, samed, holdsd⟩ => ?_
  rw [show savedAroundRc.length = 8 from rfl, csp] at spd roomd samed
  rw [cmem] at roomd samed
  obtain ⟨lowd, highd, framesd⟩ := same_stack here.matched matchedd
  refine ((do_const (d := 6) (full := False) (by decide) upd).goes').elim fun f ⟨gof, upf, movedf, regsf⟩ => .after gof ?_
  have fsp : f.sp = d.sp := regsf 4
  have fmem : f.memory = d.memory := movedf.memory
  have fblock : f.place.block = .slow := movedf.block.trans blockd
  have cplace : (code.ops l.main .slow) = slowOps stubs := by show code.helpers.slow = _; rw [helpers]; rfl
  have fat : f.place.at_ = 9 := by
    have := upf.op
    rw [fblock, cplace] at this
    generalize f.place.at_ = n at this
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 => exact nomatch this
    | 9 => rfl
    | n + 20 => exact nomatch this
  have exec : f.exec pl.program words (.call stubs.dec) = f.on.push (words.word ⟨.slow, 10⟩) fun s => .next (s.go (.entry stubs.dec) 0) := by
    have : (fun s : Mach => s.enter pl.program stubs.dec) = fun s => .next (s.go (.entry stubs.dec) 0) := by
      funext s
      unfold Mach.enter
      rw [ite_eq_left hf]
    show f.on.push (words.word ⟨f.place.block, f.place.at_ + 1⟩) (fun s => s.enter pl.program stubs.dec) = _
    rw [this, fblock, fat]
  have fon : f.on.sp = f.sp := rfl
  have fonm : f.on.memory = f.memory := rfl
  have q : Does pl.program code words l f (base < l.memory.stackLow + frameRoom pl.program stubs.dec) fun t => ∃ z : Mach, t = z.go (.entry stubs.dec) 0 ∧ z.sp.toNat = f.sp.toNat - 8 ∧ f.memory.stackLow + 8 ≤ f.sp.toNat ∧
      (∀ y, y ≠ 4 → z.reg y = f.reg y) ∧ z.vec = f.vec ∧ z.mask = f.mask ∧ Stored' m f z (f.sp.toNat - 8) (words.word ⟨.slow, 10⟩) := by
    rcases push_runs (m := m) (s := f.on) (words.word ⟨.slow, 10⟩) (fun s => .next (s.go (.entry stubs.dec) 0)) (fmem ▸ matchedd) (by rw [fon, fonm, fsp, fmem]; omega)
      (fun y lt => by rw [fonm, fmem, framesd]; exact dead y (by rw [fon, fsp] at lt; omega)) with ⟨stop, no⟩ | ⟨z, next, room', spz, regsz, vecz, maskz, _, stored⟩
    · exact .full upf (exec.trans stop) (by rw [fon, fonm, fsp, fmem] at no; omega)
    · exact .one upf (exec.trans next) (.pure ⟨z, rfl, spz, room', regsz, vecz, maskz, stored.matched, stored.holds, stored.beyond⟩)
  refine q.enters id ?_
  rintro _ ⟨z, rfl, spz, roomz, regsz, vecz, maskz, stz⟩
  rw [fsp] at spz stz roomz
  rw [fmem] at roomz
  obtain ⟨lowz, highz, framesz⟩ := same_stack here.matched stz.matched
  have bz {p : Nat} (inp : s.memory.InStack p) (le : d.sp.toNat ≤ p) : z.memory.byte p = d.memory.byte p := by
    rw [← fmem]
    exact stz.beyond p (by rw [fmem]; unfold Memory.InStack at *; omega) (.inr (by omega))
  have bd {p : Nat} (inp : s.memory.InStack p) (le : a.sp.toNat ≤ p) : d.memory.byte p = a.memory.byte p := samed.bytes p (by unfold Memory.InStack at *; omega) (.inr le)
  have ba {p : Nat} (inp : s.memory.InStack p) (le : u.sp.toNat ≤ p) : a.memory.byte p = u.memory.byte p := sta.beyond p (by unfold Memory.InStack at *; rw [vmem]; omega) (.inr (by omega))
  have bu {p : Nat} (inp : s.memory.InStack p) (le : base ≤ p) : u.memory.byte p = s.memory.byte p := th.beyond p inp (.inr (by omega))
  have all {p : Nat} (inp : s.memory.InStack p) (le : base ≤ p) : z.memory.byte p = s.memory.byte p :=
    (bz inp (by omega)).trans ((bd inp (by omega)).trans ((ba inp (by omega)).trans (bu inp le)))
  have zregs (y : UInt8) (n4 : y ≠ 4) (n6 : y ≠ 6) (n7 : y ≠ 7) : z.reg y = s.reg y := by
    rw [regsz y n4, regsf y, ite_eq_right (Ne.symm n6), regsd y n4]
    show b.reg y = _
    rw [regsb y, ite_eq_right (Ne.symm n7), regsa y n4]
    exact th.regs y n4
  have z7 : z.reg 7 = x := by
    rw [regsz 7 (by decide), regsf 7, ite_eq_right (by decide), regsd 7 (by decide)]
    show b.reg 7 = _
    rw [regsb 7, ite_eq_left rfl, regsa r r4]
    exact ux
  have z6 : z.reg 6 = 1 := by
    rw [regsz 6 (by decide), regsf 6, ite_eq_left rfl]
    rfl
  have creg (y : UInt8) (n4 : y ≠ 4) (n7 : y ≠ 7) : c.reg y = s.reg y := by
    show b.reg y = _
    rw [regsb y, ite_eq_right (Ne.symm n7), regsa y n4]
    exact th.regs y n4
  have vecs : z.vec = s.vec ∧ z.mask = s.mask :=
    ⟨vecz.trans (movedf.vec.trans (vecd.trans (movedb.vec.trans (veca.trans th.vec)))), maskz.trans (movedf.mask.trans (maskd.trans (movedb.mask.trans (maska.trans th.mask))))⟩
  have lrs (y : UInt8) : vget lr.gpr y.toNat = s.reg y := by rw [← here.gpr]; rfl
  have inside (p : Nat) (lo : s.memory.stackLow ≤ p) (hi : p < base + 8) : s.memory.InStack p := ⟨lo, by omega⟩
  refine entry_enters set (e := z.sp.toNat) (low := some (lr.vec, lr.mask)) (frames := pushed base (pl.program.stackSize g) frames) rfl rfl stz.matched (by omega) (by show z.memory.stackLow ≤ _; omega)
    (by show base ≤ z.memory.stackHigh; omega) (framesz.trans here.stack) ?_ ?_ (lowz.trans here.lows) (highz.trans here.highs) ⟨fun i hi _ => ?_, fun i hi six => ?_⟩ ?_
  · refine .rc (e' := e) (lr := lr) (k := at_) (low := low) (frames := frames) h rc here.regs (fun q hq => ?_) (framed.keep data (by show z.memory.stackLow = _; omega) (by show z.memory.stackHigh = _; omega) fun y lo hi => all ⟨by omega, by omega⟩ (by omega))
      drop ⟨ops, site⟩ ?_ back ?_ (fun i hi => ?_) ?_ ?_ (by omega) (by rw [← here.vec, ← here.mask]; exact here.calm) (here.chain.moved set lows highs (by show z.memory.stackLow = _; omega) (by show z.memory.stackHigh = _; omega) (by omega) fun y iny le _ => all iny (by omega))
    · have lt := calleeSaved_lt hq
      have back : q.toUInt8.toNat = q := by simp; omega
      have ne (n : UInt8) (no : n.toNat ∉ calleeSavedGprs) : q.toUInt8 ≠ n := by rintro rfl; exact no (by rw [back]; exact hq)
      have := zregs q.toUInt8 (ne 4 (by decide)) (ne 6 (by decide)) (ne 7 (by decide))
      rw [← lrs] at this
      unfold Mach.reg at this
      rwa [back] at this
    · exact set.distinct .slow 9 (.call stubs.dec) (by rw [cplace]; rfl) rfl
    · rw [spz]; exact stz.holds
    · have hi : i < 8 := hi
      have := holdsd (7 - i) (Nat.lt_succ_of_le (Nat.sub_le 7 i))
      obtain ⟨same, n4, n7⟩ := saved_order i hi
      have regv : c.reg (savedAroundRc[7 - i]'(Nat.lt_succ_of_le (Nat.sub_le 7 i))) = vget lr.gpr (savedAroundRc.reverse[i]'hi).toNat := by
        rw [lrs, same]
        exact creg _ n4 n7
      rw [regv, csp] at this
      intro j jt
      have := this j jt
      rw [show a.sp.toNat - 8 * (7 - i + 1) + j = z.sp.toNat + 8 + 8 * i + j by omega] at this
      rw [← this]
      exact bz (inside _ (by omega) (by omega)) (by omega)
    · intro j jt
      have := sta.holds j jt
      rw [show u.sp.toNat - 8 + j = z.sp.toNat + 72 + j by omega] at this
      rw [show vget lr.gpr 7 = v.reg 7 from (lrs 7).trans (th.regs 7 (by decide)).symm, ← this]
      exact (bz (inside _ (by omega) (by omega)) (by omega)).trans (bd (inside _ (by omega) (by omega)) (by omega))
    · intro j jt
      have := th.holds j jt
      rw [show u.sp.toNat + j = z.sp.toNat + 80 + j by omega] at this
      rw [← this]
      exact (bz (inside _ (by omega) (by omega)) (by omega)).trans ((bd (inside _ (by omega) (by omega)) (by omega)).trans (ba (inside _ (by omega) (by omega)) (by omega)))
  · intro a ha
    cases ha
    refine ⟨set.helped stubs some', ?_⟩
    show SameVecs lr.vec lr.mask z.vec z.mask
    rw [vecs.1, vecs.2, here.vec, here.mask]
    exact .refl _ _
  · have hi : i < 2 := hi
    match i, hi with
    | 0, _ => exact z7
    | 1, _ => exact z6
  · have hi : i < 2 := hi
    omega
  · show z.sp.toNat + 8 + 8 * (2 - 6) ≤ z.memory.stackHigh
    omega

end Martel.Semantics
