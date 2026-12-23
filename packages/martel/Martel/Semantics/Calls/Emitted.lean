import Martel.Semantics.Calls.Writes
import Martel.Semantics.Calls.Moves

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

theorem forIn_same {β : Type} {f g : Nat → β → Id (ForInStep β)} : ∀ (js : List Nat) (u : β), (∀ j ∈ js, ∀ v, f j v = g j v) →
    (forIn (m := Id) js u f) = forIn (m := Id) js u g
  | [], _, _ => rfl
  | j :: js, u, h => by
    rw [List.forIn_cons, List.forIn_cons, h j List.mem_cons_self u]
    congr 1
    funext r
    cases r with
    | done => rfl
    | yield v => exact forIn_same js v fun k mem => h k (List.mem_cons_of_mem _ mem)

theorem find_same {buf todo : Array (UInt8 × UInt8)} {n : Nat} (same : ∀ j, j < n → arrGetD buf j (0, 0) = arrGetD todo j (0, 0)) :
    ∀ fuel i, i + fuel ≤ n → findFreeMove buf n i fuel = findFreeMove todo n i fuel
  | 0, _, _ => rfl
  | fuel + 1, i, hi => by
    unfold findFreeMove
    rw [same i (by omega), find_same same fuel (i + 1) (by omega)]
    refine congrArg (fun u : Bool => if (!u) = true then some i else findFreeMove todo n (i + 1) fuel) ?_
    simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine forIn_same _ _ fun j mem v => ?_
    have : j < n := by simp [Std.Legacy.Range.size] at mem; omega
    rw [same j this]

theorem arr_map {α β : Type} (f : α → β) (xs : Array α) (j : Nat) (d : α) (d' : β) (h : j < xs.size) : arrGetD (xs.map f) j d' = f (arrGetD xs j d) := by
  unfold arrGetD
  rw [dite_eq_left h, dite_eq_left (by simpa using h), Array.getElem_map]

theorem writes_moves (sc : UInt8) : ∀ (fuel n : Nat) (buf todo : Array (UInt8 × UInt8)), buf.size = todo.size → n ≤ buf.size →
    (∀ j, j < n → arrGetD buf j (0, 0) = arrGetD todo j (0, 0)) → Writes (emitParMovesGo sc fuel buf n) (movesGo sc fuel todo n) fun _ => True
  | 0, _, _, _, _, _, _ => .pure trivial
  | _ + 1, 0, _, _, _, _, _ => .pure trivial
  | fuel + 1, n + 1, buf, todo, size, le, same => by
    rw [movesGo_succ]
    unfold emitParMovesGo
    rw [ite_eq_right (by simp), find_same same (n + 1) 0 (by omega)]
    cases free : findFreeMove todo (n + 1) 0 (n + 1) with
    | some i =>
      have hi := (findFree_some (by omega) free).1
      dsimp only
      rw [same i (by omega)]
      refine .cast rfl ((Writes.op (.mov _ _) rfl).andThen (bs := movesGo sc fuel (aset todo i (arrGetD todo n (0, 0))) n) fun _ _ => ?_)
      refine writes_moves sc fuel n _ _ (by rw [size_aset, size_aset, size]) (by rw [size_aset]; omega) fun j hj => ?_
      rw [arrGetD_aset_of, arrGetD_aset_of, Nat.add_sub_cancel, same n (by omega), same j (by omega), size]
    | none =>
      dsimp only
      refine .cast rfl (Writes.andThen (as := []) (P := fun v : Array (UInt8 × UInt8) => v.size = buf.size ∧ ∀ j, j < n + 1 → arrGetD v j (0, 0) =
        if j < n + 1 then ((arrGetD buf j (0, 0)).1, if (arrGetD buf j (0, 0)).2 == (arrGetD buf 0 (0, 0)).2 then sc else (arrGetD buf j (0, 0)).2) else arrGetD buf j (0, 0))
        (.gather (fun i v => v.size = buf.size ∧ ∀ j, j < n + 1 → arrGetD v j (0, 0) =
          if j < i then ((arrGetD buf j (0, 0)).1, if (arrGetD buf j (0, 0)).2 == (arrGetD buf 0 (0, 0)).2 then sc else (arrGetD buf j (0, 0)).2) else arrGetD buf j (0, 0))
          (fun i v hi h => ?_) ⟨rfl, fun j _ => (ite_eq_right (Nat.not_lt_zero j)).symm⟩) fun v hv => ?_)
      · obtain ⟨sz, get⟩ := h
        have here := get i hi
        rw [ite_eq_right (Nat.lt_irrefl i)] at here
        rw [here]
        split
        · rename_i hit
          refine ⟨_, rfl, (size_aset _ _ _).trans sz, fun j hj => ?_⟩
          rw [arrGetD_aset_of, get j hj]
          by_cases e : i = j
          · subst e
            rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (Nat.lt_succ_self i), ite_eq_left hit]
          · rw [ite_eq_right fun h => e h.1]
            by_cases lt : j < i
            · rw [ite_eq_left lt, ite_eq_left (show j < i + 1 by omega)]
            · rw [ite_eq_right lt, ite_eq_right (show ¬j < i + 1 by omega)]
        · rename_i miss
          refine ⟨_, rfl, sz, fun j hj => ?_⟩
          rw [get j hj]
          by_cases e : i = j
          · subst e
            rw [ite_eq_right (Nat.lt_irrefl i), ite_eq_left (Nat.lt_succ_self i), ite_eq_right miss]
          · by_cases lt : j < i
            · rw [ite_eq_left lt, ite_eq_left (show j < i + 1 by omega)]
            · rw [ite_eq_right lt, ite_eq_right (show ¬j < i + 1 by omega)]
      · rw [same 0 (by omega)]
        refine .cast rfl ((Writes.op (.mov _ _) rfl).andThen
          (bs := movesGo sc fuel (todo.map fun (d, s) => (d, if s == (arrGetD todo 0 (0, 0)).2 then sc else s)) (n + 1)) fun _ _ => ?_)
        refine writes_moves sc fuel (n + 1) _ _ (by rw [hv.1, Array.size_map, size]) (by rw [hv.1]; exact le) fun j hj => ?_
        rw [hv.2 j hj, ite_eq_left hj, arr_map _ _ _ (0, 0) _ (by omega), same j hj, same 0 (by omega)]

theorem gather_over {α β : Type} (xs : Array α) (d : α) (G : List α → β) {f : Nat → β → AsmM (ForInStep β)} {init : β} (start : init = G [])
    (step : ∀ i ys, f i (G ys) = pure (.yield (G (ys ++ [arrGetD xs i d])))) : Writes (forIn [0:xs.size] init f) [] (· = G xs.toList) := by
  refine (Writes.gather (fun i v => v = G (xs.toList.take i)) (fun i v hi h => ⟨G (xs.toList.take i ++ [arrGetD xs i d]), by rw [h]; exact step i _, ?_⟩) start).mono fun v h => ?_
  · rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp [arrGetD, hi]
  · rw [h, List.take_of_length_le (by simp)]

theorem writes_parallel (moves : Array (UInt8 × UInt8)) : Writes (emitParallelMoves moves gprScratchA) (moveOps moves.toList) fun _ => True := by
  unfold emitParallelMoves moveOps
  dsimp only
  refine .cast (List.nil_append _) (.andThen (gather_over moves (0, 0) (fun ys => (ys.filter fun (d, s) => d != s).toArray) (by simp) fun i ys => ?_) fun v hv => ?_)
  · dsimp only
    rw [List.filter_append]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]
  · subst hv
    exact writes_moves _ _ _ _ _ rfl (Nat.le_refl _) fun _ _ => rfl

theorem writes_offsets (xs : Array (UInt8 × Int)) : Writes (forIn [0:xs.size] PUnit.unit fun i _ => do
      movRM64 (arrGetD xs i (0, 0)).1 (Mem.at 4 (arrGetD xs i (0, 0)).2)
      pure (.yield PUnit.unit)) (xs.toList.map fun x => .load x.1 4 x.2) fun _ => True :=
  .cast ((flat_range xs (0, 0) fun x => [.load x.1 4 x.2]).trans (flat_single _ _))
    (.each fun _ _ => .cast (List.append_nil _) ((Writes.op (.load _ _ _) rfl).andThen fun _ _ => .pure rfl))

theorem writes_loads (a : Allocation) (pairs : Array (UInt8 × VReg)) (extra : Nat) : Writes (emitLoadArgs a.locs pairs extra) (argumentLoads a pairs.toList extra) fun _ => True := by
  unfold emitLoadArgs argumentLoads
  dsimp only
  refine .cast (List.nil_append _) (.andThen (gather_over pairs (0, VReg.none) (fun ys =>
    ((ys.filterMap fun (d, v) => match locOf a v with | .reg r => some (d, r) | .spill _ => none).toArray,
      (ys.filterMap fun (d, v) => match locOf a v with | .reg _ => none | .spill off => some (d, (off : Int) + (extra : Int))).toArray)) (by simp) fun i ys => ?_) fun v hv => ?_)
  · dsimp only
    rw [List.filterMap_append, List.filterMap_append]
    unfold locOf
    cases h : arrGetD a.locs (arrGetD pairs i (0, VReg.none)).2.idx (.spill 0) <;> simp [h]
  · subst hv
    refine (writes_parallel _).andThen fun _ _ => ?_
    dsimp only
    refine .cast ?_ ((writes_offsets _).andThen fun _ _ => .pure trivial)
    rw [List.append_nil, List.map_filterMap]
    congr 1
    funext x
    cases locOf a x.2 <;> simp

theorem writes_pops (xs : Array UInt8) : Writes (forIn [0:xs.size] PUnit.unit fun k _ => do
      pop (arrGetD xs (xs.size - 1 - k) 0)
      pure (.yield PUnit.unit)) (xs.toList.reverse.map .pop) fun _ => True :=
  .cast (flat_reverse xs 0 .pop) (.each fun _ _ => .cast (List.append_nil _) ((Writes.op (.pop _) rfl).andThen fun _ _ => .pure rfl))

theorem writes_pushes (xs : Array UInt8) : Writes (forIn [0:xs.size] PUnit.unit fun k _ => do
      push (arrGetD xs k 0)
      pure (.yield PUnit.unit)) (xs.toList.map .push) fun _ => True :=
  .cast ((flat_range xs 0 fun r => [.push r]).trans (flat_single _ _))
    (.each fun _ _ => .cast (List.append_nil _) ((Writes.op (.push _) rfl).andThen fun _ _ => .pure rfl))

theorem writes_grow (n : Nat) : Writes (if n > 0 then subRI 4 n else pure ()) (growBy n) fun _ => True := by
  unfold growBy
  by_cases h : n = 0
  · subst h; exact .pure trivial
  · rw [ite_eq_left (Nat.pos_of_ne_zero h), ite_eq_right (by simpa using h)]
    exact Writes.op (.grow n) rfl

theorem writes_grow' (n : Nat) : Writes (if (n : Int) > 0 then subRI 4 n else pure ()) (growBy n) fun _ => True := by
  unfold growBy
  by_cases h : n = 0
  · subst h; exact .pure trivial
  · rw [ite_eq_left (by omega), ite_eq_right (by simpa using h)]
    exact Writes.op (.grow n) rfl

theorem writes_epilogue (a : Allocation) (fp : Bool) : Writes (emitEpilogue a fp) (epilogueOps a fp) fun _ => True := by
  unfold emitEpilogue epilogueOps
  cases fp with
  | false =>
    simp only [Bool.not_false, ite_true]
    have pops := (writes_pops a.usedCalleeGprs).andThen (bs := []) (Q := fun _ => True) fun _ _ => .pure (v := ()) trivial
    rw [List.append_nil] at pops
    by_cases h : a.frameBytes = 0
    · rw [ite_eq_right (by omega), h]
      exact pops
    · rw [ite_eq_left (Nat.pos_of_ne_zero h), ite_eq_right (by simp), ite_eq_right (by simpa using h)]
      exact (Writes.op (.shrink a.frameBytes) rfl).andThen fun _ _ => pops
  | true =>
    simp only [Bool.not_true, ite_true]
    rw [ite_eq_right (by simp)]
    exact (Writes.op (.lea 4 5 _) rfl).andThen fun _ _ => (writes_pops a.usedCalleeGprs).andThen fun _ _ => .op (.pop 5) rfl

theorem writes_prologue (a : Allocation) (fp : Bool) : Writes (emitPrologue a fp) (prologueOps a fp) fun _ => True := by
  unfold emitPrologue prologueOps
  cases fp with
  | false =>
    simp only [Bool.not_false, ite_true]
    rw [ite_eq_right (show ¬false = true by simp)]
    exact (writes_pushes a.usedCalleeGprs).andThen fun _ _ => writes_grow a.frameBytes
  | true =>
    simp only [Bool.not_true, ite_true]
    rw [ite_eq_right (by simp)]
    refine .cast (List.append_assoc _ _ _).symm ((Writes.op (.push 5) rfl).andThen fun _ _ => (Writes.op (.mov 5 4) rfl).andThen fun _ _ => (writes_pushes a.usedCalleeGprs).andThen fun _ _ => ?_)
    split
    · exact (Writes.op .round rfl).andThen fun _ _ => writes_grow a.frameBytes
    · have e : ((a.frameBytes : Int) + if (a.usedCalleeGprs.size % 2 == 1) = true then 8 else 0) =
          ((a.frameBytes + if (a.usedCalleeGprs.size % 2 == 1) = true then 8 else 0 : Nat) : Int) := by split <;> simp
      rw [e]
      exact writes_grow' _

theorem stack_flat (a : Allocation) (pushed : Nat) : ∀ (vs : List VReg) (k : Nat), stackArguments a vs pushed k = (List.range vs.length).flatMap fun i =>
    match locOf a (vs.getD i VReg.none) with
      | .reg r => [.store 4 (((k + i) * 8 : Nat) : Int) r]
      | .spill off => [.load gprScratchA 4 ((off : Int) + pushed), .store 4 (((k + i) * 8 : Nat) : Int) gprScratchA]
  | [], _ => rfl
  | v :: vs, k => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    change (match locOf a v with
      | .reg r => [Op.store 4 ((k * 8 : Nat) : Int) r]
      | .spill off => [.load gprScratchA 4 ((off : Int) + pushed), .store 4 ((k * 8 : Nat) : Int) gprScratchA]) ++ stackArguments a vs pushed (k + 1) = _
    rw [stack_flat a pushed vs (k + 1)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]

theorem writes_arguments (func : IrFunc) (a : Allocation) (start : UInt32) (len : UInt8) (stack : Bool) (few : stack = false → len.toNat ≤ 6)
    (classes : ∀ k, k < len.toNat → (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).2 = .gpr) : Writes (emitCallArgSetup a.locs func.callArgs start len stack)
    (argumentOps a (argumentsOf func start len)) fun sa => sa = (outgoingBytes len.toNat : Nat) := by
  unfold emitCallArgSetup
  dsimp only
  refine .cast (List.nil_append _) (.andThen (.gather (fun i (v : Array VReg) => v = ((List.range i).map fun k => (arrGetD func.callArgs (start.toNat + k) (VReg.none, .gpr)).1).toArray)
    (fun i v hi h => ⟨v.push (arrGetD func.callArgs (start.toNat + i) (VReg.none, .gpr)).1, by rw [classes i hi]; rfl, by rw [h, List.range_succ, List.map_append]; simp⟩) rfl) fun ga hga => ?_)
  have size : ga.size = len.toNat := by rw [hga]; simp
  have list : ga.toList = argumentsOf func start len := by rw [hga]; rfl
  clear hga
  have sg : (if ga.size > 6 then ga.size - 6 else 0) = len.toNat - 6 := by rw [size]; split <;> omega
  have total : (len.toNat - 6 + (len.toNat - 6 &&& 1)) * 8 = outgoingBytes len.toNat := by rw [Nat.and_one_is_mod]; rfl
  have finish : Writes (do
      let gp ← forIn [0:Nat.min ga.size 6] (Array.mkEmpty (Nat.min ga.size 6)) fun i (r : Array (UInt8 × VReg)) => pure (.yield (r.push (arrGetD abiGprArr i 0, arrGetD ga i VReg.none)))
      emitLoadArgs a.locs gp (outgoingBytes len.toNat : Nat)
      pure ((outgoingBytes len.toNat : Nat) : Int)) (argumentLoads a (argumentRegisters.zip (argumentsOf func start len)) (outgoingBytes len.toNat)) fun sa => sa = (outgoingBytes len.toNat : Nat) := by
    refine .cast (List.nil_append _) (.andThen (.gather (fun i (v : Array (UInt8 × VReg)) => v = ((List.range i).map fun k => (arrGetD abiGprArr k 0, arrGetD ga k VReg.none)).toArray)
      (fun i v _hi h => ⟨v.push (arrGetD abiGprArr i 0, arrGetD ga i VReg.none), rfl, by rw [h, List.range_succ, List.map_append]; simp⟩) rfl) fun gp hgp => ?_)
    have same : gp.toList = argumentRegisters.zip (argumentsOf func start len) := by
      rw [hgp, ← list]
      refine List.ext_getElem (by simp [argumentRegisters, Nat.min_comm]) fun i h h' => ?_
      have hi : i < Nat.min ga.size 6 := by simpa using h
      have hi := Nat.lt_min.mp hi
      have six : ∀ i (h : i < 6), arrGetD abiGprArr i 0 = argumentRegisters[i]'h := by decide
      have get : ∀ h, ((List.range (Nat.min ga.size 6)).map fun k => (arrGetD abiGprArr k 0, arrGetD ga k VReg.none))[i]'h = (arrGetD abiGprArr i 0, arrGetD ga i VReg.none) := by simp
      rw [List.getElem_zip]
      refine (get _).trans (Prod.ext (six i hi.2) ?_)
      simp [arrGetD, hi.1]
    rw [← same]
    exact .cast (List.append_nil _) ((writes_loads a gp _).andThen fun _ _ => .pure rfl)
  have length : (argumentsOf func start len).length = len.toNat := by simp [argumentsOf]
  unfold argumentOps
  dsimp only
  rw [length]
  simp only [sg, total]
  rw [ite_eq_right (by
    rw [size]
    cases stack with
    | true => simp
    | false => simpa using few rfl)]
  by_cases none' : outgoingBytes len.toNat = 0
  · rw [ite_eq_right (by omega), none']
    rw [none'] at finish
    exact finish
  · rw [ite_eq_left (by omega), ite_eq_right (by simpa using none')]
    refine .cast rfl ((Writes.op (.grow (outgoingBytes len.toNat)) rfl).andThen fun _ _ => Writes.andThen (P := fun _ => True) ?_ fun _ _ => finish) (as := [_] ++ (stackArguments a ((argumentsOf func start len).drop 6) (outgoingBytes len.toNat) 0 ++ _))
    rw [stack_flat, List.length_drop, length]
    refine .each fun i hi => ?_
    have vr : arrGetD ga (6 + i) VReg.none = ((argumentsOf func start len).drop 6).getD i VReg.none := by
      rw [← list]
      have : 6 + i < ga.size := by omega
      simp [arrGetD, this, List.getD]
    have off : ((i : Int) * 8) = (((0 + i) * 8 : Nat) : Int) := by omega
    rw [vr, off]
    have stored (r : UInt8) : Writes (do movMR64 (Mem.at 4 (((0 + i) * 8 : Nat) : Int)) r; pure (ForInStep.yield PUnit.unit)) [.store 4 (((0 + i) * 8 : Nat) : Int) r] fun r => r = .yield PUnit.unit :=
      .cast (List.append_nil _) ((Writes.op (.store 4 _ r) rfl).andThen fun _ _ => .pure rfl)
    unfold locOf
    cases arrGetD a.locs (((argumentsOf func start len).drop 6).getD i VReg.none).idx (.spill 0) with
    | reg r => exact stored r
    | spill off =>
      refine .cast rfl (Writes.andThen (as := [_]) (bs := [_]) (P := fun r => r = gprScratchA) (.cast (List.append_nil _) ((Writes.op (.load gprScratchA 4 _) rfl).andThen fun _ _ => .pure rfl)) fun r hr => ?_)
      subst hr
      exact stored gprScratchA

theorem writes_here {β : Type} {f : Nat → AsmM β} {ops : List Op} {Q : β → Prop} (h : ∀ p, Writes (f p) ops Q) : Writes (here >>= f) ops Q :=
  ⟨(h 0).plain, fun a b ag => (h (a.base + a.code.size)).runs a b ag⟩

theorem writes_record (p n : Nat) : Writes (recordRet p n) [] fun _ => True := ⟨rfl, fun _a b ag => ⟨(), _, b, rfl, rfl, ⟨ag.data, ag.fixups, ag.base⟩, trivial⟩⟩

theorem writes_ret (a : Allocation) (fp : Bool) : Writes (emitRet a fp none) (epilogueOps a fp ++ [.ret]) fun _ => True := by
  unfold emitRet emitRetRaw
  by_cases few : a.maxLbl < 32
  · simp only [few, ite_true]
    refine writes_here fun _p => (writes_epilogue a fp).andThen fun _ _ => ?_
    exact .cast (List.append_nil _) ((Writes.op .ret rfl).andThen fun _ _ => .pure trivial)
  · simp only [few, ite_false]
    refine writes_here fun p => .cast (List.append_nil _) (.andThen (P := fun _ => True) (writes_here fun p => (writes_epilogue a fp).andThen fun _ _ => ?_) fun _ _ => ?_)
    · exact .cast (List.append_nil _) ((Writes.op .ret rfl).andThen fun _ _ => writes_here fun p => .pure trivial)
    · exact writes_here fun p => .cast (List.append_nil _) ((writes_record _ _).andThen fun _ _ => .pure trivial)

theorem writes_incoming (places : Array (Loc × Int)) : Writes (forIn [0:places.size] PUnit.unit fun i _ =>
      match (arrGetD places i (.reg 0, 0)).1 with
      | .reg r => do
        movRM64 r (Mem.at 5 (arrGetD places i (.reg 0, 0)).2)
        pure (.yield PUnit.unit)
      | .spill off => do
        movRM64 gprScratchA (Mem.at 5 (arrGetD places i (.reg 0, 0)).2)
        movMR64 (Mem.at 4 off) gprScratchA
        pure (.yield PUnit.unit)) (places.toList.flatMap fun (d, off) => match d with
      | .reg r => [.load r 5 off]
      | .spill slot => [.load gprScratchA 5 off, .store 4 slot gprScratchA]) fun _ => True := by
  refine .cast (flat_range places (.reg 0, 0) _) (.each fun i _ => ?_)
  obtain ⟨d, off⟩ := arrGetD places i (.reg 0, 0)
  cases d with
  | reg r => exact .cast (List.append_nil _) ((Writes.op (.load r 5 _) rfl).andThen fun _ _ => .pure rfl)
  | spill slot => exact .cast rfl ((Writes.op (.load gprScratchA 5 _) rfl).andThen fun _ _ => .cast (List.append_nil _) ((Writes.op (.store 4 _ gprScratchA) rfl).andThen fun _ _ => .pure rfl))

theorem flat_option {α : Type} (g : α → Option Op) (xs : List α) : (xs.flatMap fun x => (g x).toList) = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, ih, List.filterMap_cons]
    cases g x <;> rfl

theorem writes_registers (places : Array (Loc × UInt8)) : Writes (forIn [0:places.size] #[] fun i (r : Array (UInt8 × UInt8)) =>
      match (arrGetD places i (.reg 0, 0)).1 with
      | .spill off => do
        movMR64 (Mem.at 4 off) (arrGetD places i (.reg 0, 0)).2
        pure (.yield r)
      | .reg d => pure (.yield (r.push (d, (arrGetD places i (.reg 0, 0)).2))))
    (places.toList.filterMap fun (d, r) => match d with | .spill off => some (.store 4 off r) | .reg _ => none)
    fun v => v = (places.toList.filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none).toArray := by
  rw [← flat_option, ← flat_range places (.reg 0, 0)]
  refine (Writes.range (fun i v => v = ((places.toList.take i).filterMap fun (d, r) => match d with | .reg d => some (d, r) | .spill _ => none).toArray)
    (fun i v hi h => ?_) rfl).mono fun v h => by rw [h, List.take_of_length_le (by simp)]
  have more : places.toList.take (i + 1) = places.toList.take i ++ [arrGetD places i (.reg 0, 0)] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hi)]
    simp [arrGetD, hi]
  rw [more, List.filterMap_append, h]
  obtain ⟨d, r⟩ := arrGetD places i (.reg 0, 0)
  cases d with
  | reg d => exact .pure ⟨_, rfl, by simp⟩
  | spill off => exact .cast (List.append_nil _) ((Writes.op (.store 4 _ r) rfl).andThen fun _ _ => .pure ⟨_, rfl, by simp⟩)

theorem writes_entry (func : IrFunc) (a : Allocation) (rc : Option RtStubs) (flags : EmitFlags) :
    Writes (emitFuncPass { func with insts := #[] } a rc (a.needsFp func) (paramPlaces func a).registers (paramPlaces func a).stack flags) (entryOps func a) fun _ => True := by
  unfold emitFuncPass entryOps paramOps
  dsimp only
  refine (writes_prologue _ _).andThen fun _ _ => ?_
  have rest := (writes_incoming (paramPlaces func a).stack).andThen (bs := []) (Q := fun _ : EmitFlags => True) (f := fun _ => emitInstsLoop { func with insts := #[] } a rc (a.needsFp func) 1 0 noSpill none flags)
    fun _ _ => .pure trivial
  rw [List.append_nil] at rest
  split
  · rw [List.append_assoc]
    refine (writes_registers _).andThen fun v h => ?_
    subst h
    exact (writes_parallel _).andThen fun _ _ => rest
  · rename_i none'
    have none' : (paramPlaces func a).registers.toList = [] := by
      have : (paramPlaces func a).registers.size = 0 := by omega
      simpa using this
    rw [none']
    exact rest

end Martel.Semantics
