import Martel.Semantics.Calls.Sited

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

structure Fix where
  at_ : Nat
  kind : FixKind
  val : UInt32
  trail : Nat

def Fix.later (n : Nat) (f : Fix) : Fix := { f with at_ := n + f.at_ }

def wrote (a : Asm) (bytes : List UInt8) (fixes : List Fix) : Asm :=
  { a with code := ⟨a.code.data ++ bytes.toArray⟩, fixups := a.fixups ++ (fixes.map fun f => { pos := a.base + a.code.data.size + f.at_, kind := f.kind, val := f.val, trail := f.trail : Fixup }).toArray }

theorem wrote_none (a : Asm) : wrote a [] [] = a := by simp [wrote]

theorem wrote_wrote (a : Asm) (b b' : List UInt8) (f f' : List Fix) : wrote (wrote a b f) b' f' = wrote a (b ++ b') (f ++ f'.map (Fix.later b.length)) := by
  simp [wrote, Fix.later, Function.comp_def, Nat.add_assoc]

def Adds (x : AsmM Unit) (bytes : List UInt8) (fixes : List Fix) : Prop := ∀ a, x a = .ok () (wrote a bytes fixes)

theorem run_bind {α β : Type} {x : AsmM α} {f : α → AsmM β} {a b : Asm} {v : α} (h : x a = .ok v b) : (x >>= f) a = f v b := by
  show EStateM.bind x f a = _
  unfold EStateM.bind
  rw [h]

theorem Adds.to {x : AsmM Unit} {b b' : List UInt8} {g g' : List Fix} (h : Adds x b g) (e : b = b') (e' : g = g') : Adds x b' g' := e ▸ e' ▸ h

theorem Adds.pure : Adds (Pure.pure ()) [] [] := fun a => by rw [wrote_none]; rfl

theorem Adds.bind {x : AsmM Unit} {f : Unit → AsmM Unit} {b b' : List UInt8} {g g' : List Fix} (hx : Adds x b g) (hf : Adds (f ()) b' g') :
    Adds (x >>= f) (b ++ b') (g ++ g'.map (Fix.later b.length)) := fun a => by rw [run_bind (hx a), hf, wrote_wrote]

theorem Adds.on {x : AsmM Unit} {b b' : List UInt8} {g g' : List Fix} (hx : Adds x b' g') (a : Asm) : x (wrote a b g) = .ok () (wrote a (b ++ b') (g ++ g'.map (Fix.later b.length))) := by
  rw [hx, wrote_wrote]

def Grows' (f : Array UInt8 → Array UInt8) : Prop := ∀ d, f d = d ++ f #[]

theorem adds_code {f : Array UInt8 → Array UInt8} (h : Grows' f) : Adds (modCode f) (f #[]).toList [] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp only [wrote, List.map_nil]
  rw [h d]
  simp

theorem adds_emitList (v : List UInt8) : Adds (emitList v) v [] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote, ByteBuf.pushList]

theorem adds_emit (v : UInt8) : Adds (emit v) [v] [] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote, ByteBuf.push]

theorem adds_emit2 (x y : UInt8) : Adds (emit2 x y) [x, y] [] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote]
  exact Array.toList_inj.mp (by simp)

theorem adds_zero : Adds (emitI32 0) [0, 0, 0, 0] [] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote, ByteBuf.pushU32]
  exact Array.toList_inj.mp (by simp; decide)

theorem adds_fixup (kind : FixKind) (val : UInt32) (trail : Nat) : Adds (addFixup kind val trail) [] [⟨0, kind, val, trail⟩] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote, ByteBuf.size]

theorem adds_rel (op : UInt8) (kind : FixKind) (val : UInt32) : Adds (emitRel32Op1 op kind val) [op, 0, 0, 0, 0] [⟨1, kind, val, 0⟩] := by
  rintro ⟨⟨d⟩, _⟩
  show EStateM.Result.ok () _ = _
  simp [wrote, Nat.add_assoc]
  exact Array.toList_inj.mp (by simp)

def rexBytes (w : Bool) (r x b : UInt8) : List UInt8 :=
  let byte := 0x40 ||| flag w 8 ||| flag (r ≥ 8) 4 ||| flag (x ≥ 8) 2 ||| flag (b ≥ 8) 1
  if (byte != 0x40 || w) = true then [byte] else []

theorem adds_rex (w : Bool) (r x b : UInt8) : Adds (rex w r x b) (rexBytes w r x b) [] := by
  unfold rex rexBytes
  dsimp only
  split
  · exact adds_emit _
  · exact .pure

theorem adds_threads (mt : UInt32) : Adds (cmpRipI8 true .bss mt 0) [0x48, 0x83, 0x3d, 0, 0, 0, 0, 0] [⟨3, .bss, mt, 1⟩] := by
  unfold cmpRipI8 memRip
  have first : Adds (do rex true 7 0 0; emitList [0x83]; emit ((((7 : UInt8) &&& 7) <<< 3) ||| 5); addFixup .bss mt 1; emitI32 0) _ _ :=
    (adds_rex true 7 0 0).bind (f := fun _ => do emitList [0x83]; emit ((((7 : UInt8) &&& 7) <<< 3) ||| 5); addFixup .bss mt 1; emitI32 0) ((adds_emitList [0x83]).bind
      (f := fun _ => do emit ((((7 : UInt8) &&& 7) <<< 3) ||| 5); addFixup .bss mt 1; emitI32 0) ((adds_emit _).bind (f := fun _ => do addFixup .bss mt 1; emitI32 0)
        ((adds_fixup .bss mt 1).bind (f := fun _ => emitI32 0) adds_zero)))
  exact (first.bind (f := fun _ => emit (toU8 0)) (adds_emit (toU8 0))).to (by decide) rfl

theorem grows_rex (w : Bool) (r x b : UInt8) (d : Array UInt8) : pushRexRaw d w r x b = d ++ pushRexRaw #[] w r x b := by
  unfold pushRexRaw
  dsimp only
  generalize ((64 ||| (if w = true then (8 : UInt8) else 0) ||| if r ≥ 8 then 4 else 0) ||| if x ≥ 8 then 2 else 0) ||| (if b ≥ 8 then 1 else 0) = byte
  split <;> simp

theorem grows_mem (reg : UInt8) (m : Mem) (d : Array UInt8) : pushModrmMemRaw d reg m = d ++ pushModrmMemRaw #[] reg m := by
  unfold pushModrmMemRaw pushU32Raw
  dsimp only
  cases m.index with
  | none => dsimp only; (repeat' split) <;> exact Array.toList_inj.mp (by simp)
  | some i => dsimp only; (repeat' split) <;> exact Array.toList_inj.mp (by simp)

theorem adds_mem (op reg r : UInt8) : Adds (memOp false [op] reg (Mem.at r 0)) ((pushRexRaw #[] false reg 0 r).toList ++ op :: (pushModrmMemRaw #[] reg (Mem.at r 0)).toList) [] := by
  have g : Grows' fun buf => pushModrmMemRaw ([op].foldl Array.push (pushRexRaw buf false reg (Mem.at r 0).idxReg (Mem.at r 0).base)) reg (Mem.at r 0) := by
    intro d
    dsimp only
    rw [grows_mem, grows_mem _ _ ([op].foldl _ (pushRexRaw #[] _ _ _ _)), grows_rex _ _ _ _ d]
    simp
  have := adds_code g
  rw [grows_mem] at this
  exact Adds.to this (by simp; rfl) rfl

theorem adds_test (r : UInt8) : Adds (testRR r r) (pushRexRaw #[] true r 0 r |>.push 0x85 |>.push (modrmRegByte r r)).toList [] := by
  refine adds_code (f := fun buf => pushRexRaw buf true r 0 r |>.push 0x85 |>.push (modrmRegByte r r)) fun d => ?_
  dsimp only
  rw [grows_rex _ _ _ _ d]
  exact Array.toList_inj.mp (by simp)

theorem adds_push (r : UInt8) : Adds (push r) ((if r ≥ 8 then [0x41] else []) ++ [0x50 + (r &&& 7)]) [] := by
  have := adds_code (f := fun d => (if r ≥ 8 then d.push 0x41 else d).push (0x50 + (r &&& 7))) fun d => by dsimp only; split <;> exact Array.toList_inj.mp (by simp)
  refine (?_ : _ = (if r ≥ 8 then [0x41] else []) ++ [0x50 + (r &&& 7)]) ▸ this
  split <;> simp

theorem adds_mov (d s : UInt8) : Adds (movRR d s) (if d == s then [] else (pushRexRaw #[] true s 0 d |>.push 0x89 |>.push (modrmRegByte s d)).toList) [] := by
  unfold movRR
  split
  · exact .pure
  · refine adds_code (f := fun buf => pushRexRaw buf true s 0 d |>.push 0x89 |>.push (modrmRegByte s d)) fun x => ?_
    dsimp only
    rw [grows_rex _ _ _ _ x]
    exact Array.toList_inj.mp (by simp)

theorem Adds.size {op : Op} {b : List UInt8} {g : List Fix} (h : Adds (op.emit fun _ => 0) b g) : op.bytes = b.length := by
  unfold Op.bytes
  rw [h]
  simp [wrote, Asm.new, ByteBuf.withCap]

theorem on_jump (a : Asm) (op : UInt8) (b : List UInt8) (g : List Fix) : emitJ8 op (wrote a b g) = .ok (a.base + a.code.data.size + (b.length + 1)) (wrote a (b ++ [op, 0]) g) := by
  unfold emitJ8
  rw [run_bind ((adds_emit2 op 0).on a)]
  show EStateM.Result.ok _ _ = _
  simp [wrote, ByteBuf.size, Nat.add_assoc]
  omega

theorem aset_append (d : Array UInt8) (b : List UInt8) (q : Nat) (v : UInt8) : aset (d ++ b.toArray) (d.size + q) v = d ++ (b.set q v).toArray := by
  unfold aset
  split
  · refine Array.toList_inj.mp ?_
    simp
  · rename_i h
    rw [List.set_eq_of_length_le (by simp at h; omega)]

def patched (b : List UInt8) (n : Nat) (q : Nat) : List UInt8 := b.set q (toU8 ((n : Int) - (q + 1)))

theorem on_patch (a : Asm) (b : List UInt8) (g : List Fix) (n q : Nat) : patch8 (a.base + a.code.data.size + q) (toU8 (((a.base + a.code.data.size + n : Nat) : Int) - ((a.base + a.code.data.size + q : Nat) + 1))) (wrote a b g) =
    .ok () (wrote a (patched b n q) g) := by
  have e : ((a.base + a.code.data.size + n : Nat) : Int) - ((a.base + a.code.data.size + q : Nat) + 1) = (n : Int) - (q + 1) := by omega
  rw [e]
  have at_ : (a.base + a.code.data.size + q) - (wrote a b g).base = a.code.data.size + q := by show _ - a.base = _; omega
  show EStateM.Result.ok () { wrote a b g with code := ⟨aset (a.code.data ++ b.toArray) ((a.base + a.code.data.size + q) - (wrote a b g).base) (toU8 ((n : Int) - (q + 1)))⟩ } = _
  rw [at_, aset_append]
  rfl

theorem on_loop (a : Asm) (g : List Fix) (n : Nat) : ∀ (qs : List Nat) (b : List UInt8), (forIn (qs.map (a.base + a.code.data.size + ·)) PUnit.unit fun x _ => (do
      patch8 x (toU8 (((a.base + a.code.data.size + n : Nat) : Int) - (x + 1)))
      pure (.yield PUnit.unit) : AsmM (ForInStep PUnit))) (wrote a b g) = .ok PUnit.unit (wrote a (qs.foldl (fun b q => patched b n q) b) g)
  | [], _ => rfl
  | q :: qs, b => by
    rw [List.map_cons, List.forIn_cons]
    have one : (do patch8 (a.base + a.code.data.size + q) (toU8 (((a.base + a.code.data.size + n : Nat) : Int) - ((a.base + a.code.data.size + q : Nat) + 1))); pure (.yield PUnit.unit) : AsmM (ForInStep PUnit))
        (wrote a b g) = .ok (.yield PUnit.unit) (wrote a (patched b n q) g) := by rw [run_bind (on_patch a b g n q)]; rfl
    rw [run_bind one]
    exact on_loop a g n qs _

theorem on_patches (a : Asm) (g : List Fix) (qs : List Nat) (b : List UInt8) :
    patchHere (qs.map (a.base + a.code.data.size + ·)) (wrote a b g) = .ok () (wrote a (qs.foldl (fun x q => patched x b.length q) b) g) := by
  have h : here (wrote a b g) = .ok (a.base + a.code.data.size + b.length) (wrote a b g) := by
    show EStateM.Result.ok _ _ = _
    simp [wrote, ByteBuf.size, Nat.add_assoc]
  unfold patchHere
  rw [run_bind h, run_bind (on_loop a g b.length qs b)]
  rfl

theorem adds_ret : Adds X86.ret [0xc3] [] := adds_emit _

def SameRun (x y : AsmM Unit) : Prop := ∀ a, a.rtLabels.size = rtLabelCount → ∃ b, x a = .ok () b ∧ y a = .ok () b ∧ b.rtLabels.size = rtLabelCount

theorem emitOps_cons (op : Op) (rest : List Op) : emitOps (op :: rest) = (op.emit fun n => ((rest.take n).map Op.bytes).sum) >>= fun _ => emitOps rest := rfl

theorem on_one (a : Asm) (g : List Fix) (q : Nat) (b : List UInt8) : patchHere [a.base + a.code.data.size + q] (wrote a b g) = .ok () (wrote a (patched b b.length q) g) :=
  on_patches a g [q] b

theorem on_two (a : Asm) (g : List Fix) (q q' : Nat) (b : List UInt8) :
    patchHere [a.base + a.code.data.size + q, a.base + a.code.data.size + q'] (wrote a b g) = .ok () (wrote a (patched (patched b b.length q) b.length q') g) :=
  on_patches a g [q, q'] b

@[elab_as_elim] theorem low_reg {P : UInt8 → Prop} (r : UInt8) (h : r.toNat < 16) (all : ∀ i : Fin 16, P (UInt8.ofNat i.val)) : P r := by
  have := all ⟨r.toNat, h⟩
  simpa using this

theorem wrote_same {a : Asm} {b b' : List UInt8} {g g' : List Fix} (h : b = b') (h' : g = g') : EStateM.Result.ok (ε := String) () (wrote a b g) = .ok () (wrote a b' g') := by rw [h, h']

def testBytes (r : UInt8) : List UInt8 := (pushRexRaw #[] true r 0 r |>.push 0x85 |>.push (modrmRegByte r r)).toList
def memBytes (op reg r : UInt8) : List UInt8 := (pushRexRaw #[] false reg 0 r).toList ++ op :: (pushModrmMemRaw #[] reg (Mem.at r 0)).toList
def pushBytes (r : UInt8) : List UInt8 := (if r ≥ 8 then [0x41] else []) ++ [0x50 + (r &&& 7)]
def movBytes (d s : UInt8) : List UInt8 := if d == s then [] else (pushRexRaw #[] true s 0 d |>.push 0x89 |>.push (modrmRegByte s d)).toList

theorem op_threads (mt : UInt32) (n : Nat) (g : Nat → Nat) : Adds ((Op.skipThreads mt n).emit g) [0x48, 0x83, 0x3d, 0, 0, 0, 0, 0, 0x75, (g n).toUInt8] [⟨3, .bss, mt, 1⟩] :=
  (adds_threads mt).bind (f := fun _ => emit2 0x75 (g n).toUInt8) (adds_emit2 _ _)

theorem bytes_threads (mt : UInt32) (n : Nat) : Op.bytes (.skipThreads mt n) = 10 := Adds.size (op_threads mt n _)

theorem op_null (r : UInt8) (n : Nat) (g : Nat → Nat) : Adds ((Op.skipNull r n).emit g) (testBytes r ++ [0x74, (g n).toUInt8]) [] :=
  (adds_test r).bind (f := fun _ => emit2 0x74 (g n).toUInt8) (adds_emit2 _ _)

theorem op_first_inc (r : UInt8) (n m : Nat) (g : Nat → Nat) : Adds ((Op.skipCount false r n m).emit g) (memBytes 0x83 7 r ++ [0, 0x74, (g n).toUInt8]) [] :=
  (adds_mem 0x83 7 r).bind (f := fun _ => do emit 0; emit2 0x74 (g n).toUInt8) ((adds_emit 0).bind (f := fun _ => emit2 0x74 (g n).toUInt8) (adds_emit2 _ _))

theorem op_first_dec (r : UInt8) (n m : Nat) (g : Nat → Nat) : Adds ((Op.skipCount true r n m).emit g) (memBytes 0x83 7 r ++ [1, 0x72, (2 + g n).toUInt8, 0x74, (g m).toUInt8]) [] :=
  (adds_mem 0x83 7 r).bind (f := fun _ => do emit 1; emit2 0x72 (2 + g n).toUInt8; emit2 0x74 (g m).toUInt8) ((adds_emit 1).bind
    (f := fun _ => do emit2 0x72 (2 + g n).toUInt8; emit2 0x74 (g m).toUInt8) ((adds_emit2 _ _).bind (f := fun _ => emit2 0x74 (g m).toUInt8) (adds_emit2 _ _)))

theorem op_locked (r : UInt8) (g : Nat → Nat) : Adds ((Op.countLocked r).emit g) (0xf0 :: memBytes 0xff 0 r) [] :=
  (adds_emit 0xf0).bind (f := fun _ => memOp false [0xff] 0 (Mem.at r 0)) (adds_mem 0xff 0 r)

theorem op_inc (r : UInt8) (g : Nat → Nat) : Adds ((Op.count false r).emit g) (memBytes 0xff 0 r) [] := adds_mem 0xff 0 r
theorem op_dec (r : UInt8) (g : Nat → Nat) : Adds ((Op.count true r).emit g) (memBytes 0xff 1 r) [] := adds_mem 0xff 1 r
theorem op_ret (g : Nat → Nat) : Adds (Op.ret.emit g) [0xc3] [] := adds_emit _
theorem op_push (r : UInt8) (g : Nat → Nat) : Adds ((Op.push r).emit g) (pushBytes r) [] := adds_push r
theorem op_mov (d s : UInt8) (g : Nat → Nat) : Adds ((Op.mov d s).emit g) (movBytes d s) [] := adds_mov d s
theorem op_slow (g : Nat → Nat) : Adds (Op.jumpSlow.emit g) [0xe9, 0, 0, 0, 0] [⟨1, .rt, (rtRcSlow + 1).toUInt32, 0⟩] := adds_rel _ _ _

theorem wrote_labels (a : Asm) (b : List UInt8) (g : List Fix) : (wrote a b g).rtLabels.size = a.rtLabels.size := rfl

theorem emitOps_nil (a : Asm) : emitOps [] a = .ok () a := rfl

def incCode (stubs : RtStubs) (r : UInt8) : AsmM Unit := do
  testRR r r
  let z ← emitJ8 0x74
  memOp false [0x83] 7 (Mem.at r 0)
  emit 0
  let imm ← emitJ8 0x74
  cmpRipI8 true .bss stubs.mtBss 0
  let mt ← emitJ8 0x75
  memOp false [0xff] 0 (Mem.at r 0)
  patchHere [z, imm]
  X86.ret
  patchHere [mt]
  emit 0xf0
  memOp false [0xff] 0 (Mem.at r 0)
  X86.ret

theorem inc_block (stubs : RtStubs) (r : UInt8) (hr : r.toNat < 16) : SameRun (incCode stubs r) (emitOps (rcOps stubs false r)) := by
  intro a size
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · unfold incCode
    rw [run_bind ((show Adds _ (testBytes r) _ from adds_test r) a), run_bind (on_jump a _ _ _), run_bind ((show Adds _ (memBytes _ _ _) _ from adds_mem _ _ _).on a), run_bind ((adds_emit _).on a), run_bind (on_jump a _ _ _),
      run_bind ((adds_threads _).on a), run_bind (on_jump a _ _ _), run_bind ((show Adds _ (memBytes _ _ _) _ from adds_mem _ _ _).on a),
      run_bind (on_two a _ _ _ _), run_bind (adds_ret.on a), run_bind (on_one a _ _ _), run_bind ((adds_emit _).on a), run_bind ((show Adds _ (memBytes _ _ _) _ from adds_mem _ _ _).on a), adds_ret.on a]
  · unfold rcOps
    simp only [Bool.false_eq_true, ite_false, List.cons_append, List.nil_append]
    rw [emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons]
    rw [run_bind (op_null r _ _ a), run_bind ((op_first_inc r _ _ _).on a), run_bind ((op_threads _ _ _).on a), run_bind ((op_inc r _).on a), run_bind ((op_ret _).on a),
      run_bind ((op_locked r _).on a), run_bind ((op_ret _).on a), emitOps_nil]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, bytes_threads]
    refine wrote_same ?_ ?_
    · refine low_reg r hr ?_
      decide +kernel
    · simp only [List.nil_append, List.append_nil, Fix.later, List.cons.injEq, Fix.mk.injEq, and_true]
      refine low_reg r hr ?_
      decide +kernel
  · exact (wrote_labels _ _ _).trans size

def decCode (stubs : RtStubs) (r : UInt8) : AsmM Unit := do
  testRR r r
  let z ← emitJ8 0x74
  memOp false [0x83] 7 (Mem.at r 0)
  emit 1
  let imm ← emitJ8 0x72
  let one ← emitJ8 0x74
  cmpRipI8 true .bss stubs.mtBss 0
  let mt ← emitJ8 0x75
  memOp false [0xff] 1 (Mem.at r 0)
  patchHere [z, imm]
  X86.ret
  patchHere [one, mt]
  push 7
  movRR 7 r
  jmpLabel (rtRcSlow + 1).toUInt32

theorem dec_block (stubs : RtStubs) (r : UInt8) (hr : r.toNat < 16) : SameRun (decCode stubs r) (emitOps (rcOps stubs true r)) := by
  intro a size
  apply Exists.intro
  refine ⟨?_, ?_, ?_⟩
  · unfold decCode
    rw [run_bind ((show Adds _ (testBytes r) _ from adds_test r) a), run_bind (on_jump a _ _ _), run_bind ((show Adds _ (memBytes _ _ _) _ from adds_mem _ _ _).on a), run_bind ((adds_emit _).on a), run_bind (on_jump a _ _ _), run_bind (on_jump a _ _ _),
      run_bind ((adds_threads _).on a), run_bind (on_jump a _ _ _), run_bind ((show Adds _ (memBytes _ _ _) _ from adds_mem _ _ _).on a),
      run_bind (on_two a _ _ _ _), run_bind (adds_ret.on a), run_bind (on_two a _ _ _ _), run_bind ((show Adds _ (pushBytes _) _ from adds_push _).on a), run_bind ((show Adds _ (movBytes _ _) _ from adds_mov _ _).on a)]
    exact (adds_rel _ _ _).on a
  · unfold rcOps
    simp only [ite_true, List.cons_append, List.nil_append]
    rw [emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons, emitOps_cons]
    rw [run_bind (op_null r _ _ a), run_bind ((op_first_dec r _ _ _).on a), run_bind ((op_threads _ _ _).on a), run_bind ((op_dec r _).on a), run_bind ((op_ret _).on a),
      run_bind ((op_push 7 _).on a), run_bind ((op_mov 7 r _).on a), run_bind ((op_slow _).on a), emitOps_nil]
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, bytes_threads]
    refine wrote_same ?_ ?_
    · refine low_reg r hr ?_
      decide +kernel
    · simp only [List.nil_append, List.append_nil, List.cons_append, Fix.later, List.cons.injEq, Fix.mk.injEq, and_true]
      refine low_reg r hr ?_
      decide +kernel
  · exact (wrote_labels _ _ _).trans size

namespace SameRun

theorem bind {x y : AsmM Unit} {f g : Unit → AsmM Unit} (h : SameRun x y) (k : SameRun (f ()) (g ())) : SameRun (x >>= f) (y >>= g) := by
  intro a size
  obtain ⟨b, e, e', size⟩ := h a size
  obtain ⟨c, d, d', size⟩ := k b size
  exact ⟨c, (run_bind e).trans d, (run_bind e').trans d', size⟩

theorem nothing : SameRun (Pure.pure ()) (Pure.pure ()) := fun a size => ⟨a, rfl, rfl, size⟩

theorem label {n : Nat} (h : n < rtLabelCount) : SameRun (X86.label n) (X86.label n) := by
  intro a size
  have : X86.label n a = .ok () { a with rtLabels := aset a.rtLabels n (some (a.base + a.code.size)) } := by
    unfold X86.label
    rw [run_bind (show here a = .ok (a.base + a.code.size) a from rfl)]
    have lt : n < a.rtLabels.size := by rw [size]; exact h
    have set : (modifyGet fun x : Asm => if n < x.rtLabels.size then (true, { x with rtLabels := aset x.rtLabels n (some (a.base + a.code.size)) }) else (false, x) : AsmM Bool) a =
        .ok true { a with rtLabels := aset a.rtLabels n (some (a.base + a.code.size)) } := by
      show (match (if n < a.rtLabels.size then (true, { a with rtLabels := aset a.rtLabels n (some (a.base + a.code.size)) }) else (false, a) : Bool × Asm) with
        | (x, s) => EStateM.Result.ok (ε := String) x s) = _
      rw [ite_eq_left lt]
    rw [run_bind set]
    rfl
  exact ⟨_, this, this, (size_aset _ _ _).trans size⟩

theorem to {x y z : AsmM Unit} (h : SameRun x y) (e : y = z) : SameRun x z := e ▸ h

end SameRun

theorem emitBlocks_append (as bs : List (Nat × List Op)) : emitBlocks (as ++ bs) = emitBlocks as >>= fun _ => emitBlocks bs := by
  unfold emitBlocks
  exact List.forM_append

theorem emitBlocks_one (n : Nat) (ops : List Op) : emitBlocks [(n, ops)] = X86.label n >>= fun _ => emitOps ops := by
  unfold emitBlocks
  simp

theorem same_loop {f : Nat → AsmM (ForInStep PUnit)} {g : Nat → List (Nat × List Op)} : ∀ (is : List Nat),
    (∀ i ∈ is, ∃ x : AsmM Unit, f i = x >>= (fun _ => pure (.yield PUnit.unit)) ∧ SameRun x (emitBlocks (g i))) → SameRun (forIn is PUnit.unit fun i _ => f i) (emitBlocks (is.flatMap g))
  | [], _ => .nothing
  | i :: is, h => by
    obtain ⟨x, e, same⟩ := h i List.mem_cons_self
    rw [List.forIn_cons, List.flatMap_cons, emitBlocks_append, e, bind_assoc]
    refine same.bind ?_
    rw [pure_bind]
    exact same_loop is fun j mem => h j (List.mem_cons_of_mem _ mem)

def ctorCode (stubs : RtStubs) : AsmM Unit := do
  movRR32 2 7
  shrRI 2 16
  movRR32 6 7
  shrRI 6 8
  movzxRR 0xb6 6 6
  movzxRR 0xb6 7 7
  jmpFunc stubs.allocCtor

theorem ctor_block (stubs : RtStubs) : SameRun (ctorCode stubs) (emitOps (ctorOps stubs)) := fun _ size => ⟨_, rfl, rfl, size⟩

def slowCode (stubs : RtStubs) : AsmM Unit := do
  for i in [0:(#[0, 1, 2, 6, 8, 9, 10, 11] : Array UInt8).size] do
    push (arrGetD #[0, 1, 2, 6, 8, 9, 10, 11] i 0)
  movImm64 6 1
  callFunc stubs.dec
  for i in [0:(#[0, 1, 2, 6, 8, 9, 10, 11] : Array UInt8).size] do
    pop (arrGetD #[0, 1, 2, 6, 8, 9, 10, 11] ((#[0, 1, 2, 6, 8, 9, 10, 11] : Array UInt8).size - 1 - i) 0)
  pop 7
  X86.ret

theorem slow_block (stubs : RtStubs) : SameRun (slowCode stubs) (emitOps (slowOps stubs)) := by
  unfold slowCode
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact fun _ size => ⟨_, rfl, rfl, size⟩

theorem all_labels (h : Nat → Option (Nat × List Op)) : (List.range 32).filterMap h = [0, 1].flatMap fun k => (List.range 16).flatMap fun r => (h (k * 16 + r)).toList := by
  have : List.range 32 = [0, 1].flatMap fun k => (List.range 16).map (k * 16 + ·) := by decide
  rw [this, List.filterMap_flatMap]
  congr 1
  funext k
  rw [List.filterMap_map]
  induction List.range 16 with
  | nil => rfl
  | cons r rs ih =>
    rw [List.filterMap_cons, List.flatMap_cons, ← ih]
    show _ = (h (k * 16 + r)).toList ++ _
    cases e : h (k * 16 + r) <;> simp [e]

theorem SameRun.branch {c : Prop} [Decidable c] {x : AsmM Unit} {bs : List (Nat × List Op)} (yes : SameRun x (emitBlocks bs)) :
    SameRun (if c then x else pure ()) (emitBlocks (if c then bs else [])) := by
  split
  · exact yes
  · exact .nothing

theorem helpers_same (stubs : RtStubs) (used : UInt64) : SameRun (emitRtStubs stubs used) (emitBlocks (helperBlocks (martelHelpers (some stubs)) used)) := by
  unfold emitRtStubs helperBlocks
  rw [emitBlocks_append, emitBlocks_append, all_labels, bind_assoc]
  dsimp only
  have slow : SameRun (if (((used >>> 16) &&& 0xffff) != 0) = true then X86.label (rtRcSlow + 1) >>= fun _ => slowCode stubs else Pure.pure ()) (emitBlocks (if ((used >>> 16) &&& 0xffff) != 0 then [(rtRcSlow + 1, (martelHelpers (some stubs)).slow)] else [])) :=
    SameRun.branch (by rw [emitBlocks_one]; exact (SameRun.label (by decide)).bind (slow_block stubs))
  refine SameRun.bind ?_ ?_
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range']
    refine same_loop [0, 1] fun k hk => ?_
    refine ⟨_, rfl, same_loop (List.range 16) fun r hr => ?_⟩
    have hr : r < 16 := List.mem_range.mp hr
    have small : r.toUInt8.toNat = r := Nat.mod_eq_of_lt (by omega)
    have k01 : k = 0 ∨ k = 1 := by simpa using hk
    rcases k01 with rfl | rfl
    · refine ⟨if (used &&& ((1 : UInt64) <<< (0 * 16 + r).toUInt64) != 0) = true then X86.label (rtRc + 0 * 16 + r) >>= fun _ => incCode stubs r.toUInt8 else Pure.pure (), ?_, ?_⟩
      · split
        · unfold incCode
          simp only [bind_assoc, pure_bind]
          rfl
        · rfl
      · split
        · rw [Option.toList_some, emitBlocks_one, Nat.add_assoc]
          refine (SameRun.label (by unfold rtRc rtLabelCount; omega)).bind ?_
          rw [show decide (16 ≤ 0 * 16 + r) = false by simp; omega, show (0 * 16 + r) % 16 = r by omega]
          exact inc_block stubs _ (by omega)
        · exact .nothing
    · refine ⟨if (used &&& ((1 : UInt64) <<< (1 * 16 + r).toUInt64) != 0) = true then X86.label (rtRc + 1 * 16 + r) >>= fun _ => decCode stubs r.toUInt8 else Pure.pure (), ?_, ?_⟩
      · split
        · unfold decCode
          simp only [bind_assoc, pure_bind]
          rfl
        · rfl
      · split
        · rw [Option.toList_some, emitBlocks_one, Nat.add_assoc]
          refine (SameRun.label (by unfold rtRc rtLabelCount; omega)).bind ?_
          rw [show decide (16 ≤ 1 * 16 + r) = true by simp, show (1 * 16 + r) % 16 = r by omega]
          exact dec_block stubs _ (by omega)
        · exact .nothing
  · have ctor : SameRun (X86.label rtActor >>= fun _ => ctorCode stubs) (emitBlocks [(rtActor, (martelHelpers (some stubs)).ctor)]) := by
      rw [emitBlocks_one]; exact (SameRun.label (by decide)).bind (ctor_block stubs)
    split
    · have := ctor.bind (f := fun _ => _) (g := fun _ => _) slow
      unfold ctorCode at this
      simp only [bind_assoc] at this ⊢
      exact this
    · exact slow

theorem emitted_by_martel : EmittedByMartel := by
  refine ⟨fun stubs used a size => ?_, fun rc func ok _ => ⟨fun flags => (writes_entry func _ rc flags).emits, fun pc ops next flags e => (writes_site func rc _ ok pc flags e).emits⟩⟩
  obtain ⟨b, e, e', _⟩ := helpers_same stubs used a size
  exact ⟨b, b, e, e', rfl, rfl, rfl, rfl⟩

end Martel.Semantics
