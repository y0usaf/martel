import Martel.RtAlloc
import Martel.Semantics.Instr

namespace Martel.Semantics.Heap

open Martel.Ir Martel.LeanIr Martel.Semantics

def straight (p : Program) (m : Memory) : List Inst → ReadReg → Eval ReadReg
  | [], read => pure read
  | inst :: rest, read => do
    match ← eval p m 0 #[] read inst with
    | .write dst value => straight p m rest fun v => if v == dst then pure value else read v
    | _ => throw .badOperand

theorem straight_append (p : Program) (m : Memory) (more : List Inst) : ∀ (insts : List Inst) (read after : ReadReg),
    straight p m insts read = .ok after → straight p m (insts ++ more) read = straight p m more after
  | [], read, after, h => by cases h; rfl
  | inst :: rest, read, after, h => by
    simp only [straight, List.cons_append, bind, Except.bind] at h ⊢
    split at h
    · cases h
    · split at h
      · exact straight_append p m more rest _ _ h
      · cases h

structure Leaves (b : IrBld) (read : ReadReg) (code : BldM VReg) (made : Nat) (answer : Word) (p : Program) (m : Memory)
    (insts : List Inst) (after : ReadReg) : Prop where
  emits : (code b).2.insts.toList = b.insts.toList ++ insts
  size : (code b).2.vregClasses.size = b.vregClasses.size + made
  fresh : (code b).1.idx < b.vregClasses.size + made
  runs : straight p m insts read = .ok after
  answers : after (code b).1 = .ok (.word answer)
  keeps : ∀ v : VReg, v.idx < b.vregClasses.size → after v = read v

def Computes (b : IrBld) (read : ReadReg) (code : BldM VReg) (made : Nat) (answer : Word) : Prop :=
  ∀ p m, ∃ insts after, Leaves b read code made answer p m insts after

def Holds (b : IrBld) (read : ReadReg) (v : VReg) (w : Word) : Prop :=
  v.idx < b.vregClasses.size ∧ read v = .ok (.word w)

theorem Computes.bind {b : IrBld} {read : ReadReg} {code : BldM VReg} {next : VReg → BldM VReg} {made more : Nat} {w answer : Word}
    (first : Computes b read code made w)
    (then_ : ∀ (b' : IrBld) (after : ReadReg) (v : VReg), b'.vregClasses.size = b.vregClasses.size + made → Holds b' after v w →
      (∀ u x, Holds b read u x → Holds b' after u x) → Computes b' after (next v) more answer) :
    Computes b read (code >>= next) (made + more) answer := by
  intro p m
  obtain ⟨insts, after, h⟩ := first p m
  obtain ⟨insts', after', h'⟩ := then_ (code b).2 after (code b).1 h.size ⟨by have := h.fresh; have := h.size; omega, h.answers⟩
    (fun u x hu => ⟨by have := hu.1; have := h.size; omega, by rw [h.keeps u hu.1]; exact hu.2⟩) p m
  have same : (code >>= next) b = next (code b).1 (code b).2 := rfl
  refine ⟨insts ++ insts', after', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same, h'.emits, h.emits, List.append_assoc]
  · rw [same, h'.size, h.size]; omega
  · rw [same]; have := h'.fresh; have := h.size; omega
  · rw [straight_append p m insts' insts read after h.runs, h'.runs]
  · rw [same]; exact h'.answers
  · intro v hv; rw [h'.keeps v (by have := h.size; omega), h.keeps v hv]

theorem withDst_computes {b : IrBld} {read : ReadReg} {mk : VReg → Inst} {w : Word} (room : b.vregClasses.size < 4294967296)
    (h : ∀ p m dst, eval p m 0 #[] read (mk dst) = .ok (.write dst (.word w))) :
    Computes b read (Bld.withDst mk) 1 w := by
  intro p m
  have id : (UInt32.ofNat b.vregClasses.size).toNat = b.vregClasses.size := by simp [UInt32.toNat_ofNat']; omega
  refine ⟨[mk ⟨b.vregClasses.size.toUInt32⟩], fun v => if v == ⟨b.vregClasses.size.toUInt32⟩ then pure (.word w) else read v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    simp [Bld.withDst, Bld.allocI64, Bld.alloc, Bld.emit, Bind.bind, StateT.bind, pure, StateT.pure]
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    simp [Bld.withDst, Bld.allocI64, Bld.alloc, Bld.emit, Bind.bind, StateT.bind, pure, StateT.pure]
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    show (UInt32.ofNat vc.size).toNat < vc.size + 1
    simp only at id; omega
  · simp [straight, h, Bind.bind, Except.bind]; rfl
  · obtain ⟨vc, vt, ins, ld, ca, sb, nl, cd⟩ := b
    show (if (⟨vc.size.toUInt32⟩ : VReg) == ⟨vc.size.toUInt32⟩ then _ else _) = _
    simp [BEq.beq, pure, Except.pure]
  · intro v hv
    have : (v == (⟨b.vregClasses.size.toUInt32⟩ : VReg)) = false := by
      show (v.id == _) = false
      apply beq_false_of_ne
      intro e
      have : v.id.toNat = b.vregClasses.size := by rw [e]; exact id
      have : v.id.toNat < b.vregClasses.size := hv
      omega
    simp [this]

theorem const_computes {b : IrBld} {read : ReadReg} (n : Int) (room : b.vregClasses.size < 4294967296) :
    Computes b read (Bld.cI64 n) 1 (I64.ofInt n).bits := withDst_computes room fun _ _ _ => rfl

theorem const_word_computes {b : IrBld} {read : ReadReg} (n : Word) (room : b.vregClasses.size < 4294967296) :
    Computes b read (Bld.cU64 n) 1 n := withDst_computes room fun _ _ _ => rfl

theorem ibin_computes {b : IrBld} {read : ReadReg} {op : IBinOp} {x y : VReg} {v w r : Word} (room : b.vregClasses.size < 4294967296)
    (hx : Holds b read x v) (hy : Holds b read y w) (h : ∀ fl, binary fl op v w = some r) :
    Computes b read (Bld.ibin op x y) 1 r :=
  withDst_computes room fun p _ _ => by simp [eval, readWord, hx.2, hy.2, h, Bind.bind, Except.bind, pure, Except.pure]

theorem ibinImm_computes {b : IrBld} {read : ReadReg} {op : IBinOp} {x : VReg} {v r : Word} (n : Int) (room : b.vregClasses.size < 4294967296)
    (hx : Holds b read x v) (ok : takesImmediate op = true) (h : ∀ fl, binary fl op v (immWord (I32.ofInt n)) = some r) :
    Computes b read (Bld.ibinImm op x n) 1 r :=
  withDst_computes room fun p _ _ => by simp [eval, readWord, hx.2, h, ok, Bind.bind, Except.bind, pure, Except.pure]

def spanBits (units bit : Word) : Word := ((0xffffffffffffffff : Word) >>> ((64 - units) &&& 63)) <<< (bit &&& 63)

theorem emitSpanBits_computes {b : IrBld} {read : ReadReg} {units bit : VReg} {n k : Word} (room : b.vregClasses.size + 8 < 4294967296)
    (hu : Holds b read units n) (hb : Holds b read bit k) : Computes b read (emitSpanBits units bit) 5 (spanBits n k) :=
  (const_computes 64 (by omega)).bind (more := 4) fun _ _ _ s1 h1 k1 =>
  (ibin_computes (by omega) h1 (k1 _ _ hu) fun _ => rfl).bind (more := 3) fun _ _ _ s2 h2 k2 =>
  (const_computes (-1) (by omega)).bind (more := 2) fun _ _ _ s3 h3 k3 =>
  (ibin_computes (by omega) h3 (k3 _ _ h2) fun _ => rfl).bind (more := 1) fun _ _ _ s4 h4 k4 =>
  ibin_computes (by omega) h4 (k4 _ _ (k3 _ _ (k2 _ _ (k1 _ _ hb)))) fun _ => rfl

def wholePages (op : Word → Word → Word) (w : Word) : Word :=
  let two := op w (w >>> 1)
  let pages := op two (two >>> 2) &&& 0x1111111111111111
  let pairs := pages ||| pages <<< 1
  pairs ||| pairs <<< 2

theorem emitWholePages_computes {b : IrBld} {read : ReadReg} {bits : VReg} {w : Word} {op : IBinOp} {f : Word → Word → Word}
    (room : b.vregClasses.size + 16 < 4294967296) (hw : Holds b read bits w) (hop : ∀ fl x y, binary fl op x y = some (f x y)) :
    Computes b read (emitWholePages bits op) 10 (wholePages f w) :=
  (ibinImm_computes 1 (by omega) hw rfl fun _ => rfl).bind (more := 9) fun _ _ _ s1 h1 k1 =>
  (ibin_computes (by omega) (k1 _ _ hw) h1 fun _ => hop ..).bind (more := 8) fun _ _ _ s2 h2 k2 =>
  (ibinImm_computes 2 (by omega) h2 rfl fun _ => rfl).bind (more := 7) fun _ _ _ s3 h3 k3 =>
  (ibin_computes (by omega) (k3 _ _ h2) h3 fun _ => hop ..).bind (more := 6) fun _ _ _ s4 h4 k4 =>
  (const_word_computes 0x1111111111111111 (by omega)).bind (more := 5) fun _ _ _ s5 h5 k5 =>
  (ibin_computes (by omega) (k5 _ _ h4) h5 fun _ => rfl).bind (more := 4) fun _ _ _ s6 h6 k6 =>
  (ibinImm_computes 1 (by omega) h6 rfl fun _ => rfl).bind (more := 3) fun _ _ _ s7 h7 k7 =>
  (ibin_computes (by omega) (k7 _ _ h6) h7 fun _ => rfl).bind (more := 2) fun _ _ _ s8 h8 _ =>
  (ibinImm_computes 2 (by omega) h8 rfl fun _ => rfl).bind (more := 1) fun _ _ _ s9 h9 k9 =>
  ibin_computes (by omega) (k9 _ _ h8) h9 fun _ => rfl

def spare (used touched : Word) : Word :=
  wholePages (· &&& ·) (used ^^^ 0xffffffffffffffff) &&& wholePages (· ||| ·) touched

theorem emitSpare_computes {b : IrBld} {read : ReadReg} {used touched : VReg} {u t : Word}
    (room : b.vregClasses.size + 40 < 4294967296) (hu : Holds b read used u) (ht : Holds b read touched t) :
    Computes b read (emitSpare used touched) 22 (spare u t) :=
  (ibinImm_computes (-1) (by omega) hu rfl fun _ => rfl).bind (more := 21) fun _ _ _ s1 h1 k1 =>
  (emitWholePages_computes (by omega) h1 fun _ _ _ => rfl).bind (more := 11) fun _ _ _ s2 h2 k2 =>
  (emitWholePages_computes (by omega) (k2 _ _ (k1 _ _ ht)) fun _ _ _ => rfl).bind (more := 1) fun _ _ _ s3 h3 k3 =>
  ibin_computes (by omega) (k3 _ _ h2) h3 fun _ => rfl

def isSet (w : Word) (i : Nat) : Bool := w.toBitVec.getLsbD i

theorem isSet_and (x y : Word) (i : Nat) : isSet (x &&& y) i = (isSet x i && isSet y i) := by simp [isSet]

theorem isSet_or (x y : Word) (i : Nat) : isSet (x ||| y) i = (isSet x i || isSet y i) := by simp [isSet]

theorem isSet_not (x : Word) (i : Nat) (h : i < 64) : isSet (x ^^^ 0xffffffffffffffff) i = !isSet x i := by
  have ones : ∀ i, i < 64 → (0xffffffffffffffff : BitVec 64).getLsbD i = true := by decide
  simp only [isSet, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  rw [show (0xffffffffffffffff : Word).toBitVec = 0xffffffffffffffff from rfl, ones i h, Bool.xor_true]

theorem isSet_firsts : ∀ i, i < 64 → isSet 0x1111111111111111 i = decide (i % 4 = 0) := by decide

theorem isSet_right (x : Word) (i : Nat) : isSet (x >>> 1) i = isSet x (1 + i) ∧ isSet (x >>> 2) i = isSet x (2 + i) := by
  simp [isSet]

theorem isSet_left (x : Word) (i : Nat) (h : i < 64) :
    isSet (x <<< 1) i = (decide (1 ≤ i) && isSet x (i - 1)) ∧ isSet (x <<< 2) i = (decide (2 ≤ i) && isSet x (i - 2)) := by
  constructor
  · by_cases k : i = 0
    · subst k; simp [isSet]
    · simp [isSet, h, k, show 1 ≤ i by omega, show i - 1 < 64 by omega]
  · by_cases k : i < 2
    · simp [isSet, k, show ¬ 2 ≤ i by omega]
    · simp [isSet, h, k, show 2 ≤ i by omega, show i - 2 < 64 by omega]

theorem wholePages_isSet (f : Word → Word → Word) (g : Bool → Bool → Bool)
    (hf : ∀ x y i, isSet (f x y) i = g (isSet x i) (isSet y i)) (w : Word) (q r : Nat) (hq : q < 16) (hr : r < 4) :
    isSet (wholePages f w) (4 * q + r) =
      g (g (isSet w (4 * q)) (isSet w (4 * q + 1))) (g (isSet w (4 * q + 2)) (isSet w (4 * q + 3))) := by
  let pages := f (f w (w >>> 1)) (f w (w >>> 1) >>> 2) &&& 0x1111111111111111
  have low (j : Nat) (hj : j < 64) (h : j % 4 ≠ 0) : isSet pages j = false := by
    simp only [pages, isSet_and, isSet_firsts j hj, h, decide_false, Bool.and_false]
  have first : isSet pages (4 * q) =
      g (g (isSet w (4 * q)) (isSet w (4 * q + 1))) (g (isSet w (4 * q + 2)) (isSet w (4 * q + 3))) := by
    simp only [pages, isSet_and, isSet_firsts (4 * q) (by omega), show 4 * q % 4 = 0 by omega, decide_true, Bool.and_true, hf, (isSet_right _ _).1, (isSet_right _ _).2]
    rw [Nat.add_comm 1 (4 * q), Nat.add_comm 2 (4 * q), show 1 + (4 * q + 2) = 4 * q + 3 by omega]
  rw [← first]
  show isSet ((pages ||| pages <<< 1) ||| (pages ||| pages <<< 1) <<< 2) (4 * q + r) = _
  rw [isSet_or, (isSet_left _ _ (by omega)).2, isSet_or, isSet_or, (isSet_left _ _ (by omega)).1, (isSet_left _ _ (by omega)).1]
  have under (k : Nat) (h1 : 1 ≤ k) (h3 : k ≤ 3) (h : k ≤ 4 * q) : isSet pages (4 * q - k) = false := low _ (by omega) (by omega)
  have over (k : Nat) (h1 : 1 ≤ k) (h3 : k ≤ 3) : isSet pages (4 * q + k) = false := low _ (by omega) (by omega)
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  by_cases z : q = 0
  · subst z
    have o1 := over 1 (by omega) (by omega)
    have o2 := over 2 (by omega) (by omega)
    have o3 := over 3 (by omega) (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at o1 o2 o3
    rcases cases with e | e | e | e <;> subst e <;> simp [o1, o2, o3]
  · have o1 := over 1 (by omega) (by omega)
    have o2 := over 2 (by omega) (by omega)
    have o3 := over 3 (by omega) (by omega)
    have u1 := under 1 (by omega) (by omega) (by omega)
    have u2 := under 2 (by omega) (by omega) (by omega)
    have u3 := under 3 (by omega) (by omega) (by omega)
    rcases cases with e | e | e | e <;> subst e <;> simp [Nat.sub_sub, o1, o2, o3, u1, u2, u3]

theorem spare_isSet (used touched : Word) (q r : Nat) (hq : q < 16) (hr : r < 4) : isSet (spare used touched) (4 * q + r) =
    ((!isSet used (4 * q) && !isSet used (4 * q + 1)) && (!isSet used (4 * q + 2) && !isSet used (4 * q + 3)) &&
      ((isSet touched (4 * q) || isSet touched (4 * q + 1)) || (isSet touched (4 * q + 2) || isSet touched (4 * q + 3)))) := by
  rw [spare, isSet_and, wholePages_isSet _ _ isSet_and _ q r hq hr, wholePages_isSet _ _ isSet_or _ q r hq hr,
    isSet_not _ _ (by omega), isSet_not _ _ (by omega), isSet_not _ _ (by omega), isSet_not _ _ (by omega)]

theorem spanBits_isSet (units bit i : Nat) (h1 : 1 ≤ units) (h : bit + units ≤ 64) (hi : i < 64) :
    isSet (spanBits (UInt64.ofNat units) (UInt64.ofNat bit)) i = decide (bit ≤ i ∧ i < bit + units) := by
  have wide : (((64 : Word) - UInt64.ofNat units) &&& 63).toNat = 64 - units := by
    have : ((64 : Word) - UInt64.ofNat units).toNat = 64 - units := by
      rw [UInt64.toNat_sub_of_le] <;> simp [UInt64.le_iff_toNat_le] <;> omega
    rw [UInt64.toNat_and, this, show (63 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have near : (UInt64.ofNat bit &&& 63).toNat = bit := by
    rw [UInt64.toNat_and, show (63 : Word).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp; omega
  have ones : ∀ j, (0xffffffffffffffff : BitVec 64).getLsbD j = decide (j < 64) := fun j => by
    by_cases hj : j < 64
    · rw [(show ∀ j, j < 64 → (0xffffffffffffffff : BitVec 64).getLsbD j = true by decide) j hj, decide_eq_true hj]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false hj]
  have all : (0xffffffffffffffff : Word).toBitVec = 0xffffffffffffffff := rfl
  simp only [isSet, spanBits, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, all]
  rw [BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_umod, BitVec.toNat_umod]
  simp only [UInt64.toNat_toBitVec]
  rw [near, wide]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, ones, show (64 : BitVec 64).toNat = 64 from rfl]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega

end Martel.Semantics.Heap
