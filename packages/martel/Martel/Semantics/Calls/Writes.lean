import Martel.Semantics.Calls.Statement

namespace Martel.Semantics

open Martel.Ir Martel.X86 Martel.Emit

structure Agree (a b : Asm) : Prop where
  data : a.code.data = b.code.data
  fixups : a.fixups = b.fixups
  base : a.base = b.base

def Steady (x : AsmM Unit) : Prop := ∀ a b, Agree a b → ∃ a' b', x a = .ok () a' ∧ x b = .ok () b' ∧ Agree a' b'

theorem Steady.pure : Steady (pure ()) := fun a b h => ⟨a, b, rfl, rfl, h⟩

theorem Steady.bind {x : AsmM Unit} {y : Unit → AsmM Unit} (hx : Steady x) (hy : Steady (y ())) : Steady (x >>= y) := by
  intro a b h
  obtain ⟨a1, b1, ea, eb, h1⟩ := hx a b h
  obtain ⟨a2, b2, ea2, eb2, h2⟩ := hy a1 b1 h1
  refine ⟨a2, b2, ?_, ?_, h2⟩
  · show EStateM.bind x y a = _
    unfold EStateM.bind
    rw [ea]
    exact ea2
  · show EStateM.bind x y b = _
    unfold EStateM.bind
    rw [eb]
    exact eb2

theorem Steady.ite {c : Prop} [Decidable c] {x y : AsmM Unit} (hx : Steady x) (hy : Steady y) : Steady (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem steady_modCode (f : Array UInt8 → Array UInt8) : Steady (modCode f) := by
  rintro ⟨⟨d⟩, _⟩ ⟨⟨d'⟩, _⟩ ⟨h, h2, h3⟩
  cases h
  exact ⟨_, _, rfl, rfl, rfl, h2, h3⟩

theorem steady_code {f : ByteBuf → ByteBuf} (g : ∀ x y, x.data = y.data → (f x).data = (f y).data) : Steady (modify fun a => { a with code := f a.code }) := by
  intro a b h
  exact ⟨_, _, rfl, rfl, g _ _ h.data, h.fixups, h.base⟩

theorem ByteBuf.eq_of_data {x y : ByteBuf} (h : x.data = y.data) : x = y := by cases x; cases y; cases h; rfl

theorem steady_any (f : ByteBuf → ByteBuf) : Steady (modify fun a => { a with code := f a.code }) :=
  steady_code fun _ _ h => by rw [ByteBuf.eq_of_data h]

theorem steady_emit (v : UInt8) : Steady (emit v) := steady_any (·.push v)
theorem steady_emitList (v : List UInt8) : Steady (emitList v) := steady_any (·.pushList v)
theorem steady_emit2 (x y : UInt8) : Steady (emit2 x y) := steady_any fun c => ⟨c.data.push x |>.push y⟩
theorem steady_emitI32 (v : Int) : Steady (emitI32 v) := steady_any (·.pushU32 (toU32 v))
theorem steady_rex (w : Bool) (r x b : UInt8) : Steady (rex w r x b) := by
  unfold rex
  exact .ite (steady_emit _) .pure
theorem steady_rexForce (w : Bool) (r x b : UInt8) : Steady (rexForce w r x b) := steady_emit _
theorem steady_modrmReg (r m : UInt8) : Steady (modrmReg r m) := steady_emit _

theorem steady_rel (op : UInt8) (kind : FixKind) (val : UInt32) : Steady (emitRel32Op1 op kind val) := by
  rintro ⟨⟨d⟩, _⟩ ⟨⟨d'⟩, _⟩ ⟨h, h2, h3⟩
  cases h
  cases h2
  cases h3
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

def Op.plain : Op → Bool
  | .skipNull .. | .skipCount .. | .skipThreads .. => false
  | _ => true

theorem steady_aluRI (e d : UInt8) (n : Int) : Steady (aluRI e d n) := steady_modCode _

theorem steady_op {op : Op} (h : op.plain = true) (g : Nat → Nat) : Steady (op.emit g) := by
  cases op with
  | mov d s => exact .ite .pure (steady_modCode _)
  | const d v => unfold Op.emit movImmI64; exact steady_modCode _
  | load d b off => unfold Op.emit movRM64 memOp1; exact steady_modCode _
  | store b off s => unfold Op.emit movMR64 memOp1; exact steady_modCode _
  | lea d b off => unfold Op.emit leaM memOp1; exact steady_modCode _
  | push r => unfold Op.emit X86.push; exact steady_modCode _
  | pop r => unfold Op.emit X86.pop; exact steady_modCode _
  | grow n => exact .ite ((steady_rex _ _ _ _).bind ((steady_emit _).bind (steady_modrmReg _ _))) (.ite (steady_aluRI _ _ _) .pure)
  | shrink n => exact .ite ((steady_rex _ _ _ _).bind ((steady_emit _).bind (steady_modrmReg _ _))) (.ite (steady_aluRI _ _ _) .pure)
  | round => exact steady_aluRI _ _ _
  | call f => exact steady_rel _ _ _
  | callAt r =>
    unfold Op.emit callR
    by_cases h : r ≥ 8
    · simp only [h, ite_true]; exact (steady_emit _).bind ((steady_emit _).bind (steady_modrmReg _ _))
    · simp only [h, ite_false]; exact ((steady_emit _).bind (steady_modrmReg _ _))
  | jump f => exact steady_rel _ _ _
  | ret => exact steady_emit _
  | callRc u dec r =>
    have test : Steady (testRI r 1) := by
      unfold testRI
      rw [ite_eq_left (by decide)]
      refine .ite (steady_emit2 _ _) ?_
      by_cases h : r ≥ 4
      · simp only [h, ite_true]; exact (steady_rexForce _ _ _ _).bind ((steady_emit _).bind ((steady_modrmReg _ _).bind (steady_emit _)))
      · simp only [h, ite_false]; exact ((steady_emit _).bind ((steady_modrmReg _ _).bind (steady_emit _)))
    unfold Op.emit
    cases u with
    | true => exact test.bind ((steady_emitList _).bind (steady_rel _ _ _))
    | false => exact steady_rel _ _ _
  | callCtor => exact steady_rel _ _ _
  | skipNull => cases h
  | skipCount => cases h
  | skipThreads => cases h
  | count d r => unfold Op.emit memOp; exact steady_modCode _
  | countLocked r => exact (steady_emit _).bind (steady_modCode _)
  | jumpSlow => exact steady_rel _ _ _
  | low32 d s => unfold Op.emit movRR32; exact steady_modCode _
  | shiftRight r n =>
    unfold Op.emit shrRI shiftRI
    refine (steady_rex _ _ _ _).bind (.ite ?_ ?_)
    · exact (steady_emit _).bind (steady_modrmReg _ _)
    · exact (steady_emit _).bind ((steady_modrmReg _ _).bind (steady_emit _))
  | lowByte d s =>
    unfold Op.emit movzxRR
    by_cases h : (d ≥ 8 || ((0xb6 : UInt8) == 0xb6 && s ≥ 4) || s ≥ 8) = true
    · simp only [h, ite_true]; exact (steady_rexForce _ _ _ _).bind ((steady_emit2 _ _).bind (steady_modrmReg _ _))
    · simp only [h]; exact ((steady_emit2 _ _).bind (steady_modrmReg _ _))

theorem plain_emit {op : Op} (h : op.plain = true) (g g' : Nat → Nat) : op.emit g = op.emit g' := by
  cases op <;> first | rfl | cases h

structure Writes {α : Type} (x : AsmM α) (ops : List Op) (Q : α → Prop) : Prop where
  plain : ops.all Op.plain = true
  runs : ∀ a b, Agree a b → ∃ v a' b', x a = .ok v a' ∧ emitOps ops b = .ok () b' ∧ Agree a' b' ∧ Q v

namespace Writes

variable {α β : Type}

theorem emits {x : AsmM α} {ops : List Op} {Q : α → Prop} (h : Writes x ops Q) : Emits x ops Q := by
  intro a
  obtain ⟨v, a', b', e, e', ag, q⟩ := h.runs a a ⟨rfl, rfl, rfl⟩
  exact ⟨v, a', b', e, e', ag.data, ag.fixups, ag.base, q⟩

theorem pure {v : α} {Q : α → Prop} (q : Q v) : Writes (Pure.pure v) [] Q := ⟨rfl, fun a b h => ⟨v, a, b, rfl, rfl, h, q⟩⟩

theorem append_ok : ∀ {as bs : List Op} {b b' : Asm}, as.all Op.plain = true → emitOps as b = .ok () b' → emitOps (as ++ bs) b = emitOps bs b'
  | [], _, _, _, _, h => by cases h; rfl
  | op :: as, bs, b, b', p, h => by
    rw [List.all_cons, Bool.and_eq_true] at p
    rw [List.cons_append]
    change EStateM.bind (op.emit fun n => ((as.take n).map Op.bytes).sum) (fun _ => emitOps as) b = _ at h
    change EStateM.bind (op.emit fun n => (((as ++ bs).take n).map Op.bytes).sum) (fun _ => emitOps (as ++ bs)) b = _
    unfold EStateM.bind at *
    rw [plain_emit p.1 _ fun n => ((as.take n).map Op.bytes).sum]
    split at h
    · exact append_ok p.2 h
    · cases h

theorem bind {x : AsmM α} {f : α → AsmM β} {as bs : List Op} {P : α → Prop} {Q : β → Prop} (hx : Writes x as P) (hf : ∀ v, P v → Writes (f v) bs Q)
    (inh : ∃ v, P v) : Writes (x >>= f) (as ++ bs) Q := by
  obtain ⟨v0, p0⟩ := inh
  refine ⟨by rw [List.all_append, hx.plain, (hf v0 p0).plain]; rfl, fun a b h => ?_⟩
  obtain ⟨v, a1, b1, e, e', ag, p⟩ := hx.runs a b h
  obtain ⟨w, a2, b2, f1, f1', ag2, q⟩ := (hf v p).runs a1 b1 ag
  refine ⟨w, a2, b2, ?_, (append_ok hx.plain e').trans f1', ag2, q⟩
  show EStateM.bind x f a = _
  unfold EStateM.bind
  rw [e]
  exact f1

theorem gives {x : AsmM α} {ops : List Op} {Q : α → Prop} (h : Writes x ops Q) : ∃ v, Q v := by
  obtain ⟨v, _, _, _, _, _, q⟩ := h.runs (Asm.new 0 0) (Asm.new 0 0) ⟨rfl, rfl, rfl⟩
  exact ⟨v, q⟩

theorem andThen {x : AsmM α} {f : α → AsmM β} {as bs : List Op} {P : α → Prop} {Q : β → Prop} (hx : Writes x as P) (hf : ∀ v, P v → Writes (f v) bs Q) :
    Writes (x >>= f) (as ++ bs) Q := bind hx hf hx.gives

theorem cast {x : AsmM α} {as bs : List Op} {Q : α → Prop} (e : as = bs) (h : Writes x as Q) : Writes x bs Q := e ▸ h

theorem mono {x : AsmM α} {ops : List Op} {P Q : α → Prop} (h : Writes x ops P) (pq : ∀ v, P v → Q v) : Writes x ops Q :=
  ⟨h.plain, fun a b ag => by
    obtain ⟨v, a', b', e, e', ag', p⟩ := h.runs a b ag
    exact ⟨v, a', b', e, e', ag', pq v p⟩⟩

theorem op (o : Op) (p : o.plain = true) : Writes (o.emit fun _ => 0) [o] (fun _ => True) := by
  refine ⟨by simp [p], fun a b h => ?_⟩
  obtain ⟨a', b', e, e', ag⟩ := steady_op p (fun _ => 0) a b h
  refine ⟨(), a', b', e, ?_, ag, trivial⟩
  unfold emitOps
  change EStateM.bind _ _ b = _
  unfold EStateM.bind
  rw [plain_emit p _ fun _ => 0, e']
  rfl

theorem nothing {x : AsmM Unit} {Q : Unit → Prop} (e : x = Pure.pure ()) (q : Q ()) : Writes x [] Q := e ▸ pure q

theorem loop {f : Nat → β → AsmM (ForInStep β)} {ops : Nat → List Op} {I : Nat → β → Prop} : ∀ (n s : Nat) (init : β),
    (∀ i v, s ≤ i → i < s + n → I i v → Writes (f i v) (ops i) fun r => ∃ v', r = .yield v' ∧ I (i + 1) v') → I s init →
    Writes (forIn (List.range' s n) init f) ((List.range' s n).flatMap ops) (I (s + n))
  | 0, s, init, _, start => pure start
  | n + 1, s, init, step, start => by
    rw [List.range'_succ, List.forIn_cons, List.flatMap_cons]
    refine (step s init (Nat.le_refl _) (by omega) start).andThen ?_
    rintro _ ⟨v', rfl, next⟩
    rw [show s + (n + 1) = s + 1 + n by omega]
    exact loop n (s + 1) v' (fun i v lo hi => step i v (by omega) (by omega)) next

theorem range {f : Nat → β → AsmM (ForInStep β)} {ops : Nat → List Op} (I : Nat → β → Prop) {n : Nat} {init : β}
    (step : ∀ i v, i < n → I i v → Writes (f i v) (ops i) fun r => ∃ v', r = .yield v' ∧ I (i + 1) v') (start : I 0 init) :
    Writes (forIn [0:n] init f) ((List.range n).flatMap ops) (I n) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', show Std.Legacy.Range.size [0:n] = n by simp [Std.Legacy.Range.size], List.range_eq_range']
  have := loop n 0 init (fun i v _ hi => step i v (by omega)) start
  rw [Nat.zero_add] at this
  exact this

theorem gather {f : Nat → β → AsmM (ForInStep β)} (I : Nat → β → Prop) {n : Nat} {init : β}
    (step : ∀ i v, i < n → I i v → ∃ v', f i v = Pure.pure (.yield v') ∧ I (i + 1) v') (start : I 0 init) : Writes (forIn [0:n] init f) [] (I n) := by
  refine cast ?_ (range (ops := fun _ => []) I (fun i v hi h => ?_) start)
  · simp
  · obtain ⟨v', e, next⟩ := step i v hi h
    rw [e]
    exact pure ⟨v', rfl, next⟩

theorem each {f : Nat → PUnit → AsmM (ForInStep PUnit)} {ops : Nat → List Op} {n : Nat}
    (step : ∀ i, i < n → Writes (f i ⟨⟩) (ops i) fun r => r = .yield ⟨⟩) : Writes (forIn [0:n] ⟨⟩ f) ((List.range n).flatMap ops) fun _ => True :=
  range (fun _ _ => True) (fun i _ hi _ => (step i hi).mono fun _ e => ⟨⟨⟩, e, trivial⟩) trivial

end Writes

theorem flat_range {α : Type} (xs : Array α) (d : α) (g : α → List Op) : ((List.range xs.size).flatMap fun i => g (arrGetD xs i d)) = xs.toList.flatMap g := by
  have : (List.range xs.size).map (fun i => arrGetD xs i d) = xs.toList := by
    refine List.ext_getElem (by simp) fun i h h' => ?_
    have h' : i < xs.size := by simpa using h'
    simp [arrGetD, h']
  rw [← this, List.flatMap_map]

theorem flat_single {α : Type} (xs : List α) (g : α → Op) : (xs.flatMap fun x => [g x]) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, ih]; rfl

theorem flat_reverse {α : Type} (xs : Array α) (d : α) (g : α → Op) :
    ((List.range xs.size).flatMap fun k => [g (arrGetD xs (xs.size - 1 - k) d)]) = xs.toList.reverse.map g := by
  rw [flat_single]
  refine List.ext_getElem (by simp) fun i h h' => ?_
  have h : i < xs.size := by simpa using h
  have : xs.size - 1 - i < xs.size := by omega
  simp [arrGetD, this]

end Martel.Semantics
