import Martel.Semantics.Calls.Match

namespace Martel.Semantics

open Martel.Ir

inductive Pairs {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pairs R [] []
  | cons {x y xs ys} : R x y → Pairs R xs ys → Pairs R (x :: xs) (y :: ys)

namespace Pairs

variable {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}

theorem get {xs ys} (p : Pairs R xs ys) : xs.length = ys.length ∧ ∀ i, ∀ hx : i < xs.length, ∀ hy : i < ys.length, R xs[i] ys[i] := by
  induction p with
  | nil => exact ⟨rfl, fun _ hx => absurd hx (by simp)⟩
  | cons h _ ih =>
    refine ⟨by simp [ih.1], fun i hx hy => ?_⟩
    cases i with
    | zero => exact h
    | succ i => exact ih.2 i (by simpa using hx) (by simpa using hy)

theorem of_get : ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (∀ i, ∀ hx : i < xs.length, ∀ hy : i < ys.length, R xs[i] ys[i]) → Pairs R xs ys
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, n, h => .cons (h 0 (by simp) (by simp)) (of_get (by simpa using n) fun i hx hy => h (i + 1) (by simpa using hx) (by simpa using hy))

theorem append {xs ys xs' ys'} (p : Pairs R xs ys) (q : Pairs R xs' ys') : Pairs R (xs ++ xs') (ys ++ ys') := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h ih

theorem flatMap {xs ys} {f : α → List γ} {g : β → List δ} (p : Pairs R xs ys) (h : ∀ x ∈ xs, ∀ y ∈ ys, R x y → Pairs S (f x) (g y)) :
    Pairs S (xs.flatMap f) (ys.flatMap g) := by
  induction p with
  | nil => exact .nil
  | cons r _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) r).append
      (ih fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

end Pairs

theorem Matches.pairs {m w : Memory} (e : Matches m w) : Pairs (Alike m.Live) m.regions.toList w.regions.toList :=
  .of_get e.count fun i hx hy => e.regions i hx hy

theorem Matches.rebuild {m w m' w' : Memory} (e : Matches m w) (left : Sound m') (right : Sound w')
    (kept : m'.stackLow = m.stackLow ∧ m'.stackHigh = m.stackHigh ∧ m'.frames = m.frames)
    (kept' : w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh ∧ w'.frames = w.frames)
    (pairs : Pairs (Alike m.Live) m'.regions.toList w'.regions.toList) : Matches m' w' where
  left
  right
  low := by rw [kept.1, kept'.1, e.low]
  high := by rw [kept.2.1, kept'.2.1, e.high]
  frames := by rw [kept.2.2, kept'.2.2, e.frames]
  count := pairs.get.1
  regions i hm hw := by
    have : m'.Live = m.Live := by
      funext a
      unfold Memory.Live Memory.InStack
      rw [kept.1, kept.2.1, kept.2.2]
    rw [this]
    exact pairs.get.2 i hm hw

theorem same_stack_bytes {w w' : Memory} (s : Sound w) (s' : Sound w')
    (kept : ∀ r ∈ w.regions, r.base = w.stackLow → r.size = w.stackHigh - w.stackLow → r ∈ w'.regions) :
    ∀ a, w.InStack a → w'.byte a = w.byte a := by
  intro a ina
  obtain ⟨r, mem, base, size, _⟩ := s.stack
  obtain ⟨i, h, e⟩ := Array.mem_iff_getElem.mp mem
  obtain ⟨j, h', e'⟩ := Array.mem_iff_getElem.mp (kept r mem base size)
  have c : r.covers a 1 = true := by
    rw [Region.covers_iff]
    unfold Memory.InStack at ina
    omega
  rw [s.tidy.byte h (e ▸ c), s'.tidy.byte h' (e' ▸ c), e, e']

theorem overlaps_shape {r s : Region} (h : SameShape r s) (b n : Nat) : r.overlaps b n = s.overlaps b n := by
  rw [Region.overlaps, h.1, h.2.1]; rfl

theorem Matches.map {m w w' : Memory} (e : Matches m w) {a : Word} {n : Nat} {writable : Bool} (h : w.map a n writable = some w') :
    ∃ m', m.map a n writable = some m' ∧ Matches m' w' ∧ Unmoved w w' ∧ w'.frames = w.frames ∧ w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh := by
  have agree : m.regions.any (·.overlaps a.toNat (pagesFor n * pageBytes)) = w.regions.any (·.overlaps a.toNat (pagesFor n * pageBytes)) := by
    rw [Bool.eq_iff_iff, Array.any_eq_true, Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, o⟩
      exact ⟨i, e.count ▸ hi, overlaps_shape (e.regions i hi (e.count ▸ hi)).shape _ _ ▸ o⟩
    · rintro ⟨i, hi, o⟩
      exact ⟨i, e.count.symm ▸ hi, overlaps_shape (e.regions i (e.count.symm ▸ hi) hi).shape _ _ ▸ o⟩
  have go : ∃ m', m.map a n writable = some m' := by
    unfold Memory.map at h ⊢
    dsimp only at h ⊢
    rw [agree]
    split at h
    · rw [ite_eq_left ‹_›]
      exact ⟨_, rfl⟩
    · cases h
  obtain ⟨m', go⟩ := go
  have ta := e.left.tidy.map go
  have tb := e.right.tidy.map h
  obtain ⟨size, _, size_, _, rfl⟩ := map_some h
  obtain ⟨size', _, size_', _, rfl⟩ := map_some go
  cases size_.trans size_'.symm
  have sound {x : Memory} (s : Sound x) {r : Region} (t : Tidy { x with regions := x.regions.push r }) : Sound { x with regions := x.regions.push r } :=
    s.reshape t rfl rfl s.frames fun q mem _ _ => ⟨q, Array.mem_push.mpr (.inl mem), .refl _⟩
  refine ⟨_, go, e.rebuild (sound e.left ta) (sound e.right tb) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_, fun y iny _ => ?_, rfl, rfl, rfl⟩
  · rw [Array.toList_push, Array.toList_push]
    exact e.pairs.append (.cons ⟨.refl _, fun _ _ _ => rfl⟩ .nil)
  · exact same_stack_bytes e.right (sound e.right tb) (fun r mem _ _ => Array.mem_push.mpr (.inl mem)) y iny

theorem extract_page {pages : Array ByteArray} (i k : Nat) : arrGetD (pages.extract i pages.size) k ByteArray.empty = arrGetD pages (i + k) ByteArray.empty := by
  unfold arrGetD
  by_cases h : i + k < pages.size
  · rw [dite_eq_left (by rw [Array.size_extract]; omega), dite_eq_left h, Array.getElem_extract]
  · rw [dite_eq_right (by rw [Array.size_extract]; omega), dite_eq_right h]

theorem extract_first {pages : Array ByteArray} (n k : Nat) :
    arrGetD (pages.extract 0 n) k ByteArray.empty = if k < n then arrGetD pages k ByteArray.empty else ByteArray.empty := by
  unfold arrGetD
  by_cases h : k < n
  · rw [ite_eq_left h]
    by_cases p : k < pages.size
    · rw [dite_eq_left (by rw [Array.size_extract]; omega), dite_eq_left p, Array.getElem_extract]
      simp
    · rw [dite_eq_right (by rw [Array.size_extract]; omega), dite_eq_right p]
  · rw [dite_eq_right (by rw [Array.size_extract]; omega), ite_eq_right h]

theorem without_alike {live : Nat → Prop} {r s : Region} (h : Alike live r s) (b n : Nat) (clear : r.overlaps b n = true → ∀ y, r.covers y 1 = true → live y) :
    Pairs (Alike live) (r.without b n) (s.without b n) := by
  unfold Region.without
  rw [← overlaps_shape h.shape]
  obtain ⟨base, size, writable, pages⟩ := h.shape
  split
  · rename_i over
    have clear := clear over
    dsimp only
    rw [← base, ← size]
    refine .append ?_ ?_
    · split
      · refine .cons ⟨⟨rfl, rfl, writable, by simp [pages]⟩, fun a c ly => ?_⟩ .nil
        rw [Region.byte_eq, Region.byte_eq]
        dsimp only
        rw [extract_first, extract_first]
        split
        · have := h.bytes a
          rw [Region.covers_iff] at c
          dsimp only at c
          rw [Region.byte_eq, Region.byte_eq, ← base] at this
          refine this ?_ ly
          simp [Region.overlaps] at over
          rw [Region.covers_iff]
          omega
        · rfl
      · exact .nil
    · split
      · refine .cons ⟨⟨rfl, rfl, writable, by simp [pages]⟩, fun a c _ => ?_⟩ .nil
        rw [Region.byte_eq, Region.byte_eq]
        dsimp only
        rw [extract_page, extract_page]
        rw [Region.covers_iff] at c
        dsimp only at c
        have d1 := Nat.div_add_mod (b + n - r.base) pageBytes
        have d2 := Nat.div_add_mod (a - (b + n)) pageBytes
        have p0 : 0 < pageBytes := by decide
        have m2 := Nat.mod_lt (a - (b + n)) p0
        generalize (b + n - r.base) / pageBytes = i at *
        generalize (a - (b + n)) / pageBytes = k at *
        generalize (a - (b + n)) % pageBytes = o at *
        have cover : r.covers (r.base + (pageBytes * (i + k) + o)) 1 = true := by
          simp [Region.overlaps] at over
          rw [Region.covers_iff, Nat.mul_add]
          omega
        have := h.bytes _ cover (clear _ cover)
        rw [Region.byte_eq, Region.byte_eq, ← base, Nat.add_sub_cancel_left, Nat.mul_add_div p0, Nat.mul_add_mod, Nat.div_eq_of_lt m2,
          Nat.mod_eq_of_lt m2] at this
        exact this
      · exact .nil
  · exact .cons h .nil

theorem Matches.unmap {m w : Memory} (e : Matches m w) {a : Word} {n : Nat} (apart : w.apart a n = true) :
    Matches (m.unmap a n) (w.unmap a n) ∧ Unmoved w (w.unmap a n) ∧ (w.unmap a n).frames = w.frames ∧ (w.unmap a n).stackLow = w.stackLow ∧
      (w.unmap a n).stackHigh = w.stackHigh := by
  have ta := e.left.tidy.unmap a n
  have tb := e.right.tidy.unmap a n
  unfold Memory.unmap at ta tb ⊢
  dsimp only at ta tb ⊢
  split
  · rename_i page
    rw [ite_eq_left page] at ta tb
    unfold Memory.apart at apart
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at apart
    simp only [beq_iff_eq] at page
    have spared {x : Memory} (low : x.stackLow = w.stackLow) (high : x.stackHigh = w.stackHigh) (s : Sound x) (r : Region) (base : r.base = x.stackLow)
        (size : r.size = x.stackHigh - x.stackLow) : r.overlaps a.toNat (pagesFor n * pageBytes) = false := by
      have := s.high
      rw [Region.overlaps_false]
      omega
    have kept {x : Memory} (low : x.stackLow = w.stackLow) (high : x.stackHigh = w.stackHigh) (s : Sound x) (r : Region) (mem : r ∈ x.regions)
        (base : r.base = x.stackLow) (size : r.size = x.stackHigh - x.stackLow) :
        r ∈ x.regions.flatMap fun r => (r.without a.toNat (pagesFor n * pageBytes)).toArray := by
      rw [← Array.mem_toList_iff, toList_unmapped, List.mem_flatMap]
      refine ⟨r, Array.mem_toList_iff.mpr mem, ?_⟩
      unfold Region.without
      rw [ite_eq_right (by simp [spared low high s r base size])]
      exact List.mem_singleton_self _
    have sa := e.left.reshape ta rfl rfl e.left.frames fun r mem base size => ⟨r, kept e.low e.high e.left r mem base size, .refl _⟩
    have sb := e.right.reshape tb rfl rfl e.right.frames fun r mem base size => ⟨r, kept rfl rfl e.right r mem base size, .refl _⟩
    refine ⟨e.rebuild sa sb ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ ?_, fun y iny _ => ?_, rfl, rfl, rfl⟩
    · rw [toList_unmapped, toList_unmapped]
      refine e.pairs.flatMap fun r mem s _ alike => without_alike alike _ _ fun over y cy => ?_
      intro iny
      obtain ⟨q, memq, base, size, _⟩ := e.left.stack
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp memq
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
      have := e.left.tidy.only (a := y) hi hj (by rw [Region.covers_iff]; unfold Memory.InStack at iny; omega) cy
      subst this
      rw [spared e.low e.high e.left _ base size] at over
      cases over
    · exact same_stack_bytes e.right sb (kept rfl rfl e.right) y iny
  · exact ⟨e, fun _ _ _ => rfl, rfl, rfl, rfl⟩

theorem Unmoved.trans {a b c : Memory} (x : Unmoved a b) (y : Unmoved b c) (low : b.stackLow = a.stackLow) (high : b.stackHigh = a.stackHigh)
    (frames : b.frames = a.frames) : Unmoved a c := fun p inp dead =>
  (y p (by unfold Memory.InStack at *; rwa [low, high]) (by rwa [frames])).trans (x p inp dead)

theorem Matches.effect {m w w' : Memory} (e : Matches m w) {f : Effect} (spares : f.sparesStack w = true) (h : f.apply w = some w') :
    ∃ m', f.apply m = some m' ∧ Matches m' w' ∧ Unmoved w w' ∧ w'.frames = w.frames ∧ w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh := by
  cases f with
  | write a bytes =>
    simp only [Effect.apply] at h ⊢
    split at h
    · rename_i i at_
      cases Option.some.inj h
      rw [← e.locate] at at_
      rw [at_]
      unfold Memory.locate at at_
      split at at_
      · rename_i live
        obtain ⟨hm, c⟩ := findRegion_some at_
        have hw : i < w.regions.size := e.count ▸ hm
        have shape := (e.regions i hm hw).shape
        refine ⟨_, rfl, e.change i (mild_storeBytes _ _) (mild_storeBytes _ _) fun _ _ y cy ly => ?_, fun y iny dead => ?_, rfl, rfl, rfl⟩
        · rw [Region.covers_iff] at c cy
          rw [storeBytes_byte (e.left.tidy.whole _ (Array.getElem_mem hm)) _ _ (by omega) (by omega),
            storeBytes_byte (e.right.tidy.whole _ (Array.getElem_mem hw)) _ _ (by rw [← shape.1]; omega) (by rw [← shape.1]; omega),
            shape.1, shape.2.2.2, (e.regions i hm hw).bytes y (by rw [Region.covers_iff]; omega) ly]
        · refine (change_byte e.right.tidy hw (mild_storeBytes _ _) y).trans ?_
          split
          · rename_i cy
            have cw : w.regions[i].covers a.toNat bytes.size = true := by rwa [Region.covers, ← shape.1, ← shape.2.1]
            rw [e.right.tidy.byte hw cy]
            rw [Region.covers_iff] at cy cw
            rw [storeBytes_byte (e.right.tidy.whole _ (Array.getElem_mem hw)) _ _ (by omega) (by omega), ite_eq_right]
            intro ⟨lo, hi, _⟩
            have := liveStack_live e.left hm live c lo hi
            unfold Memory.Live Memory.InStack at this
            rw [e.low, e.high, e.frames] at this
            exact dead (this iny)
          · rfl
      · cases at_
    · cases h
  | map a n writable => exact e.map h
  | unmap a n =>
    cases Option.some.inj h
    exact ⟨_, rfl, e.unmap spares⟩

theorem Matches.effects : ∀ (fs : List Effect) {m w w' : Memory}, Matches m w → fs.all (·.sparesStack w) = true → applyEffects w fs = some w' →
    ∃ m', applyEffects m fs = some m' ∧ Matches m' w' ∧ Unmoved w w' ∧ w'.frames = w.frames ∧ w'.stackLow = w.stackLow ∧ w'.stackHigh = w.stackHigh
  | [], m, _, _, e, _, h => by cases h; exact ⟨m, rfl, e, fun _ _ _ => rfl, rfl, rfl, rfl⟩
  | f :: fs, m, w, w', e, spares, h => by
    simp only [List.all_cons, Bool.and_eq_true] at spares
    unfold applyEffects at h
    split at h
    · rename_i w1 first
      obtain ⟨m1, go, e1, un1, fr1, lo1, hi1⟩ := e.effect spares.1 first
      have same : (fun f : Effect => f.sparesStack w1) = fun f => f.sparesStack w := by
        funext f
        cases f <;> simp only [Effect.sparesStack, Memory.apart, lo1, hi1]
      obtain ⟨m2, go2, e2, un2, fr2, lo2, hi2⟩ := Matches.effects fs e1 (same ▸ spares.2) h
      refine ⟨m2, ?_, e2, un1.trans un2 lo1 hi1 fr1, fr2.trans fr1, lo2.trans lo1, hi2.trans hi1⟩
      unfold applyEffects
      rw [go]
      exact go2
    · cases h

end Martel.Semantics
