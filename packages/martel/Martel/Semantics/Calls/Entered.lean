import Martel.Semantics.Calls.Leave

namespace Martel.Semantics

open Martel.Ir Martel.Emit Martel.Semantics.System

variable {pl : Placement} {ct : Certificate pl} {K : FnId → Prop} {code : Code} {words : ReturnWords} {l : Launch} {f : FnId}

def stackChoice (stale : Nat → UInt8) (top : Nat) (f : FnId) (base : Option Nat) : Choice :=
  { plainChoice with stale, stack := fun top' f' => if top' = top ∧ f' = f then base else some top' }

theorem stackChoice_at (stale : Nat → UInt8) (top : Nat) (f : FnId) (base : Option Nat) : (stackChoice stale top f base).stack top f = base := ite_eq_left ⟨rfl, rfl⟩

theorem stackChoice_fair {p : Program} {stale : Nat → UInt8} {top : Nat} {base : Option Nat} (full : base = none → top < l.memory.stackLow + frameRoom p f)
    (near : ∀ b, base = some b → top ≤ b + frameRoom p f) : FairStack p l (stackChoice stale top f base) where
  full top' f' h := by
    unfold stackChoice at h
    dsimp only at h
    split at h
    · rename_i same; obtain ⟨rfl, rfl⟩ := same; exact full h
    · cases h
  near top' f' b h := by
    unfold stackChoice at h
    dsimp only at h
    split at h
    · rename_i same; obtain ⟨rfl, rfl⟩ := same; exact near b h
    · cases h; omega

section
variable (pl : Placement) (ct : Certificate pl) (K : FnId → Prop) (code : Code) (words : ReturnWords) (l : Launch)

inductive Enters (E : Choice → Reached (State Virtual)) (s : Mach) : Prop where
  | undefined {c why} : FairStack pl.program l c → E c = .halt (.stuck why) → Enters E s
  | full {c} : FairStack pl.program l c → E c = .halt (.exhausted .stack) → (machine pl.program code words l).StopsWith s (.exhausted .stack) → Enters E s
  | goes {c v t} : FairStack pl.program l c → E c = .next v → (machine pl.program code words l).Goes s t → Rel pl ct K code words l v t → Enters E s
end

theorem Enters.after {E : Choice → Reached (State Virtual)} {s t : Mach} (go : (machine pl.program code words l).Goes s t) (h : Enters pl ct K code words l E t) :
    Enters pl ct K code words l E s := by
  cases h with
  | undefined fair e => exact .undefined fair e
  | full fair e stop => exact .full fair e (go.stops stop)
  | goes fair e go' rel => exact .goes fair e (go.trans go') rel

theorem Enters.ahead {E : Choice → Reached (State Virtual)} {s : Mach} (h : Enters pl ct K code words l E s) {v : State Virtual}
    (step : ∀ c, (meaning 8 pl.program l).step c v = E c) : Ahead pl ct K code words l v s := by
  cases h with
  | undefined fair e => exact .undefined ⟨0, v, _, _, .refl, fair, (step _).trans e⟩
  | full fair e stop => exact .stops stop .refl fair ((step _).trans e) rfl
  | goes fair e go rel => exact .goes go (.step fair ((step _).trans e) .refl) rel

theorem overflow_choice {m : Memory} {top : Nat} {vs : List (Frame Virtual)} {args : Array Word} (short : top < l.memory.stackLow + frameRoom pl.program f) :
    ∃ c, FairStack pl.program l c ∧ ((∃ why, enterAligned 8 pl.program c m f top vs args = .halt (.stuck why)) ∨ enterAligned 8 pl.program c m f top vs args = .halt (.exhausted .stack)) := by
  refine ⟨_, stackChoice_fair (p := pl.program) (l := l) (f := f) (stale := fun _ => 0) (top := top) (base := none) (fun _ => short) (fun _ h => nomatch h), ?_⟩
  unfold enterAligned
  by_cases hf : f.toNat < pl.program.funcs.size
  · rw [ite_eq_left hf]
    by_cases few : args.size < (pl.program.func f).params.size
    · exact .inl ⟨.badOperand, by rw [ite_eq_left few]⟩
    · exact .inr (by rw [ite_eq_right few, stackChoice_at])
  · exact .inl ⟨.badFunction, by rw [ite_eq_right hf]⟩

theorem overflow {m : Memory} {top : Nat} {vs : List (Frame Virtual)} {args : Array Word} {s : Mach} (short : top < l.memory.stackLow + frameRoom pl.program f)
    (stop : (machine pl.program code words l).StopsWith s (.exhausted .stack)) : Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) s := by
  obtain ⟨c, fair, ⟨why, e⟩ | e⟩ := overflow_choice (pl := pl) (l := l) (f := f) (m := m) (vs := vs) (args := args) short
  · exact .undefined fair e
  · exact .full fair e stop

theorem Does.enters {s : Mach} {full : Prop} {Q : Mach → Prop} {m : Memory} {top : Nat} {vs : List (Frame Virtual)} {args : Array Word}
    (h : Does pl.program code words l s full Q) (short : full → top < l.memory.stackLow + frameRoom pl.program f)
    (k : ∀ t, Q t → Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) t) :
    Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) s := by
  cases h with
  | stops f' stop => exact overflow (short f') stop
  | goes go q => exact (k _ q).after go

theorem entry_enters (set : Setting pl K code words l) {s : Mach} {m : Memory} {vs top frames low} {args : Array Word}
    {e : Nat} (place : s.place = ⟨.entry f, 0⟩) (sp : s.sp.toNat = e) (matched : Matches m s.memory) (align : e % 8 = 0) (lo : s.memory.stackLow ≤ e)
    (hi : top ≤ s.memory.stackHigh) (stack : s.memory.frames = frames) (chain : Chain pl ct K code words l s.memory vs e top s.gpr frames low)
    (calm : Calm K low f s.vec s.mask) (lows : s.memory.stackLow = l.memory.stackLow) (highs : s.memory.stackHigh = l.memory.stackHigh)
    (passed : Passed s (e + 8) args.size fun i => arrGetD args i 0) (above : e + 8 + 8 * (args.size - 6) ≤ s.memory.stackHigh) :
    Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) s := by
  have undefined (why : Stuck) (h : enterAligned 8 pl.program plainChoice m f top vs args = .halt (.stuck why)) :
      Enters pl ct K code words l (fun c => enterAligned 8 pl.program c m f top vs args) s := .undefined (plain_fair _) h
  by_cases hf : f.toNat < pl.program.funcs.size
  case neg => exact undefined .badFunction (by unfold enterAligned; rw [ite_eq_right hf])
  by_cases few : args.size < (pl.program.func f).params.size
  · exact undefined .badOperand (by unfold enterAligned; rw [ite_eq_left hf, ite_eq_left few])
  have sized := set.sized f hf
  have gap := chain.gap
  have small := sized.small
  have saved := sized.few
  have base_ := size_base (pl := pl) (f := f)
  have data := sized.data
  cases entered : Virtual.enter (pl.program.func f) args with
  | error why =>
    have beyond := chain.above set.sized set.good
    have dead : ∀ y, y < e → ¬InFrames s.memory.frames y := by
      rw [stack]
      rintro y lt ⟨fr, mem, lo, _hi⟩
      have := beyond fr mem
      omega
    have up := Upcoming.start (l := l) (code := code) place
    have ops : code.ops l.main (.entry f) = prologueOps (pl.alloc f) (pl.fp f) ++ paramOps (pl.program.func f) (pl.alloc f) := set.ours.entry f
    rw [ops] at up
    refine (prologue_runs (full := top < l.memory.stackLow + frameRoom pl.program f) sized up matched sp lo (by omega) align dead fun short => ?_).enters id fun t ⟨_, opened, matched1, _⟩ => ?_
    · unfold frameRoom; unfold Placement.bytes at *; omega
    obtain ⟨low1, high1, _⟩ := same_stack matched matched1
    have tight := opened.tight
    have room := opened.room
    have low := opened.low
    have link : pl.link f ≤ 8 := by unfold Placement.link; split <;> omega
    refine .undefined (c := stackChoice (fun _ => 0) top f (some t.sp.toNat)) (why := why) (stackChoice_fair (fun h => nomatch h) fun b h => ?_) ?_
    · cases h
      unfold frameRoom; unfold Placement.bytes at *; omega
    · unfold enterAligned
      rw [ite_eq_left hf, ite_eq_right few, stackChoice_at]
      dsimp only
      rw [ite_eq_left, entered]
      have := opened.align
      have := matched.low
      have := matched.high
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
  | ok vr =>
    refine (enter_runs set hf place sp matched align lo hi stack chain calm lows highs passed above (by omega) entered (full := top < l.memory.stackLow + frameRoom pl.program f) fun short => ?_).enters id
      fun t ⟨place', stale, base, lr, here⟩ => ?_
    · unfold frameRoom; unfold Placement.bytes at *; omega
    have tight := here.framed.tight
    have room := here.framed.room
    have low := here.framed.low
    have link : pl.link f ≤ 8 := by unfold Placement.link; split <;> omega
    refine .goes (c := stackChoice stale top f (some base)) (stackChoice_fair (fun h => nomatch h) fun b h => ?_) ?_ .refl (.mk here place')
    · cases h
      unfold frameRoom; unfold Placement.bytes at *; omega
    · unfold enterAligned
      rw [ite_eq_left hf, ite_eq_right few, stackChoice_at]
      dsimp only
      rw [ite_eq_left, entered]
      · rfl
      · have := here.framed.align
        have := matched.low
        have := matched.high
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        have := here.lows
        omega

end Martel.Semantics
