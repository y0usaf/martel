import LeanGrep.MaskAlgebra
import LeanGrep.Engine

namespace LeanGrep.Features

open LeanGrep
open LeanGrep.MaskAlgebra

theorem or32_formula (x : Nat) :
    x ||| 32 = (x / 64) * 64 + 32 + (x % 64) % 32 := by
  have h1 : x ||| 32 = (x / 64) * 64 + ((x % 64) ||| 32) := by
    have hm : (x ||| 32) % 2 ^ 6 = (x % 2 ^ 6) ||| (32 % 2 ^ 6) := Nat.or_mod_two_pow
    have hd : (x ||| 32) / 2 ^ 6 = (x / 2 ^ 6) ||| (32 / 2 ^ 6) := Nat.or_div_two_pow
    simp only [show (2 : Nat) ^ 6 = 64 by decide] at hm hd
    simp only [show (32 : Nat) % 64 = 32 by decide, show (32 : Nat) / 64 = 0 by decide,
      Nat.or_zero] at hm hd
    have hx := (Nat.div_add_mod (x ||| 32) 64).symm
    rw [hd, hm] at hx
    simpa [Nat.mul_comm] using hx
  have h2 : ((x % 64) ||| 32) = 32 + ((x % 64) % 32) := by
    have hm : ((x % 64) ||| 32) % 2 ^ 5 = ((x % 64) % 2 ^ 5) ||| (32 % 2 ^ 5) := Nat.or_mod_two_pow
    have hd : ((x % 64) ||| 32) / 2 ^ 5 = ((x % 64) / 2 ^ 5) ||| (32 / 2 ^ 5) := Nat.or_div_two_pow
    simp only [show (2 : Nat) ^ 5 = 32 by decide] at hm hd
    simp only [show (32 : Nat) % 32 = 0 by decide, show (32 : Nat) / 32 = 1 by decide,
      Nat.or_zero] at hm hd
    have hb : ((x % 64) / 32 ||| 1) = 1 := by
      have hlt : (x % 64) / 32 < 2 := by
        have := Nat.mod_lt x (by decide : 0 < 64)
        omega
      have : (x % 64) / 32 = 0 ∨ (x % 64) / 32 = 1 := by omega
      rcases this with h | h <;> rw [h] <;> decide
    have hxb := (Nat.div_add_mod ((x % 64) ||| 32) 32).symm
    rw [hd, hb, hm] at hxb
    simpa using hxb
  rw [h1, h2, Nat.add_assoc]

theorem or32_cases (x : Nat) :
    x ||| 32 = (x / 64) * 64 + 32 + (x % 64) % 32 ∧
    x = (x / 64) * 64 + ((x % 64) / 32) * 32 + (x % 64) % 32 := by
  constructor
  · exact or32_formula x
  · omega

theorem nat_or32_eq_iff (xn q : Nat) (hq1 : 97 ≤ q) (hq2 : q ≤ 122) :
    (xn ||| 32 = q) ↔ (xn = q ∨ xn = q - 32) := by
  have ⟨h1, _⟩ := or32_cases xn
  omega

def asciiLower (b : UInt8) : UInt8 :=
  if 0x41 ≤ b ∧ b ≤ 0x5a then b ||| 0x20 else b

theorem asciiLower_toNat (b : UInt8) :
    (asciiLower b).toNat =
      if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then b.toNat ||| 32 else b.toNat := by
  unfold asciiLower
  have hc : (0x41 ≤ b ∧ b ≤ 0x5a) ↔ (65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
    simp [UInt8.le_iff_toNat_le]
  by_cases h : 0x41 ≤ b ∧ b ≤ 0x5a
  · rw [ite_eq_left h, ite_eq_left (hc.mp h), UInt8.toNat_or,
      show (0x20 : UInt8).toNat = 32 by decide]
  · rw [ite_eq_right h, ite_eq_right (fun hh => h (hc.mpr hh))]

theorem nat_lower_eq_iff (xn q : Nat) (hq1 : 97 ≤ q) (hq2 : q ≤ 122) :
    ((if 65 ≤ xn ∧ xn ≤ 90 then xn ||| 32 else xn) = q) ↔ (xn = q ∨ xn = q - 32) := by
  by_cases hu : 65 ≤ xn ∧ xn ≤ 90
  · rw [ite_eq_left hu]
    have := nat_or32_eq_iff xn q hq1 hq2
    omega
  · rw [ite_eq_right hu]
    have ho := nat_or32_eq_iff xn q hq1 hq2
    omega

def isAsciiLetter (b : UInt8) : Bool :=
  decide ((0x61 ≤ b ∧ b ≤ 0x7a) ∨ (0x41 ≤ b ∧ b ≤ 0x5a))

def ciBitEq (a b : UInt8) : Bool :=
  if isAsciiLetter b then (a ||| 0x20) == (b ||| 0x20) else a == b

theorem ciBitEq_letter (a b : UInt8)
    (hb : (0x61 ≤ b ∧ b ≤ 0x7a) ∨ (0x41 ≤ b ∧ b ≤ 0x5a)) :
    ciBitEq a b = ((a ||| 0x20) == (b ||| 0x20)) := by
  unfold ciBitEq isAsciiLetter
  have h : decide ((0x61 ≤ b ∧ b ≤ 0x7a) ∨ (0x41 ≤ b ∧ b ≤ 0x5a)) = true :=
    decide_eq_true hb
  simp [h]

theorem ci_or20_exact (x p : UInt8)
    (hp : (0x61 ≤ p ∧ p ≤ 0x7a) ∨ (0x41 ≤ p ∧ p ≤ 0x5a)) :
    (((x ||| 0x20) == (p ||| 0x20)) ↔ asciiLower x == asciiLower p) := by
  have hp65 : 65 ≤ p.toNat ∧ p.toNat ≤ 90 ∨ 97 ≤ p.toNat ∧ p.toNat ≤ 122 := by
    rcases hp with hp | hp
    · right
      constructor
      · exact UInt8.le_iff_toNat_le.mp hp.1
      · exact UInt8.le_iff_toNat_le.mp hp.2
    · left
      constructor
      · exact UInt8.le_iff_toNat_le.mp hp.1
      · exact UInt8.le_iff_toNat_le.mp hp.2
  have hqdef : p.toNat ||| 32 =
      if 97 ≤ p.toNat ∧ p.toNat ≤ 122 then p.toNat else p.toNat + 32 := by
    have ⟨h1, _⟩ := or32_cases p.toNat
    rcases hp65 with ⟨h65, h90⟩ | ⟨h97, h122⟩
    · have : ¬ (97 ≤ p.toNat ∧ p.toNat ≤ 122) := by omega
      rw [ite_eq_right this]
      omega
    · have : 97 ≤ p.toNat ∧ p.toNat ≤ 122 := ⟨h97, h122⟩
      rw [ite_eq_left this]
      omega
  have hp_or_range : 97 ≤ p.toNat ||| 32 ∧ p.toNat ||| 32 ≤ 122 := by
    rw [hqdef]
    rcases hp65 with ⟨h65, h90⟩ | ⟨h97, h122⟩
    · split <;> omega
    · split <;> omega
  have hlowerp : (asciiLower p).toNat = p.toNat ||| 32 := by
    rw [asciiLower_toNat]
    rcases hp65 with ⟨h65, h90⟩ | ⟨h97, h122⟩
    · have : 65 ≤ p.toNat ∧ p.toNat ≤ 90 := ⟨h65, h90⟩
      rw [ite_eq_left this]
    · have : ¬ (65 ≤ p.toNat ∧ p.toNat ≤ 90) := by omega
      rw [ite_eq_right this]
      have hd := hqdef
      have : 97 ≤ p.toNat ∧ p.toNat ≤ 122 := ⟨h97, h122⟩
      rw [ite_eq_left this] at hd
      exact hd.symm
  have hx_or : (x ||| 0x20).toNat = x.toNat ||| 32 := by
    rw [UInt8.toNat_or, show (0x20 : UInt8).toNat = 32 by decide]
  have hp_or : (p ||| 0x20).toNat = p.toNat ||| 32 := by
    rw [UInt8.toNat_or, show (0x20 : UInt8).toNat = 32 by decide]
  have hbeq : (((x ||| 0x20) == (p ||| 0x20)) = true) ↔
      ((x ||| 0x20).toNat = (p ||| 0x20).toNat) := by
    rw [beq_iff_eq]
    exact UInt8.toNat_inj.symm
  have hbeq2 : ((asciiLower x == asciiLower p) = true) ↔
      ((asciiLower x).toNat = (asciiLower p).toNat) := by
    rw [beq_iff_eq]
    exact UInt8.toNat_inj.symm
  have hb1 : ((x ||| 0x20) == (p ||| 0x20)) = true ↔
      ((asciiLower x == asciiLower p) = true) := by
    rw [hbeq, hbeq2, hx_or, hp_or, hlowerp]
    have hq1 : 97 ≤ p.toNat ||| 32 := hp_or_range.1
    have hq2 : p.toNat ||| 32 ≤ 122 := hp_or_range.2
    have h1 := nat_or32_eq_iff x.toNat (p.toNat ||| 32) hq1 hq2
    have h2 := nat_lower_eq_iff x.toNat (p.toNat ||| 32) hq1 hq2
    rw [asciiLower_toNat]
    constructor
    · intro h
      rw [h1] at h
      rw [h2]
      exact h
    · intro h
      rw [h1]
      rw [h2] at h
      exact h
  exact hb1

def OccursAtCI (h p : ByteArray) (i : Nat) : Prop :=
  i + p.size ≤ h.size ∧ ∀ j, j < p.size → ciBitEq (byteAt h (i + j)) (byteAt p j) = true

theorem ci_dual_anchor_reject (h p : ByteArray) (i a1 a2 : Nat)
    (h1 : a1 < p.size) (h2 : a2 < p.size)
    (hm : ciBitEq (byteAt h (i + a1)) (byteAt p a1) = false ∨
          ciBitEq (byteAt h (i + a2)) (byteAt p a2) = false) :
    ¬ OccursAtCI h p i := by
  intro hocc
  rcases hm with hm | hm
  · have ht := hocc.2 a1 h1
    rw [hm] at ht
    exact Bool.false_ne_true ht
  · have ht := hocc.2 a2 h2
    rw [hm] at ht
    exact Bool.false_ne_true ht

def ciMaskBit (h p : ByteArray) (pl : Plan p) (s k : Nat) : Bool :=
  ciBitEq (byteAt h (s + k + pl.a1)) (byteAt p pl.a1) &&
  ciBitEq (byteAt h (s + k + pl.a2)) (byteAt p pl.a2)

theorem ci_mask_sound {h p : ByteArray} {s : Nat} (pl : Plan p)
    (hmask : ∀ k, k < 64 → ciMaskBit h p pl s k = false) :
    ∀ j, s ≤ j → j < s + 64 → ¬ OccursAtCI h p j := by
  intro j hj1 hj2 hocc
  obtain ⟨k, rfl⟩ : ∃ k, j = s + k := ⟨j - s, by omega⟩
  have hm := hmask k (by omega)
  have h1 := hocc.2 pl.a1 (Nat.lt_of_le_of_lt pl.h1 pl.hm)
  have h2 := hocc.2 pl.a2 (Nat.lt_of_le_of_lt pl.h2 pl.hm)
  simp [ciMaskBit, h1, h2] at hm

theorem ci_fused_mask_dedup_exact (h p : ByteArray) (pl : Plan p) (s len l x : Nat) :
    let bs : List (List Cell) :=
      [(List.range len).map (fun k =>
        (byteAt h (s + k) == nl, ciMaskBit h p pl s k))]
    (x ∈ MaskAlgebra.blocks bs l false ↔ x ∈ MaskAlgebra.hitLines bs.flatten l) ∧
    (MaskAlgebra.blocks bs l false).Nodup ∧
    List.Pairwise (· < ·) (MaskAlgebra.blocks bs l false) :=
  MaskAlgebra.fused_mask_dedup_exact _ l x

def listByte (l : List UInt8) (j : Nat) : UInt8 := l.getD j 0

theorem listByte_of_lt {l : List UInt8} {j : Nat} (hj : j < l.length) :
    listByte l j = l[j] := by
  simp [listByte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def listEqAt (pat line : List UInt8) (i : Nat) : Bool :=
  (List.range pat.length).all (fun j => listByte line (i + j) == listByte pat j)

def listOccursBool (pat line : List UInt8) : Bool :=
  (List.range (line.length + 1)).any (fun i => listEqAt pat line i)

def matchAny (pats : List (List UInt8)) (line : List UInt8) : Bool :=
  pats.any (fun pat => listOccursBool pat line)

def OccursListAt (pat line : List UInt8) (i : Nat) : Prop :=
  i + pat.length ≤ line.length ∧
    ∀ j, j < pat.length → listByte line (i + j) = listByte pat j

def anchorBit (pat line : List UInt8) (a i : Nat) : Bool :=
  decide (i + a < line.length) && (listByte line (i + a) == listByte pat a)

def anchorMaskAt (anchorOf : List UInt8 → Nat) (pats : List (List UInt8))
    (line : List UInt8) (i : Nat) : Bool :=
  pats.any (fun pat => anchorBit pat line (anchorOf pat) i)

theorem multi_pattern_prefilter_complete
    (pats : List (List UInt8)) (line : List UInt8) (i : Nat)
    (anchorOf : List UInt8 → Nat)
    (hanchor : ∀ pat ∈ pats, anchorOf pat < pat.length)
    (hocc : ∃ pat ∈ pats, OccursListAt pat line i) :
    anchorMaskAt anchorOf pats line i = true := by
  rcases hocc with ⟨pat, hmem, hline, hbytes⟩
  unfold anchorMaskAt
  rw [List.any_eq_true]
  refine ⟨pat, hmem, ?_⟩
  unfold anchorBit
  have ha := hanchor pat hmem
  have hlt : i + anchorOf pat < line.length := by omega
  have hb : listByte line (i + anchorOf pat) = listByte pat (anchorOf pat) :=
    hbytes (anchorOf pat) ha
  rw [decide_eq_true hlt, Bool.true_and, hb, beq_self_eq_true]

def matchingLines (pats : List (List UInt8)) (lines : List (List UInt8)) :
    List (List UInt8) :=
  lines.filter (fun line => matchAny pats line)

theorem multi_pattern_chunk_partition_invariance
    (pats : List (List UInt8)) (chunks : List (List (List UInt8))) :
    (chunks.map (matchingLines pats)).flatten = matchingLines pats chunks.flatten := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp [matchingLines, List.filter_append, ih]

inductive IgnoreRule
  | exact (name : String)
  | prefix (pre : String)
  | suffix (suf : String)
  | dirSegment (seg : String)
  deriving DecidableEq

def IgnoreRule.matches (r : IgnoreRule) (path : List String) : Bool :=
  match r with
  | .exact s => decide (path = [s])
  | .prefix s => match path with | [] => false | seg :: _ => seg.startsWith s
  | .suffix s => match path.getLast? with | none => false | some seg => seg.endsWith s
  | .dirSegment s => decide (s ∈ path)

def isIgnored (rules : List IgnoreRule) (path : List String) : Bool :=
  rules.any (fun r => r.matches path)

theorem ignore_dir_prune_sound (rules : List IgnoreRule) (seg : String)
    (path rest : List String)
    (hrule : IgnoreRule.dirSegment seg ∈ rules)
    (hmatch : (IgnoreRule.dirSegment seg).matches path = true) :
    isIgnored rules (path ++ rest) = true := by
  unfold isIgnored
  rw [List.any_eq_true]
  refine ⟨IgnoreRule.dirSegment seg, hrule, ?_⟩
  unfold IgnoreRule.matches at hmatch ⊢
  simp only [decide_eq_true_eq, List.mem_append] at hmatch ⊢
  exact Or.inl hmatch

end LeanGrep.Features
