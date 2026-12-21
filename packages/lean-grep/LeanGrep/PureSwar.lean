import LeanGrep.Spec
import LeanGrep.Engine
import LeanGrep.MaskAlgebra

namespace LeanGrep.PureSwar

def lo8 : UInt64 := 0x0101010101010101
def hi8 : UInt64 := 0x8080808080808080

@[inline] def splat (b : UInt8) : UInt64 := b.toUInt64 * lo8

@[inline] def hasZeroByte64 (x : UInt64) : UInt64 := (x - lo8) &&& ~~~x &&& hi8

@[inline] def matchByte64 (w : UInt64) (b : UInt8) : UInt64 := hasZeroByte64 (w ^^^ splat b)

def byteOf (w : UInt64) (k : Nat) : Nat := w.toNat / 2 ^ (8 * k) % 256

def lane (m : UInt64) (k : Nat) : Bool := m.toNat.testBit (8 * k + 7)

theorem cases8 {k : Nat} (hk : k < 8) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega

theorem sub_lane (n k : Nat) (hk : k < 8) (hz : n / 2 ^ (8 * k) % 256 = 0) :
    (2 ^ 64 - 0x0101010101010101 + n) % 2 ^ 64 / 2 ^ (8 * k + 7) % 2 = 1 := by
  rcases cases8 hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at * <;> omega

theorem not_lane (n k : Nat) (hn : n < 2 ^ 64) (hk : k < 8) (hz : n / 2 ^ (8 * k) % 256 = 0) :
    (2 ^ 64 - 1 - n) / 2 ^ (8 * k + 7) % 2 = 1 := by
  rcases cases8 hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at * <;> omega

theorem hi8_lane (k : Nat) (hk : k < 8) : lane hi8 k = true := by
  rcases cases8 hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem lane_and (a b : UInt64) (k : Nat) : lane (a &&& b) k = (lane a k && lane b k) := by
  simp [lane, Nat.testBit_and]

theorem lane_ne_zero {m : UInt64} {k : Nat} (h : lane m k = true) : m ≠ 0 := by
  intro hm
  subst hm
  simp [lane] at h

theorem hasZeroByte64_lane (x : UInt64) (k : Nat) (hk : k < 8) (hz : byteOf x k = 0) :
    lane (hasZeroByte64 x) k = true := by
  unfold hasZeroByte64
  rw [lane_and, lane_and, hi8_lane k hk]
  simp only [byteOf] at hz
  have hn := x.toNat_lt
  simp only [lane, Nat.testBit_eq_decide_div_mod_eq, UInt64.toNat_sub, UInt64.toNat_not,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨sub_lane x.toNat k hk hz, not_lane x.toNat k (by simpa using hn) hk hz⟩

theorem hasZeroByte64_sound (x : UInt64) (hz : ∃ k, k < 8 ∧ byteOf x k = 0) :
    hasZeroByte64 x ≠ 0 := by
  obtain ⟨k, hk, hz⟩ := hz
  exact lane_ne_zero (hasZeroByte64_lane x k hk hz)

set_option maxRecDepth 20000 in
theorem splat_nat : ∀ k, k < 8 → ∀ b, b < 256 → b * 0x0101010101010101 % 2 ^ 64 / 2 ^ (8 * k) % 256 = b := by
  decide

theorem byteOf_splat (b : UInt8) (k : Nat) (hk : k < 8) : byteOf (splat b) k = b.toNat := by
  simp only [byteOf, splat, lo8, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]
  exact splat_nat k hk _ b.toNat_lt

theorem byteOf_xor (a c : UInt64) (k : Nat) : byteOf (a ^^^ c) k = byteOf a k ^^^ byteOf c k := by
  simp only [byteOf, UInt64.toNat_xor, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  have : (256 : Nat) = 2 ^ 8 := rfl
  rw [this, Nat.xor_mod_two_pow]

theorem matchByte64_lane (w : UInt64) (b : UInt8) (k : Nat) (hk : k < 8) (hb : byteOf w k = b.toNat) :
    lane (matchByte64 w b) k = true := by
  apply hasZeroByte64_lane _ k hk
  rw [byteOf_xor, byteOf_splat b k hk, hb, Nat.xor_self]

theorem matchByte64_sound (w : UInt64) (b : UInt8) (hb : ∃ k, k < 8 ∧ byteOf w k = b.toNat) :
    matchByte64 w b ≠ 0 := by
  obtain ⟨k, hk, hb⟩ := hb
  exact lane_ne_zero (matchByte64_lane w b k hk hb)

theorem matchByte64_zero (w : UInt64) (b : UInt8) (h0 : matchByte64 w b = 0) :
    ∀ k, k < 8 → byteOf w k ≠ b.toNat := by
  intro k hk hb
  exact matchByte64_sound w b ⟨k, hk, hb⟩ h0

theorem lane_clear (w : UInt64) (b : UInt8) (k : Nat) (hk : k < 8)
    (h0 : lane (matchByte64 w b) k = false) : byteOf w k ≠ b.toNat := by
  intro hb
  rw [matchByte64_lane w b k hk hb] at h0
  exact Bool.noConfusion h0

end LeanGrep.PureSwar
