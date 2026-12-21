import LeanGrep.Engine

namespace LeanGrep

def rankTable : Array UInt8 := #[
  0, 1, 2, 3, 4, 5, 6, 45, 7, 166, 242, 8, 44, 148, 9, 10,
  11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 157, 22, 23, 24, 25,
  255, 160, 246, 169, 162, 168, 167, 214, 231, 232, 178, 173, 241, 223, 234, 217,
  228, 224, 216, 205, 200, 199, 193, 190, 192, 189, 238, 221, 179, 225, 191, 172,
  165, 230, 196, 213, 198, 208, 194, 188, 181, 204, 159, 170, 203, 202, 197, 195,
  201, 171, 209, 215, 210, 184, 186, 174, 164, 185, 175, 207, 163, 206, 144, 227,
  182, 252, 229, 245, 243, 254, 235, 233, 236, 247, 187, 220, 244, 237, 250, 251,
  240, 176, 249, 248, 253, 239, 222, 219, 218, 226, 177, 212, 180, 211, 113, 26,
  161, 137, 155, 147, 105, 97, 145, 98, 150, 133, 91, 83, 126, 106, 95, 107,
  142, 128, 141, 111, 158, 100, 134, 117, 90, 93, 96, 102, 121, 123, 119, 156,
  132, 125, 110, 151, 115, 87, 84, 122, 146, 139, 81, 76, 80, 88, 114, 103,
  101, 82, 94, 78, 85, 77, 92, 140, 131, 112, 124, 118, 127, 99, 86, 153,
  27, 28, 135, 79, 75, 74, 66, 70, 71, 63, 55, 60, 50, 62, 89, 143,
  61, 65, 72, 73, 69, 59, 52, 53, 57, 56, 46, 58, 51, 48, 49, 54,
  109, 136, 183, 108, 129, 154, 149, 138, 130, 116, 120, 67, 68, 64, 29, 104,
  152, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 47]

def byteRank : Array UInt8 := rankTable

def rankOf (b : UInt8) : Nat := (rankTable[b.toNat]?.getD 255).toNat

def argminAux (cost : Nat → Nat) (m j best : Nat) : Nat :=
  if j < m then argminAux cost m (j + 1) (if cost j < cost best then j else best) else best
termination_by m - j

theorem argminAux_spec (cost : Nat → Nat) (m : Nat) :
    ∀ d j best, m - j = d → best < m → (∀ k, k < j → cost best ≤ cost k) →
      argminAux cost m j best < m ∧ ∀ k, k < m → cost (argminAux cost m j best) ≤ cost k := by
  intro d
  induction d with
  | zero =>
    intro j best hd hb hmin
    unfold argminAux
    have : ¬ j < m := by omega
    simp only [this, ite_false]
    exact ⟨hb, fun k hk => hmin k (by omega)⟩
  | succ d ih =>
    intro j best hd hb hmin
    unfold argminAux
    have hj : j < m := by omega
    simp only [hj, ite_true]
    apply ih (j + 1) _ (by omega)
    · split <;> omega
    · intro k hk
      split
      · rename_i hlt
        by_cases hkj : k = j
        · subst hkj; exact Nat.le_refl _
        · have := hmin k (by omega); omega
      · rename_i hge
        by_cases hkj : k = j
        · subst hkj; omega
        · exact hmin k (by omega)

def argmin (cost : Nat → Nat) (m : Nat) : Nat := argminAux cost m 1 0

theorem argmin_spec (cost : Nat → Nat) {m : Nat} (hm : 0 < m) :
    argmin cost m < m ∧ ∀ k, k < m → cost (argmin cost m) ≤ cost k :=
  argminAux_spec cost m _ 1 0 rfl hm (fun k hk => by
    have : k = 0 := by omega
    subst this; exact Nat.le_refl _)

def cost1 (p : ByteArray) (j : Nat) : Nat := rankOf (byteAt p j)

def cost2 (p : ByteArray) (a1 j : Nat) : Nat :=
  if j = a1 then 512 else if byteAt p j = byteAt p a1 then 256 + rankOf (byteAt p j) else rankOf (byteAt p j)

def choosePlan (p : ByteArray) (hp : 0 < p.size) : Plan p :=
  let a1 := argmin (cost1 p) p.size
  let a2 := argmin (cost2 p a1) p.size
  { a1 := a1, a2 := a2, hi := max a1 a2,
    h1 := Nat.le_max_left a1 a2, h2 := Nat.le_max_right a1 a2,
    hm := by
      have := (argmin_spec (cost1 p) hp).1
      have := (argmin_spec (cost2 p a1) hp).1
      omega }

theorem choosePlan_rarest (p : ByteArray) (hp : 0 < p.size) :
    ∀ k, k < p.size → rankOf (byteAt p (choosePlan p hp).a1) ≤ rankOf (byteAt p k) :=
  (argmin_spec (cost1 p) hp).2

theorem choosePlan_distinct (p : ByteArray) (hp : 1 < p.size) :
    (choosePlan p (by omega)).a1 ≠ (choosePlan p (by omega)).a2 := by
  intro heq
  have hp0 : 0 < p.size := by omega
  have hmin := (argmin_spec (cost2 p (argmin (cost1 p) p.size)) hp0).2
  let other := if argmin (cost1 p) p.size = 0 then 1 else 0
  have ho : other < p.size := by simp only [other]; split <;> omega
  have hne : other ≠ argmin (cost1 p) p.size := by simp only [other]; split <;> omega
  have := hmin other ho
  simp only [choosePlan] at heq
  rw [← heq] at this
  simp only [cost2, ite_true, hne, ite_false] at this
  have : rankOf (byteAt p other) < 256 := by
    simp only [rankOf]
    have := (rankTable[(byteAt p other).toNat]?.getD 255).toNat_lt
    omega
  split at * <;> omega

@[export lg_plan_a1]
def lgPlanA1 (p : ByteArray) : UInt32 :=
  if hp : 0 < p.size then (choosePlan p hp).a1.toUInt32 else 0

@[export lg_plan_a2]
def lgPlanA2 (p : ByteArray) : UInt32 :=
  if hp : 0 < p.size then (choosePlan p hp).a2.toUInt32 else 0

theorem lgPlanA1_eq (p : ByteArray) (hp : 0 < p.size) (hs : p.size < 2 ^ 32) :
    (lgPlanA1 p).toNat = (choosePlan p hp).a1 ∧ (lgPlanA1 p).toNat < p.size := by
  have := (choosePlan p hp).h1
  have := (choosePlan p hp).hm
  simp only [lgPlanA1, hp, dite_true, Nat.toUInt32]
  rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
  constructor <;> omega

theorem lgPlanA2_eq (p : ByteArray) (hp : 0 < p.size) (hs : p.size < 2 ^ 32) :
    (lgPlanA2 p).toNat = (choosePlan p hp).a2 ∧ (lgPlanA2 p).toNat < p.size := by
  have := (choosePlan p hp).h2
  have := (choosePlan p hp).hm
  simp only [lgPlanA2, hp, dite_true, Nat.toUInt32]
  rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 2 ^ 32 := rfl; omega)]
  constructor <;> omega

end LeanGrep
