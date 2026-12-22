import Mathlib.GroupTheory.SpecificGroups.Dihedral

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter01
open DihedralGroup

theorem p044_l16 : (r (1 : ZMod 4) : DihedralGroup 4) = r 5 := by decide
abbrev QuarterTurnPeriod := @p044_l16

theorem p046_l05 : sr (0 : ZMod 4) * r 1 = sr 1 := by decide
abbrev HorizontalAfterRotation := @p046_l05

theorem p046_l07 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
abbrev EightSquareSymmetries := @p046_l07

theorem p046_l11 (i j : ZMod 4) :
    r i * r j = r (i + j) ∧ r i * sr j = sr (j - i) ∧
    sr i * r j = sr (i + j) ∧ sr i * sr j = r (j - i) :=
  ⟨r_mul_r i j, r_mul_sr i j, sr_mul_r i j, sr_mul_sr i j⟩
abbrev SquareTableByRows := @p046_l11

theorem p047_l03 (a b : DihedralGroup 4) :
    (∃! x, a * x = b) ∧ ∃! y, y * a = b := by
  constructor
  · exact ⟨a⁻¹ * b, mul_inv_cancel_left a b, fun x h => mul_left_cancel (h.trans (mul_inv_cancel_left a b).symm)⟩
  · exact ⟨b * a⁻¹, inv_mul_cancel_right b a, fun x h => mul_right_cancel (h.trans (inv_mul_cancel_right b a).symm)⟩
abbrev SquareTableLatin := @p047_l03

theorem p047_l07 : sr (0 : ZMod 4) * sr 1 ≠ sr 1 * sr 0 ∧
    r (1 : ZMod 4) * r 2 = r 2 * r 1 := by decide
abbrev SquareCommutingAndNoncommutingPairs := @p047_l07

abbrev p047_l09 (G : Type*) [Group G] := IsMulCommutative G
abbrev AbelianGroup := @p047_l09

theorem p047_l13 (x y z : DihedralGroup 4) : x * y * z = x * (y * z) := mul_assoc x y z
abbrev SquareAssociativity := @p047_l13

abbrev p047_l24 (n : ℕ) := DihedralGroup n
abbrev PolygonGroup := @p047_l24

theorem p047_l26 (n : ℕ) (_hn : 3 ≤ n) : Nat.card (DihedralGroup n) = 2 * n :=
  DihedralGroup.nat_card
abbrev PolygonSymmetryCount := @p047_l26

theorem exercise_1_2 (i j : ZMod 3) :
    r i * r j = r (i + j) ∧ r i * sr j = sr (j - i) ∧
    sr i * r j = sr (i + j) ∧ sr i * sr j = r (j - i) :=
  ⟨r_mul_r i j, r_mul_sr i j, sr_mul_r i j, sr_mul_sr i j⟩
abbrev TriangleCayleyTable := @exercise_1_2

theorem exercise_1_3 : ¬ IsMulCommutative (DihedralGroup 3) :=
  DihedralGroup.not_commutative (by decide) (by decide)
abbrev TriangleGroupNonabelian := @exercise_1_3

theorem exercise_1_10 {n : ℕ} (a b c x y z : ZMod n) :
    ∃ w : ZMod n, r a * r b * sr x * r c * sr y * sr z * r c = sr w := by
  rw [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, r_mul_sr, sr_mul_r]
  exact ⟨_, rfl⟩
abbrev OddReflectionProduct := @exercise_1_10

theorem exercise_1_11 : ∃ a b c : DihedralGroup 4, a * b = b * c ∧ a ≠ c :=
  ⟨r 1, sr 0, r 3, by decide⟩
abbrev CrossCancellationFails := @exercise_1_11

end Gallian.ContemporaryAbstractAlgebra.Chapter01
