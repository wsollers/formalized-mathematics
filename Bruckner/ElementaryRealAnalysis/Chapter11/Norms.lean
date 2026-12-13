import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! §11.2. The ambient norm and distance on `Rn n` remain Euclidean.
The two other lengths in Exercises 11.2.6–7 are functions on these same vectors. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open scoped RealInnerProductSpace

variable {n : ℕ}

theorem definition_11_3 (x : Rn n) : ‖x‖ = Real.sqrt (∑ i, (x i) ^ 2) := by
  rw [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg x)]

abbrev EuclideanNormByCoordinates := @definition_11_3

theorem p669_l26 (x : Rn n) : 0 ≤ ‖x‖ := norm_nonneg x

abbrev EuclideanNormNonnegative := @p669_l26

theorem p669_l27 (x : Rn n) : ‖x‖ = dist x 0 := (dist_zero_right x).symm

abbrev EuclideanNormIsDistanceFromOrigin := @p669_l27

theorem p669_l28 (x y : ℝ) : ‖(!₂[x, y] : Rn 2)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [definition_11_3, Fin.sum_univ_two] <;> rfl

abbrev PlanarVectorLength := p669_l28

theorem definition_11_4 (x y : Rn n) : dist x y = ‖x - y‖ := dist_eq_norm x y

abbrev EuclideanDistanceBySubtraction := @definition_11_4

theorem p669_l34 (x y : Rn n) : ‖x - y‖ = Real.sqrt (∑ i, (x i - y i) ^ 2) :=
  definition_11_3 (x - y)

abbrev EuclideanDistanceByCoordinates := @p669_l34

theorem figure_11_1 (x y : Rn 2) :
    x + (y - x) = y ∧ dist x 0 = ‖x‖ ∧ dist y 0 = ‖y‖ ∧ ‖y - x‖ = dist x y := by
  refine ⟨by rw [add_comm, sub_add_cancel], dist_zero_right _, dist_zero_right _, ?_⟩
  rw [dist_comm, dist_eq_norm]

abbrev PlanarDisplacementAndTriangleLengths := figure_11_1

theorem p670_l18 (x : Rn n) :
    ‖x‖ ^ 2 = ⟪x, x⟫_ℝ ∧ ‖x‖ = Real.sqrt ⟪x, x⟫_ℝ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg x)]
  exact ⟨rfl, rfl⟩

abbrev LengthFromSelfProduct := @p670_l18

theorem theorem_11_5 (x y : Rn n) : |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ :=
  abs_real_inner_le_norm x y

abbrev EuclideanCauchySchwarz := @theorem_11_5

theorem p670_l28 (x y : Rn n) (t : ℝ) :
    0 ≤ ⟪x - t • y, x - t • y⟫_ℝ := real_inner_self_nonneg

abbrev NonnegativeSquaredResidual := @p670_l28

theorem p670_l31 (x y : Rn n) (t : ℝ) :
    ⟪x - t • y, x - t • y⟫_ℝ =
      ⟪x, x⟫_ℝ - 2 * ⟪x, y⟫_ℝ * t + ⟪y, y⟫_ℝ * t ^ 2 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm x y]
  ring

abbrev ResidualQuadraticExpansion := @p670_l31

-- At x = y = 0 the polynomial vanishes identically, not just at its vertex.
theorem p670_l33_counterexample :
    ∃ x y : Rn 1, ∃ s t : ℝ, s ≠ t ∧
      (∀ r : ℝ, 0 ≤ ⟪x - r • y, x - r • y⟫_ℝ) ∧
      ⟪x - s • y, x - s • y⟫_ℝ = 0 ∧ ⟪x - t • y, x - t • y⟫_ℝ = 0 := by
  refine ⟨0, 0, 0, 1, zero_ne_one, p670_l28 _ _, ?_, ?_⟩ <;> simp

abbrev ZeroResidualHasDistinctRoots := p670_l33_counterexample

theorem p670_l33_corrected (x y : Rn n) (hy : y ≠ 0) :
    0 < ⟪y, y⟫_ℝ ∧ ∀ s t : ℝ,
      ⟪x - s • y, x - s • y⟫_ℝ = 0 → ⟪x - t • y, x - t • y⟫_ℝ = 0 → s = t := by
  refine ⟨real_inner_self_pos.mpr hy, ?_⟩
  intro s t hs ht
  apply smul_left_injective ℝ hy
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hs)).symm.trans
    (sub_eq_zero.mp (inner_self_eq_zero.mp ht))

abbrev NonzeroDirectionGivesAtMostOneRoot := @p670_l33_corrected

theorem p670_l35 (x y : Rn n) :
    4 * ⟪x, y⟫_ℝ ^ 2 - 4 * ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ ≤ 0 := by
  have hd : discrim ⟪y, y⟫_ℝ (-2 * ⟪x, y⟫_ℝ) ⟪x, x⟫_ℝ ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h := p670_l28 x y t
    rw [p670_l31] at h
    linear_combination h
  unfold discrim at hd
  linear_combination hd

abbrev ResidualDiscriminantNonpositive := @p670_l35

theorem p671_l05 (x y : Rn n) : ⟪x, y⟫_ℝ ^ 2 ≤ ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ := by
  linear_combination p670_l35 x y / 4

abbrev SquaredCauchySchwarzByDiscriminant := @p671_l05

theorem theorem_11_6_i (x : Rn n) : 0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0) :=
  ⟨norm_nonneg _, norm_eq_zero⟩

abbrev EuclideanNormDefiniteness := @theorem_11_6_i

theorem theorem_11_6_ii (x : Rn n) (a : ℝ) : ‖a • x‖ = |a| * ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs]

abbrev EuclideanNormHomogeneity := @theorem_11_6_ii

theorem theorem_11_6_iii (x y : Rn n) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y

abbrev EuclideanNormTriangleInequality := @theorem_11_6_iii

theorem theorem_11_6 (x y : Rn n) (a : ℝ) :
    (0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧ ‖a • x‖ = |a| * ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨theorem_11_6_i x, theorem_11_6_ii x a, theorem_11_6_iii x y⟩

abbrev EuclideanNormProperties := @theorem_11_6

theorem p671_l19 (x y : Rn n) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_add_sq_real x y

abbrev SquaredNormOfSum := @p671_l19

-- The last expression on printed p. 649 squares the sum of the *squares*.
theorem p671_l20_counterexample :
    ∃ x y : Rn 1, ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 ≠ (‖x‖ ^ 2 + ‖y‖ ^ 2) ^ 2 := by
  have h : ‖(!₂[(2 : ℝ)] : Rn 1)‖ = 2 := by
    rw [definition_11_3, Fin.sum_univ_one]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
  exact ⟨!₂[(2 : ℝ)], 0, by norm_num [h]⟩

abbrev SumOfSquaresCannotReplaceSumOfLengths := p671_l20_counterexample

theorem p671_l20_corrected (x y : Rn n) :
    ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 ∧
    ‖x‖ ^ 2 + 2 * ‖x‖ * ‖y‖ + ‖y‖ ^ 2 = (‖x‖ + ‖y‖) ^ 2 := by
  rw [p671_l19]
  have h := (le_abs_self _).trans (theorem_11_5 x y)
  exact ⟨by linear_combination 2 * h, by ring⟩

abbrev SquaredTriangleBoundByCauchySchwarz := @p671_l20_corrected

theorem theorem_11_7_i (x y : Rn n) : 0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y) :=
  ⟨dist_nonneg, dist_eq_zero⟩

abbrev EuclideanDistanceDefiniteness := @theorem_11_7_i

theorem theorem_11_7_ii (x y : Rn n) : dist x y = dist y x := dist_comm x y

abbrev EuclideanDistanceSymmetry := @theorem_11_7_ii

theorem theorem_11_7_iii (x y z : Rn n) : dist x z ≤ dist x y + dist y z :=
  dist_triangle x y z

abbrev EuclideanDistanceTriangleInequality := @theorem_11_7_iii

theorem theorem_11_7 (x y z : Rn n) :
    (0 ≤ dist x y ∧ (dist x y = 0 ↔ x = y)) ∧ dist x y = dist y x ∧
    dist x z ≤ dist x y + dist y z :=
  ⟨theorem_11_7_i x y, theorem_11_7_ii x y, theorem_11_7_iii x y z⟩

abbrev EuclideanMetricProperties := @theorem_11_7

theorem p672_l14 (x y z : Rn n) :
    (x - y) + (y - z) = x - z ∧ ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  have h := sub_add_sub_cancel x y z
  exact ⟨h, by simpa only [h] using theorem_11_6_iii (x - y) (y - z)⟩

abbrev TriangleInequalityForSuccessiveDisplacements := @p672_l14

abbrev oneNorm (x : Rn n) : ℝ := ∑ i, |x i|

abbrev SumOfAbsoluteCoordinates := @oneNorm

abbrev maxNorm (x : Rn n) : ℝ := ‖(fun i => x i)‖

abbrev SupremumCoordinateNorm := @maxNorm

end Bruckner.ElementaryRealAnalysis.Chapter11
