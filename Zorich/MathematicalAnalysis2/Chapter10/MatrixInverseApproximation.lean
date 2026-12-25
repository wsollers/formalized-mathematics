import Zorich.MathematicalAnalysis2.Chapter10.OperatorInverseDifferential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology
open scoped Matrix.Norms.L2Operator

variable {K : Type*} [RCLike K] {n : ℕ}
local notation "Square" => Matrix (Fin n) (Fin n) K
local notation "E" => EuclideanSpace K (Fin n)
local notation "T" => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := K)

-- The two matrix inverse identities act on Euclidean vectors as
-- the two inverse identities in Example 6.
private theorem inverseMatrixOperator (A : Square) (regular : IsUnit A.det) :
    T A ∈ invertibleOperators K E E ∧ operatorInverse (T A) = T A⁻¹ := by
  have left : Function.LeftInverse (T A⁻¹) (T A) := by
    intro x
    change (T A⁻¹ * T A) x = x
    rw [← map_mul, A.nonsing_inv_mul regular, map_one]
    rfl
  have right : Function.RightInverse (T A⁻¹) (T A) := by
    intro y
    change (T A * T A⁻¹) y = y
    rw [← map_mul, A.mul_nonsing_inv regular, map_one]
    rfl
  exact ⟨⟨T A⁻¹, left, right⟩, operatorInverse_eq left right⟩

-- PDF 85:23–29. Interpret the first approximation as an error o(h).
-- The operator norm on matrices induces convergence of their entries.
theorem p085_l23 (A : Square) (regular : IsUnit A.det) :
    (∀ᶠ h : Square in 𝓝 0, IsUnit (A + h).det) ∧
    (fun h : Square => (A + h)⁻¹ - (A⁻¹ - A⁻¹ * h * A⁻¹)) =o[𝓝 0] (fun h => h) := by
  have nearby : ∀ᶠ h : Square in 𝓝 0, IsUnit (A + h).det := by
    have continuous : Continuous (fun h : Square => (A + h).det) :=
      (continuous_const.add continuous_id).matrix_det
    have nonzero : (A + 0).det ≠ 0 := by simpa only [add_zero] using regular.ne_zero
    simpa only [isUnit_iff_ne_zero] using continuous.continuousAt.eventually_ne nonzero
  have isometry : Isometry T := by
    apply Isometry.of_dist_eq
    intro M N
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl
  have tends : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using isometry.continuous.tendsto 0
  obtain ⟨member, inverse⟩ := inverseMatrixOperator A regular
  have expansion := (formula_10_33 member).comp_tendsto tends
  refine ⟨nearby, IsLittleO.of_bound ?_⟩
  intro ε pos
  filter_upwards [nearby, expansion.bound pos] with h perturbed estimate
  change ‖T ((A + h)⁻¹ - (A⁻¹ - A⁻¹ * h * A⁻¹))‖ ≤ ε * ‖T h‖
  rw [map_sub, map_sub, map_mul, map_mul, ← (inverseMatrixOperator (A + h) perturbed).2,
    map_add, ← inverse]
  exact estimate

abbrev FirstApproximationToMatrixInverse := @p085_l23

end
end Zorich.MathematicalAnalysis2.Chapter10
