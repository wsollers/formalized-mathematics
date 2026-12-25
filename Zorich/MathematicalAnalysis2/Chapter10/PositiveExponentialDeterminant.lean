import Zorich.MathematicalAnalysis2.Chapter10.ExponentialInverse
import Mathlib.LinearAlgebra.Determinant

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- PDF 89:8. Over the reals exp A is the square of exp(A/2),
-- whose determinant is nonzero by the inverse identity of Exercise 2(c).
theorem exercise_10_3_4_c {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] (A : X →L[ℝ] X) :
    0 < LinearMap.det (formula_10_37 A).toLinearMap := by
  let B := (2 : ℝ)⁻¹ • A
  have halves : B + B = A := by
    unfold B
    rw [← two_smul ℝ, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have square : formula_10_37 A = formula_10_37 B * formula_10_37 B :=
    halves ▸ exercise_10_3_2_b (Commute.refl B)
  have inverse := (exponentialInverseProducts (example_10_3_7 B).2
    (example_10_3_7 (-B)).2).2
  have product := congrArg (fun T : X →L[ℝ] X => LinearMap.det T.toLinearMap) inverse
  change LinearMap.det (formula_10_37 B * formula_10_37 (-B)).toLinearMap =
    LinearMap.det (1 : Module.End ℝ X) at product
  rw [ContinuousLinearMap.toLinearMap_mul, map_mul, map_one] at product
  rw [square, ContinuousLinearMap.toLinearMap_mul, map_mul, ← pow_two]
  exact sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one product)

abbrev PositivityOfRealExponentialDeterminant := @exercise_10_3_4_c

end
end Zorich.MathematicalAnalysis2.Chapter10
