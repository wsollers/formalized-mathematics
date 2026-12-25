import Zorich.MathematicalAnalysis2.Chapter10.PolynomialDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Polynomial
open scoped ENNReal

attribute [local instance] polynomialNormedGroup polynomialNormedSpace

-- PDF 77:47–49. Multiplication by the independent variable.
def multiplyByX : ℝ[X] →ₗ[ℝ] ℝ[X] := LinearMap.mulLeft ℝ X

-- Integrating x² P(x)² ≤ P(x)² gives the upper bound.
private theorem multiplicationBound (P : ℝ[X]) : ‖multiplyByX P‖ ≤ ‖P‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [polynomialNormSquared, polynomialNormSquared]
  apply intervalIntegral.integral_mono_on zero_le_one
    (((multiplyByX P).continuous.pow 2).intervalIntegrable _ _)
    ((P.continuous.pow 2).intervalIntegrable _ _)
  intro x inside
  change eval x (X * P) ^ 2 ≤ _
  rw [eval_mul, eval_X, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ inside.1 inside.2)

-- On X^n the square of the dilation ratio is (2n+1)/(2n+3).
-- Every proposed bound M must therefore satisfy the following inequality.
private theorem monomialEstimate (M : ℝ) (bound : ∀ P, ‖multiplyByX P‖ ≤ M * ‖P‖) (n : ℕ) :
    2 * (n : ℝ) + 1 ≤ M ^ 2 * (2 * n + 3) := by
  have estimate := pow_le_pow_left₀ (norm_nonneg _) (bound (X ^ n)) 2
  change ‖(X : ℝ[X]) * X ^ n‖ ^ 2 ≤ _ at estimate
  rw [← pow_succ', mul_pow, monomialNormSquared, monomialNormSquared, Nat.cast_add,
    Nat.cast_one, ← mul_div_assoc, mul_one] at estimate
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at estimate
  linarith

theorem exercise_10_2_5_b : linearTransformationNorm multiplyByX = 1 := by
  apply le_antisymm
  · rw [(formula_10_26 multiplyByX).1.trans (formula_10_26 multiplyByX).2]
    apply iSup₂_le
    intro P unit
    exact (ENNReal.ofReal_le_ofReal ((multiplicationBound P).trans_eq unit)).trans_eq
      ENNReal.ofReal_one
  by_contra! small
  let M := (linearTransformationNorm multiplyByX).toReal
  have finite := small.trans ENNReal.one_lt_top
  have below : M < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal finite.ne ENNReal.one_ne_top).mpr small
  have bound (P : ℝ[X]) : ‖multiplyByX P‖ ≤ M * ‖P‖ := by
    have estimate := formula_10_27 ((p066_l23 ℝ _ _).symm multiplyByX) finite (fun _ => P)
    rw [Fin.prod_univ_one] at estimate
    exact estimate
  -- Choose n large enough that the deficit 2/(2n+3) is below 1-M².
  have nonnegative : 0 ≤ M := ENNReal.toReal_nonneg
  have gap : 0 < 1 - M ^ 2 := by nlinarith
  obtain ⟨n, close⟩ := exists_nat_one_div_lt gap
  rw [div_lt_iff₀ (by positivity)] at close
  linarith [monomialEstimate M bound n]

abbrev NormOfMultiplicationByVariable := exercise_10_2_5_b

end
end Zorich.MathematicalAnalysis2.Chapter10
