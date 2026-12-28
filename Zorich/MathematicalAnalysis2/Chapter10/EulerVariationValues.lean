import Zorich.MathematicalAnalysis2.Chapter10.EulerParabolas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:27–28. Compare the stationary solutions with nearby
-- curves having the same endpoints. On f = c(x²−x) the functional
-- is a polynomial in c times a fixed strictly positive integral.
def parabolicMass : ℝ := ∫ x in (0 : ℝ)..1, (x - x ^ 2) ^ 5

theorem parabolicMassPositive : 0 < parabolicMass := by
  apply intervalIntegral.integral_pos zero_lt_one
  · exact (continuous_id.sub (continuous_id.pow 2)).pow 5 |>.continuousOn
  · intro x inside
    exact pow_nonneg (by nlinarith [mul_nonneg inside.1.le (sub_nonneg.mpr inside.2)]) 5
  exact ⟨1 / 2, by constructor <;> norm_num, by norm_num⟩

theorem eulerVariationValue (c : ℝ) :
    formula_10_71 0 1 eulerTestPolynomial (parabolicPath c) =
      (-c) ^ 3 * (c - 1) ^ 2 * parabolicMass := by
  rw [parabolicMass, ← intervalIntegral.integral_const_mul, formula_10_71]
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le zero_le_one] at inside
  change curveIntegrand (parabolicPath c).val.1 x ^ 3 *
    (curveIntegrand (parabolicPath c).val.1 x - (x ^ 2 - x)) ^ 2 = _
  rw [curveIntegrandAt _ inside]
  change (c * (x ^ 2 - x)) ^ 3 * (c * (x ^ 2 - x) - (x ^ 2 - x)) ^ 2 = _
  ring

theorem eulerVariationSigns {c : ℝ} (positive : 0 < c) (small : c < 1) :
    let F := formula_10_71 0 1 eulerTestPolynomial
    F (parabolicPath c) < F (parabolicPath 0) ∧
      F (parabolicPath 0) < F (parabolicPath (-c)) := by
  dsimp only
  rw [eulerVariationValue, eulerVariationValue, eulerVariationValue]
  have mass := parabolicMassPositive
  have nonzero := sub_ne_zero.mpr small.ne
  have other : -c - 1 ≠ 0 := by linarith
  simp only [neg_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, neg_neg]
  constructor
  · rw [show (-c) ^ 3 = -(c ^ 3) by ring, neg_mul, neg_mul]
    exact neg_neg_of_pos (by positivity)
  positivity

end
end Zorich.MathematicalAnalysis2.Chapter10
