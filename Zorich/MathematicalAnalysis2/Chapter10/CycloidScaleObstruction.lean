import Zorich.MathematicalAnalysis2.Chapter10.DescentCycloidCoordinates
import Zorich.MathematicalAnalysis2.Chapter10.DescentCoefficientObstruction

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- PDF 111:3–10. The printed substitution does reproduce the
-- printed horizontal coordinate (10.90). Its depth, however,
-- is four times the depth in (10.89).
theorem printedCycloidScale (c b φ : ℝ) :
    cycloidDepth (2 / c ^ 2) (2 * φ) = 4 * depthByAngle c φ ∧
    cycloidHorizontal (2 / c ^ 2) b (2 * φ) = printedDescentCoordinate c b φ := by
  refine ⟨?_, rfl⟩
  rw [cycloidDepth, depthByAngle, Real.cos_two_mul_eq_one_sub]
  ring

-- Set c = 1 and φ = π/4. These satisfy sin φ = c√x
-- for x = 1/2, while the printed value of a gives x = 2.
theorem formula_10_91_obstruction :
    Real.sin (Real.pi / 4) = 1 * Real.sqrt (1 / 2) ∧
    depthByAngle 1 (Real.pi / 4) = 1 / 2 ∧
    cycloidDepth (2 / (1 : ℝ) ^ 2) (2 * (Real.pi / 4)) = 2 ∧
    cycloidDepth (2 / (1 : ℝ) ^ 2) (2 * (Real.pi / 4)) ≠
      depthByAngle 1 (Real.pi / 4) := by
  have square : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    have double := Real.cos_two_mul_eq_one_sub (Real.pi / 4)
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at double
    linarith
  have sine : 0 ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    positivity
  have depth : depthByAngle 1 (Real.pi / 4) = 1 / 2 := by
    rw [depthByAngle, one_pow, div_one, square]
  refine ⟨?_, depth, ?_⟩
  · rw [one_mul, ← square, Real.sqrt_sq sine]
  rw [(printedCycloidScale 1 0 (Real.pi / 4)).1, depth]
  norm_num

abbrev PrintedCycloidScaleMismatch := formula_10_91_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
