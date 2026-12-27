import Zorich.MathematicalAnalysis2.Chapter10.FunctionalVariation
import Zorich.MathematicalAnalysis2.Chapter10.VelocityLoss

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 108:7–10. Take L(x,u,v) = u². For a constant path c,
-- the second partial is 2c but the product of position and
-- velocity is always zero. Moreover, when f = h = 1, applying
-- h′ to the entire sum would erase the nonzero variation.
theorem formula_10_78_obstruction :
    ∃ L : LagrangianPoint → ℝ, definition_10_4_1 ℝ univ L ∧
      (¬ ∃ G : ℝ → ℝ → ℝ, ∀ (f : differentiableCurves 0 1) (x : Icc (0 : ℝ) 1),
        lagrangianPartial L (trajectory f x.val) 1 = G x (f.val.1 x * f.val.2 x)) ∧
      ∃ d : definition_10_3_1 univ (formula_10_71 0 1 L) (constantPath 1) ℝ,
        (differentialAt d).val (constantPath 1) = 2 ∧
        ∀ g : ℝ → ℝ, (∫ x in (0 : ℝ)..1, g x * curveIntegrand (constantPath 1).val.2 x) = 0 := by
  refine ⟨coordinateSquare 1, coordinateSquareSmooth 1, ?_, ?_⟩
  · rintro ⟨G, factors⟩
    let x : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have test (c : ℝ) : 2 * c = G 0 0 := by
      have value := factors (constantPath c) x
      rw [coordinateSquarePartial, trajectory, curveIntegrandAt _ x.property,
        curveIntegrandAt _ x.property] at value
      change 2 * c = G 0 (c * 0) at value
      rwa [mul_zero] at value
    linarith [test 0, test 1]
  obtain ⟨d, derivative⟩ :=
    formula_10_78_corrected zero_le_one (coordinateSquareSmooth 1) (constantPath 1)
  refine ⟨d, ?_, fun g => ?_⟩
  · rw [derivative]
    calc
      _ = ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x member
        rw [uIcc_of_le zero_le_one] at member
        simp only [coordinateSquarePartial, trajectory, curveIntegrandAt _ member]
        change 2 * (1 : ℝ) * 1 + _ * 0 = 2
        ring
      _ = 2 := by norm_num [intervalIntegral.integral_const]
  calc
    _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x member
      rw [uIcc_of_le zero_le_one] at member
      simp only [curveIntegrandAt _ member]
      exact mul_zero _
    _ = 0 := by simp

abbrev ConstantPathVariationObstruction := formula_10_78_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
