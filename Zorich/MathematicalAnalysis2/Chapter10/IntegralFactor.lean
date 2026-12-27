import Zorich.MathematicalAnalysis2.Chapter10.VariationalFactors
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b : ℝ}

-- PDF 107:21–22. Integration is linear by Example 3 of §10.2.
-- Example 3′ gives the finite norm b−a, hence continuity.
def integralFactor (ordered : a ≤ b) :
    continuousLinearSubspace ℝ (ScalarCurve ℝ a b) ℝ := by
  let linear := integralIsLinear (right_mem_Icc.mpr ordered)
  refine ⟨linear.toLinearMap, (finiteLinearNorm_iff_continuous linear.toLinearMap).mp ?_⟩
  rw [example_10_2_3_prime ordered]
  exact ENNReal.ofReal_lt_top

-- Changing the integrand by h changes the integral by exactly
-- the integral of h. The differential therefore has no dependence
-- on the base function g.
theorem p107_l21 (ordered : a ≤ b) :
    definition_10_2_1 ℝ (formula_10_75 a b) ∧ Continuous (formula_10_75 a b) ∧
      ∀ g, ∃ d : definition_10_3_1 univ (formula_10_75 a b) g ℝ,
        differentialAt d = integralFactor ordered ∧
        ∀ h, (differentialAt d).val h = ∫ x in a..b, curveIntegrand h x := by
  refine ⟨integralIsLinear (right_mem_Icc.mpr ordered), (integralFactor ordered).property,
    fun g => ?_⟩
  obtain ⟨d, derivative⟩ := example_10_3_2 (integralFactor ordered) g
  refine ⟨d, derivative, fun h => ?_⟩
  exact congrArg (fun A : continuousLinearSubspace ℝ (ScalarCurve ℝ a b) ℝ => A.val h) derivative

abbrev DifferentialOfIntegralFactor := @p107_l21

end
end Zorich.MathematicalAnalysis2.Chapter10
