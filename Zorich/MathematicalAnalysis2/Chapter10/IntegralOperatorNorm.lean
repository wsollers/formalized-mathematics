import Zorich.MathematicalAnalysis2.Chapter10.IntegralOperator
import Zorich.MathematicalAnalysis2.Chapter10.IntegralFunctionalNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set
open scoped ENNReal

variable {a b : ℝ}

-- PDF 71:14–29. The absolute value of the integral up to x is at
-- most x − a on the unit ball. Take the maximum over the segment.
theorem example_10_2_4_prime (ab : a ≤ b) :
    linearTransformationNorm (primitiveIsLinear a b).toLinearMap = ENNReal.ofReal (b - a) := by
  let A := (primitiveIsLinear a b).toLinearMap
  have bound (f : ScalarCurve ℝ a b) (small : ‖f‖ ≤ 1) : ‖A f‖ ≤ b - a := by
    apply ((A f).norm_le (sub_nonneg.mpr ab)).mpr
    intro x
    exact (curveIntegralBound x.property f small).trans (sub_le_sub x.property.2 le_rfl)
  -- For the constant function one the value at b realizes the bound.
  let endpoint : Icc a b := ⟨b, right_mem_Icc.mpr ab⟩
  letI : Nonempty (Icc a b) := ⟨endpoint⟩
  have equality : ‖A 1‖ = b - a := by
    apply le_antisymm (bound 1 norm_one.le)
    exact (integralOfConstantOne ab).ge.trans ((A 1).norm_coe_le_norm endpoint)
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply le_antisymm
  · exact iSup₂_le fun f unit => ENNReal.ofReal_le_ofReal (bound f unit.le)
  exact le_iSup₂_of_le (1 : ScalarCurve ℝ a b) norm_one (ENNReal.ofReal_le_ofReal equality.ge)

abbrev VariableUpperLimitOperatorNorm := @example_10_2_4_prime

end Zorich.MathematicalAnalysis2.Chapter10
