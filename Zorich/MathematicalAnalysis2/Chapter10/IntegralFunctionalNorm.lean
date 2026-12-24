import Zorich.MathematicalAnalysis2.Chapter10.IntegralFunctional
import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformationNorm
import Mathlib.Topology.ContinuousMap.Compact

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set MeasureTheory
open scoped ENNReal

variable {a b x : ℝ}

-- The bound by the integral of one holds up to any point of the segment.
theorem curveIntegralBound (inside : x ∈ Icc a b) (f : ScalarCurve ℝ a b) (small : ‖f‖ ≤ 1) :
    ‖∫ t in a..x, curveIntegrand f t‖ ≤ x - a := by
  have subinterval : Icc a x ⊆ Icc a b := Icc_subset_Icc_right inside.2
  have integrable : IntervalIntegrable (curveIntegrand f) volume a x := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le inside.1]
    exact (curveIntegrandContinuous f).mono subinterval
  calc
    _ ≤ ∫ t in a..x, ‖curveIntegrand f t‖ :=
      intervalIntegral.norm_integral_le_integral_norm inside.1
    _ ≤ ∫ _ in a..x, (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on inside.1 integrable.norm intervalIntegrable_const
      intro t member
      rw [curveIntegrandAt f (subinterval member)]
      exact (f.norm_coe_le_norm _).trans small
    _ = x - a := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

theorem integralOfConstantOne (ab : a ≤ b) :
    ‖∫ t in a..b, curveIntegrand (1 : ScalarCurve ℝ a b) t‖ = b - a := by
  have same : (∫ t in a..b, curveIntegrand (1 : ScalarCurve ℝ a b) t) = ∫ _ in a..b, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t member
    rw [uIcc_of_le ab] at member
    exact curveIntegrandAt _ member
  rw [same, intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ab)]

-- PDF 71:3–13. At the right endpoint the bound is b − a and
-- the constant function one realizes it.
theorem example_10_2_3_prime (ab : a ≤ b) :
    linearTransformationNorm (integralIsLinear (right_mem_Icc.mpr ab)).toLinearMap =
      ENNReal.ofReal (b - a) := by
  let A := (integralIsLinear (right_mem_Icc.mpr ab)).toLinearMap
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply le_antisymm
  · exact iSup₂_le fun f unit =>
      ENNReal.ofReal_le_ofReal (curveIntegralBound (right_mem_Icc.mpr ab) f unit.le)
  letI : Nonempty (Icc a b) := ⟨⟨b, right_mem_Icc.mpr ab⟩⟩
  exact le_iSup₂_of_le (1 : ScalarCurve ℝ a b) norm_one
    (ENNReal.ofReal_le_ofReal (integralOfConstantOne ab).ge)

abbrev DefiniteIntegralFunctionalNorm := @example_10_2_3_prime

end Zorich.MathematicalAnalysis2.Chapter10
