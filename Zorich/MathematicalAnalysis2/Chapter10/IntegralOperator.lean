import Zorich.MathematicalAnalysis2.Chapter10.IntegralFunctional
import Mathlib.Topology.ContinuousMap.Compact

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b : ℝ}

-- PDF 67:7–10. When the upper endpoint changes from y to x,
-- only the interval between them contributes to the difference.
theorem primitiveLipschitz (f : ScalarCurve ℝ a b) :
    LipschitzWith ‖f‖₊ (fun x : Icc a b => ∫ t in a..x.val, curveIntegrand f t) := by
  have integrable (x : Icc a b) :
      IntervalIntegrable (curveIntegrand f) volume a x.val := by
    apply ContinuousOn.intervalIntegrable_of_Icc x.property.1
    exact (curveIntegrandContinuous f).mono (Icc_subset_Icc_right x.property.2)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  change dist (∫ t in a..x.val, curveIntegrand f t) (∫ t in a..y.val, curveIntegrand f t)
    ≤ ‖f‖ * dist x.val y.val
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (integrable x) (integrable y),
    Real.dist_eq]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have inside := uIcc_subset_Icc y.property x.property (uIoc_subset_uIcc ht)
  rw [curveIntegrandAt f inside]
  exact f.norm_coe_le_norm ⟨t,inside⟩

def primitiveCurve (f : ScalarCurve ℝ a b) : ScalarCurve ℝ a b :=
  ⟨fun x => ∫ t in a..x.val, curveIntegrand f t, (primitiveLipschitz f).continuous⟩

-- With x fixed, both linearity laws are those for an integral
-- over [a,x]. Equality at every x gives equality of the curves.
theorem primitiveIsLinear (a b : ℝ) :
    definition_10_2_1 ℝ (primitiveCurve (a := a) (b := b)) := by
  constructor
  · intro f g
    exact ContinuousMap.ext fun x => (integralIsLinear x.property).additive f g
  intro c f
  exact ContinuousMap.ext fun x => (integralIsLinear x.property).homogeneous c f

theorem example_10_2_4 (a b : ℝ) :
    ∃! A : linearOperators ℝ (ScalarCurve ℝ a b),
      ∀ f (x : Icc a b), A f x = ∫ t in a..x.val, curveIntegrand f t := by
  obtain ⟨A,formula,unique⟩ := linearTransformation_iff_unique_map.mp (primitiveIsLinear a b)
  refine ⟨A, fun f x => congrArg (fun g : ScalarCurve ℝ a b => g x) (congrFun formula f), ?_⟩
  intro B agrees
  exact unique B (funext fun f => ContinuousMap.ext (agrees f))

abbrev VariableUpperLimitOperator := @example_10_2_4

end
end Zorich.MathematicalAnalysis2.Chapter10
