import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentMinimum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {g b A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:50–52. A shorter initial graph cannot in general be
-- pasted to the remaining graph in C¹. Use the first integral
-- of part (a), which restricts to any initial arc, and check
-- directly that this equation suffices for minimality.
theorem descentMinimumOfStationarity (gravity : 0 < g) (ordered : 0 < b)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    {c : ℝ} (stationary : ∀ x ∈ Ioc 0 b, weightedSlope f x = c) :
    IsMinOn (travelTime g) (fixedEndpointCurves ordered.le A B) f := by
  intro k admissible
  let p := curveIntegrand f.val.2
  let q := curveIntegrand k.val.2
  let D := fun x => c * (q x - p x)
  have slopeDifference : IntervalIntegrable D volume 0 b :=
    (((curveIntegrandContinuous k.val.2).sub
      (curveIntegrandContinuous f.val.2)).intervalIntegrable_of_Icc ordered.le).const_mul c
  -- Both graphs have the same horizontal displacement.
  have zero : (∫ x in (0 : ℝ)..b, D x) = 0 := by
    unfold D q p
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((curveIntegrandContinuous k.val.2).intervalIntegrable_of_Icc ordered.le)
      ((curveIntegrandContinuous f.val.2).intervalIntegrable_of_Icc ordered.le),
      horizontalDisplacement ordered fixed, horizontalDisplacement ordered admissible,
      sub_self, mul_zero]
  have tangent (x : ℝ) (inside : x ∈ Ioo 0 b) :
      descentIntegrand f x + D x ≤ descentIntegrand k x := by
    have coefficient := stationary x (Ioo_subset_Ioc_self inside)
    rw [weightedSlope_eq, slopeCoefficient, Function.comp_apply, (graphLengthPartials _).2]
      at coefficient
    change depthWeight x * graphSpeedSlope (p x) = c at coefficient
    have support : graphSpeed (p x) + graphSpeedSlope (p x) * (q x - p x) ≤ graphSpeed (q x) := by
      by_cases same : p x = q x
      · rw [same, sub_self, mul_zero, add_zero]
      exact (graphSpeedStrictSupport same).le
    have density (h : differentiableCurves 0 b) :
        descentIntegrand h x = depthWeight x * graphSpeed (curveIntegrand h.val.2 x) := by
      rw [descentIntegrand, Real.sqrt_div' _ inside.1.le, depthWeight, graphSpeed,
        div_eq_mul_inv, mul_comm]
    unfold D
    rw [density, density, ← coefficient, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left support (by unfold depthWeight; positivity)
  have endPoint := right_mem_Icc.mpr ordered.le
  have comparison := intervalIntegral.integral_mono_on_of_le_Ioo ordered.le
    ((descentIntegrable f endPoint).add slopeDifference) (descentIntegrable k endPoint) tangent
  rw [intervalIntegral.integral_add (descentIntegrable f endPoint) slopeDifference, zero,
    add_zero] at comparison
  exact mul_le_mul_of_nonneg_left comparison (by positivity : 0 ≤ 1 / Real.sqrt (2 * g))

end
end Zorich.MathematicalAnalysis2.Chapter10
