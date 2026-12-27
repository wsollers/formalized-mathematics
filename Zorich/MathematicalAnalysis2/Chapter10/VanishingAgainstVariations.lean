import Zorich.MathematicalAnalysis2.Chapter10.EndpointTestFunction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 112:29–34, Problem 3(a). Use h″ = φ with zero endpoint
-- values as a test function. Integration by parts gives the
-- negative of the integral of (h′)². Continuity forces h′ to
-- vanish on the closed segment and then φ = h″ vanishes too.
theorem exercise_10_6_3_a {a b : ℝ} (ordered : a < b) {φ : ℝ → ℝ}
    (regular : ContinuousOn φ (Icc a b))
    (tests : ∀ g : differentiableCurves a b, twiceContinuouslyDifferentiableCurve g →
      curveIntegrand g.val.1 a = 0 → curveIntegrand g.val.1 b = 0 →
      (∫ x in a..b, φ x * curveIntegrand g.val.1 x) = 0) :
    ∀ x ∈ Icc a b, φ x = 0 := by
  obtain ⟨h, v, left, right, first, continuous, second⟩ := endpointTestFunction ordered regular
  obtain ⟨g, admissible, agrees⟩ := restrictTwiceDifferentiable first continuous second regular
  have tested : (∫ x in a..b, φ x * h x) = 0 := by
    refine Eq.trans ?_ (tests g admissible
      ((agrees (left_mem_Icc.mpr ordered.le)).trans left)
      ((agrees (right_mem_Icc.mpr ordered.le)).trans right))
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    exact congrArg (φ x * ·) (agrees inside).symm
  have integrable : IntervalIntegrable φ volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ordered.le]
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := v) (v := h)
    (by rw [uIcc_of_le ordered.le]; exact second) (fun x _ => first x)
    integrable (continuous.intervalIntegrable _ _)
  rw [left, right, tested, mul_zero, mul_zero, sub_zero, sub_zero] at parts
  have zero : EqOn v (fun _ => 0) (Icc a b) := by
    intro x inside
    change v x = 0
    by_contra nonzero
    have positive := intervalIntegral.integral_pos (f := fun t => v t * v t) ordered
      (continuous.mul continuous).continuousOn (fun t _ => mul_self_nonneg (v t))
      ⟨x, inside, mul_self_pos.mpr nonzero⟩
    exact positive.ne' parts
  intro x inside
  have flat := (hasDerivWithinAt_const x (Icc a b) (0 : ℝ)).congr_of_mem
    (fun _ member => zero member) inside
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc ordered x inside)
    (second x inside).hasDerivWithinAt flat

-- The nondegenerate interval convention matters. On a singleton
-- the constant function one passes every test.
theorem singletonVariationTests (a : ℝ) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc a a) ∧ φ a ≠ 0 ∧
      ∀ h : ℝ → ℝ, (∫ x in a..a, φ x * h x) = 0 :=
  ⟨fun _ => 1, continuousOn_const, one_ne_zero, fun _ => intervalIntegral.integral_same⟩

abbrev VanishingAgainstEndpointVariations := @exercise_10_6_3_a

end
end Zorich.MathematicalAnalysis2.Chapter10
