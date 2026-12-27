import Zorich.MathematicalAnalysis2.Chapter10.FixedEndpointVariations
import Zorich.MathematicalAnalysis2.Chapter10.VelocityAlongTrajectory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 108:17–25. Apply integration by parts to the term involving
-- h′. Both endpoint products vanish since h is a tangent vector
-- to the affine space of curves with the prescribed endpoints.
theorem formula_10_79_corrected {ordered : a ≤ b}
    (smooth : continuousOrder ℝ univ L 2) {f : differentiableCurves a b}
    (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves ordered A B) :
    ∃ (d : definition_10_3_1 univ (formula_10_71 a b L) f ℝ) (D : ℝ → ℝ),
      ContinuousOn D (Icc a b) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt (velocityPartial L ∘ trajectory f) (D x) (Icc a b) x) ∧
      ∀ h ∈ (fixedEndpointCurves ordered A B).direction, (differentialAt d).val h =
        ∫ x in a..b, (lagrangianPartial L (trajectory f x) 1 - D x) * curveIntegrand h.val.1 x := by
  have first := (velocityPartialRegular smooth).1
  obtain ⟨d, variation⟩ := formula_10_78_corrected ordered first f
  obtain ⟨D, continuousD, derivative⟩ := velocityAlongTrajectory smooth regular
  refine ⟨d, D, continuousD, derivative, fun h tangent => ?_⟩
  obtain ⟨left, right⟩ := (p108_l12 fixed h).mp tangent
  let P := fun x => lagrangianPartial L (trajectory f x) 1
  let Q := velocityPartial L ∘ trajectory f
  have position : ContinuousOn P (Icc a b) :=
    (lagrangianPartial_continuous first 1).comp_continuousOn (trajectoryContinuous f)
  have velocity : ContinuousOn Q (Icc a b) :=
    (lagrangianPartial_continuous first 2).comp_continuousOn (trajectoryContinuous f)
  have integrable {g : ℝ → ℝ} (continuous : ContinuousOn g (Icc a b)) :
      IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ordered]
  have slope (x : ℝ) (member : x ∈ Icc a b) :
      HasDerivWithinAt (curveIntegrand h.val.1) (curveIntegrand h.val.2 x) (Icc a b) x := by
    rw [curveIntegrandAt _ member]
    exact h.property ⟨x, member⟩
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (u := Q) (v := curveIntegrand h.val.1)
    (by rw [uIcc_of_le ordered]; exact derivative)
    (by rw [uIcc_of_le ordered]; exact slope)
    (integrable continuousD) (integrable (curveIntegrandContinuous h.val.2))
  rw [left, right, mul_zero, mul_zero, sub_zero] at parts
  rw [variation]
  have firstTerm : IntervalIntegrable (fun x => P x * curveIntegrand h.val.1 x) volume a b :=
    integrable (position.mul (curveIntegrandContinuous h.val.1))
  have secondTerm : IntervalIntegrable (fun x => Q x * curveIntegrand h.val.2 x) volume a b :=
    integrable (velocity.mul (curveIntegrandContinuous h.val.2))
  have lastTerm : IntervalIntegrable (fun x => D x * curveIntegrand h.val.1 x) volume a b :=
    integrable (continuousD.mul (curveIntegrandContinuous h.val.1))
  change (∫ x in a..b, P x * curveIntegrand h.val.1 x + Q x * curveIntegrand h.val.2 x) = _
  rw [intervalIntegral.integral_add firstTerm secondTerm, parts, zero_sub, ← sub_eq_add_neg,
    ← intervalIntegral.integral_sub firstTerm lastTerm]
  apply intervalIntegral.integral_congr
  intro x _
  exact (sub_mul (P x) (D x) (curveIntegrand h.val.1 x)).symm

abbrev FixedEndpointVariationByParts := @formula_10_79_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
