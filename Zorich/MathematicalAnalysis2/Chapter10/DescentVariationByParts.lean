import Zorich.MathematicalAnalysis2.Chapter10.WeightedSlopeDerivative
import Zorich.MathematicalAnalysis2.Chapter10.StationaryVariation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {b A B : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:43–46. Differentiate the product away from zero.
-- Each summand is integrable, even though the derivative of
-- the weighted slope alone need not be integrable at zero.
theorem descentVariationByParts (ordered : 0 < b)
    {r : ℝ → ℝ} (continuous : ContinuousOn r (Icc 0 b))
    (rate : ∀ x ∈ Ioc 0 b, HasDerivWithinAt (weightedSlope f) (slopeRate r x) (Icc 0 b) x)
    (h : differentiableCurves 0 b)
    (left : curveIntegrand h.val.1 0 = 0) (right : curveIntegrand h.val.1 b = 0) :
    (∫ x in (0 : ℝ)..b, weightedSlope f x * curveIntegrand h.val.2 x) =
      ∫ x in (0 : ℝ)..b, (lagrangianPartial descentLagrangian (trajectory f x) 1 -
        slopeRate r x) * curveIntegrand h.val.1 x := by
  obtain ⟨H, regular, factor⟩ := releaseQuotient ordered h left
  have firstTerm : IntervalIntegrable
      (fun x => slopeRate r x * curveIntegrand h.val.1 x) volume 0 b := by
    apply (weightedIntegrable ordered (continuous.mul regular)).congr_uIoo
    intro x inside
    rw [uIoo_of_le ordered.le] at inside
    have positive : 0 < x := inside.1
    simp only [slopeRate, factor x, Pi.mul_apply]
    field_simp
  have secondTerm : IntervalIntegrable
      (fun x => weightedSlope f x * curveIntegrand h.val.2 x) volume 0 b := by
    apply (weightedIntegrable ordered
      ((slopeCoefficientContinuous f).mul (curveIntegrandContinuous h.val.2))).congr_uIoo
    intro x _
    simp only [weightedSlope_eq, mul_assoc, Pi.mul_apply]
  have product := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered.le
    (releaseProductContinuous f regular factor) (fun x inside => by
      have member := Ioo_subset_Icc_self inside
      have neighborhood := Icc_mem_nhds inside.1 inside.2
      have derivative : HasDerivWithinAt (curveIntegrand h.val.1)
          (curveIntegrand h.val.2 x) (Icc 0 b) x := by
        rw [curveIntegrandAt _ member]
        exact h.property ⟨x, member⟩
      exact ((rate x ⟨inside.1, inside.2.le⟩).hasDerivAt neighborhood).mul
        (derivative.hasDerivAt neighborhood)) (firstTerm.add secondTerm)
  rw [intervalIntegral.integral_add firstTerm secondTerm, left, right, mul_zero,
    mul_zero, sub_zero] at product
  simp only [(descentPartials _).1, zero_sub, neg_mul, intervalIntegral.integral_neg]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans product)

end
end Zorich.MathematicalAnalysis2.Chapter10
