import Zorich.MathematicalAnalysis2.Chapter10.VelocityAlongTrajectory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b : ℝ} {φ : ℝ → ℝ}

-- PDF 112:29–34, cited on PDF 108:30. Integrate twice, then
-- subtract the line joining the endpoint values. This supplies
-- a test function h with h(a) = h(b) = 0 and h″ = φ.
theorem endpointTestFunction (ordered : a < b) (regular : ContinuousOn φ (Icc a b)) :
    ∃ h v : ℝ → ℝ, h a = 0 ∧ h b = 0 ∧
      (∀ x, HasDerivAt h (v x) x) ∧ Continuous v ∧
      ∀ x ∈ Icc a b, HasDerivAt v (φ x) x := by
  -- Constant extension allows the ordinary fundamental theorem
  -- even at a and b, without any assumption on φ outside [a,b].
  let p := IccExtend ordered.le ((Icc a b).restrict φ)
  have continuous : Continuous p :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp regular)
  let P := fun t => ∫ x in a..t, p x
  let H := fun t => ∫ x in a..t, P x
  have first (t : ℝ) : HasDerivAt P (p t) t :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have primitive : Continuous P := continuous_iff_continuousAt.mpr fun t => (first t).continuousAt
  have second (t : ℝ) : HasDerivAt H (P t) t :=
    intervalIntegral.integral_hasDerivAt_right (primitive.intervalIntegrable _ _)
      primitive.aestronglyMeasurable.stronglyMeasurableAtFilter primitive.continuousAt
  let slope := H b / (b - a)
  refine ⟨fun x => H x - slope * (x - a), fun x => P x - slope, ?_, ?_, ?_,
    primitive.sub continuous_const, ?_⟩
  · simp [H]
  · exact sub_eq_zero.mpr (div_mul_cancel₀ (H b) (sub_ne_zero.mpr ordered.ne')).symm
  · intro x
    have test := (second x).sub (((hasDerivAt_id' x).sub_const a).const_mul slope)
    rw [mul_one] at test
    exact test
  intro x member
  have same : p x = φ x := IccExtend_of_mem ordered.le _ member
  rw [← same]
  exact (first x).sub_const slope

-- Restrict the function and its first two derivatives to the
-- closed segment, using the C¹ curves of (10.71) at each stage.
theorem restrictTwiceDifferentiable {h v : ℝ → ℝ}
    (first : ∀ x, HasDerivAt h (v x) x) (continuous : Continuous v)
    (second : ∀ x ∈ Icc a b, HasDerivAt v (φ x) x) (regular : ContinuousOn φ (Icc a b)) :
    ∃ g : differentiableCurves a b, twiceContinuouslyDifferentiableCurve g ∧
      EqOn (curveIntegrand g.val.1) h (Icc a b) := by
  have base : Continuous h := continuous_iff_continuousAt.mpr fun x => (first x).continuousAt
  let H : ScalarCurve ℝ a b := ⟨fun x => h x, base.comp continuous_subtype_val⟩
  let V : ScalarCurve ℝ a b := ⟨fun x => v x, continuous.comp continuous_subtype_val⟩
  let W : ScalarCurve ℝ a b := ⟨_, continuousOn_iff_continuous_restrict.mp regular⟩
  have curve : (H,V) ∈ differentiableCurves a b := by
    intro x
    exact (first x).hasDerivWithinAt.congr_of_mem
      (fun _ member => curveIntegrandAt H member) x.property
  have velocity : (V,W) ∈ differentiableCurves a b := by
    intro x
    exact (second x x.property).hasDerivWithinAt.congr_of_mem
      (fun _ member => curveIntegrandAt V member) x.property
  exact ⟨⟨(H,V), curve⟩, ⟨⟨(V,W), velocity⟩, rfl⟩, fun _ member => curveIntegrandAt H member⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
