import Zorich.MathematicalAnalysis2.Chapter10.TwiceDifferentiableVariations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b A B : ℝ} {L : LagrangianPoint → ℝ}

-- Subtract the mean of g, then integrate. The primitive is a C²
-- variation, since its first derivative differs from g by a constant.
private theorem variationWithCenteredDerivative (ordered : a < b)
    (g : differentiableCurves a b) :
    let G := curveIntegrand g.val.1
    let c := (∫ x in a..b, G x) / (b - a)
    ∃ h : differentiableCurves a b, twiceContinuouslyDifferentiableCurve h ∧
      curveIntegrand h.val.1 a = 0 ∧ curveIntegrand h.val.1 b = 0 ∧
      EqOn (curveIntegrand h.val.2) (fun x => G x - c) (Icc a b) := by
  let G := curveIntegrand g.val.1
  let c := (∫ x in a..b, G x) / (b - a)
  let v := fun x => G x - c
  have regular : ContinuousOn v (Icc a b) := (curveIntegrandContinuous _).sub continuousOn_const
  let p := IccExtend ordered.le ((Icc a b).restrict v)
  have continuous : Continuous p :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp regular)
  have agrees : EqOn p v (Icc a b) := fun _ member => IccExtend_of_mem ordered.le _ member
  let H := fun t => ∫ x in a..t, p x
  have derivative (x : ℝ) : HasDerivAt H (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have base : Continuous H := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  let F : ScalarCurve ℝ a b := ⟨fun x => H x, base.comp continuous_subtype_val⟩
  let V : ScalarCurve ℝ a b := ⟨fun x => p x, continuous.comp continuous_subtype_val⟩
  have curve : (F,V) ∈ differentiableCurves a b := by
    intro x
    exact (derivative x).hasDerivWithinAt.congr_of_mem
      (fun _ member => curveIntegrandAt F member) x.property
  have slope : (V,g.val.2) ∈ differentiableCurves a b := by
    intro x
    apply ((g.property x).sub_const c).congr_of_mem _ x.property
    intro t member
    exact (curveIntegrandAt V member).trans (agrees member)
  refine ⟨⟨(F,V), curve⟩, ⟨⟨(V,g.val.2), slope⟩, rfl⟩, ?_, ?_,
    fun _ member => (curveIntegrandAt V member).trans (agrees member)⟩
  · exact (curveIntegrandAt F (left_mem_Icc.mpr ordered.le)).trans intervalIntegral.integral_same
  apply (curveIntegrandAt F (right_mem_Icc.mpr ordered.le)).trans
  change (∫ x in a..b, p x) = 0
  have integral : IntervalIntegrable G volume a b :=
    ((curveIntegrandContinuous _).mono (uIcc_of_le ordered.le).subset).intervalIntegrable
  rw [intervalIntegral.integral_congr (show EqOn p v (uIcc a b) by
    rwa [uIcc_of_le ordered.le])]
  unfold v
  rw [intervalIntegral.integral_sub integral intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm, sub_eq_zero]
  exact (div_mul_cancel₀ _ (sub_ne_zero.mpr ordered.ne')).symm

-- By Problem 3(a), annihilating all the derivatives of C² endpoint
-- variations forces a continuous function to equal its own mean.
theorem constantAgainstVariationDerivatives (ordered : a < b) {q : ℝ → ℝ}
    (regular : ContinuousOn q (Icc a b))
    (tests : ∀ h : differentiableCurves a b, twiceContinuouslyDifferentiableCurve h →
      curveIntegrand h.val.1 a = 0 → curveIntegrand h.val.1 b = 0 →
      (∫ x in a..b, q x * curveIntegrand h.val.2 x) = 0) :
    ∃ c : ℝ, ∀ x ∈ Icc a b, q x = c := by
  let c := (∫ x in a..b, q x) / (b - a)
  refine ⟨c, fun x inside => sub_eq_zero.mp ?_⟩
  apply exercise_10_6_3_a ordered (φ := fun t => q t - c)
    (regular.sub continuousOn_const) _ x inside
  intro g _ _ _
  obtain ⟨h, admissible, left, right, slope⟩ := variationWithCenteredDerivative ordered g
  let G := curveIntegrand g.val.1
  let m := (∫ x in a..b, G x) / (b - a)
  have vanishes : (∫ t in a..b, q t * (G t - m)) = 0 := by
    refine Eq.trans ?_ (tests h admissible left right)
    apply intervalIntegral.integral_congr
    intro t member
    rw [uIcc_of_le ordered.le] at member
    exact congrArg (q t * ·) (slope member).symm
  have integrable {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc a b)) :
      IntervalIntegrable f volume a b :=
    (continuous.mono (uIcc_of_le ordered.le).subset).intervalIntegrable
  have values : ContinuousOn G (Icc a b) := curveIntegrandContinuous _
  have product : IntervalIntegrable (fun t => q t * G t) volume a b :=
    integrable (regular.mul values)
  change (∫ t in a..b, (q t - c) * G t) = 0
  simp only [mul_sub] at vanishes
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub product ((integrable regular).mul_const m),
    intervalIntegral.integral_mul_const] at vanishes
  rw [intervalIntegral.integral_sub product ((integrable values).const_mul c),
    intervalIntegral.integral_const_mul]
  unfold c
  unfold m at vanishes
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact vanishes

end
end Zorich.MathematicalAnalysis2.Chapter10
