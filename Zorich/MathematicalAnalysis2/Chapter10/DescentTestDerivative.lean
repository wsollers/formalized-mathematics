import Zorich.MathematicalAnalysis2.Chapter10.SingularEulerEquation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {b : ℝ}

-- PDF 112:43–46. To avoid assuming a bounded second derivative
-- at release for the extremal, use the same fixed-endpoint
-- variations in (10.78), prescribing their derivative instead.
theorem prescribedVariationDerivative (ordered : 0 < b) {v : ℝ → ℝ}
    (regular : ContinuousOn v (Icc 0 b)) (zero : (∫ x in (0 : ℝ)..b, v x) = 0) :
    ∃ h : differentiableCurves 0 b, curveIntegrand h.val.1 0 = 0 ∧
      curveIntegrand h.val.1 b = 0 ∧ EqOn (curveIntegrand h.val.2) v (Icc 0 b) := by
  let p := IccExtend ordered.le ((Icc 0 b).restrict v)
  have continuous : Continuous p :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_restrict.mp regular)
  have agrees : EqOn p v (Icc 0 b) := fun _ inside => IccExtend_of_mem ordered.le _ inside
  let u := fun t => ∫ x in (0 : ℝ)..t, p x
  have derivative (x : ℝ) : HasDerivAt u (p x) x :=
    intervalIntegral.integral_hasDerivAt_right (continuous.intervalIntegrable _ _)
      continuous.aestronglyMeasurable.stronglyMeasurableAtFilter continuous.continuousAt
  have base : Continuous u := continuous_iff_continuousAt.mpr fun x => (derivative x).continuousAt
  let H : ScalarCurve ℝ 0 b := ⟨fun x => u x, base.comp continuous_subtype_val⟩
  let V : ScalarCurve ℝ 0 b := ⟨fun x => p x, continuous.comp continuous_subtype_val⟩
  have curve : (H,V) ∈ differentiableCurves 0 b := by
    intro x
    exact (derivative x).hasDerivWithinAt.congr_of_mem
      (fun _ inside => curveIntegrandAt H inside) x.property
  refine ⟨⟨(H,V), curve⟩, ?_, ?_, fun _ inside => (curveIntegrandAt V inside).trans (agrees inside)⟩
  · exact (curveIntegrandAt H (left_mem_Icc.mpr ordered.le)).trans intervalIntegral.integral_same
  refine (curveIntegrandAt H (right_mem_Icc.mpr ordered.le)).trans ?_
  refine Eq.trans ?_ zero
  apply intervalIntegral.integral_congr
  rwa [uIcc_of_le ordered.le]

-- Choose c to make the derivative √x (q(x) - c√x) have mean zero.
theorem centeredVariation (ordered : 0 < b) {q : ℝ → ℝ} (regular : ContinuousOn q (Icc 0 b)) :
    ∃ c : ℝ, ∃ h : differentiableCurves 0 b, curveIntegrand h.val.1 0 = 0 ∧
      curveIntegrand h.val.1 b = 0 ∧
      ∀ x ∈ Icc 0 b, curveIntegrand h.val.2 x = Real.sqrt x * (q x - c * Real.sqrt x) := by
  have mass := intervalIntegral.integral_pos (f := fun x : ℝ => x) ordered continuousOn_id
    (fun _ inside => inside.1.le) ⟨b, right_mem_Icc.mpr ordered.le, ordered⟩
  let c := (∫ x in (0 : ℝ)..b, Real.sqrt x * q x) / (∫ x in (0 : ℝ)..b, x)
  refine ⟨c, prescribedVariationDerivative ordered
    (Real.continuous_sqrt.continuousOn.mul
      (regular.sub (continuousOn_const.mul Real.continuous_sqrt.continuousOn))) ?_⟩
  have moment : IntervalIntegrable (fun x => Real.sqrt x * q x) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ordered.le]
    exact Real.continuous_sqrt.continuousOn.mul regular
  calc
    _ = ∫ x in (0 : ℝ)..b, Real.sqrt x * q x - c * x := by
      apply intervalIntegral.integral_congr
      intro x inside
      rw [uIcc_of_le ordered.le] at inside
      dsimp only
      linear_combination -c * Real.sq_sqrt inside.1
    _ = 0 := by
      have linear : IntervalIntegrable (fun x => c * x) volume 0 b :=
        (continuous_id.intervalIntegrable _ _).const_mul c
      rw [intervalIntegral.integral_sub moment linear, intervalIntegral.integral_const_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ mass.ne').symm

end
end Zorich.MathematicalAnalysis2.Chapter10
