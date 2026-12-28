import Zorich.MathematicalAnalysis2.Chapter10.DescentVariationByParts
import Zorich.MathematicalAnalysis2.Chapter10.VanishingAgainstVariations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {b : ℝ}

-- PDF 112:43–46. Test with x²g. This leaves the continuous
-- coefficient √x r(x) in front of g, so Problem 3(a) applies.
theorem depthSquaredVariation (g : differentiableCurves 0 b) :
    ∃ h : differentiableCurves 0 b, ∀ x ∈ Icc 0 b,
      curveIntegrand h.val.1 x = x ^ 2 * curveIntegrand g.val.1 x := by
  let u := curveIntegrand g.val.1
  let v := curveIntegrand g.val.2
  have base : ContinuousOn (fun x => x ^ 2 * u x) (Icc 0 b) :=
    (continuousOn_id.pow 2).mul (curveIntegrandContinuous g.val.1)
  have velocity : ContinuousOn (fun x => 2 * x * u x + x ^ 2 * v x) (Icc 0 b) :=
    ((continuousOn_const.mul continuousOn_id).mul (curveIntegrandContinuous g.val.1)).add
      ((continuousOn_id.pow 2).mul (curveIntegrandContinuous g.val.2))
  let H : ScalarCurve ℝ 0 b := ⟨_, continuousOn_iff_continuous_restrict.mp base⟩
  let V : ScalarCurve ℝ 0 b := ⟨_, continuousOn_iff_continuous_restrict.mp velocity⟩
  have curve : (H,V) ∈ differentiableCurves 0 b := by
    intro x
    have square : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x.val) x.val := by
      have power := (hasDerivAt_id' x.val).pow 2
      norm_num at power
      exact power
    have derivative := square.hasDerivWithinAt.mul (g.property x)
    have same : g.val.2 x = v x.val := (curveIntegrandAt g.val.2 x.property).symm
    rw [same] at derivative
    exact derivative.congr_of_mem (fun _ inside => curveIntegrandAt H inside) x.property
  exact ⟨⟨(H,V), curve⟩, fun _ member => curveIntegrandAt H member⟩

theorem vanishingSlopeRate (ordered : 0 < b)
    {r : ℝ → ℝ} (continuous : ContinuousOn r (Icc 0 b))
    (stationary : ∀ h : differentiableCurves 0 b, curveIntegrand h.val.1 0 = 0 →
      curveIntegrand h.val.1 b = 0 →
      (∫ x in (0 : ℝ)..b, slopeRate r x * curveIntegrand h.val.1 x) = 0) :
    ∀ x ∈ Ioc 0 b, slopeRate r x = 0 := by
  have tests : ∀ x ∈ Icc 0 b, Real.sqrt x * r x = 0 := by
    apply exercise_10_6_3_a ordered (Real.continuous_sqrt.continuousOn.mul continuous)
    intro g _ _ right
    obtain ⟨h, shape⟩ := depthSquaredVariation g
    have start : curveIntegrand h.val.1 0 = 0 := by
      rw [shape 0 (left_mem_Icc.mpr ordered.le)]
      ring
    have finish : curveIntegrand h.val.1 b = 0 := by
      rw [shape b (right_mem_Icc.mpr ordered.le), right, mul_zero]
    refine Eq.trans ?_ (stationary h start finish)
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    simp only [Pi.mul_apply, shape x inside, slopeRate]
    rcases inside.1.eq_or_lt with zero | positive
    · simp [← zero]
    rw [← depthWeight_mul_depth positive.le]
    field_simp
  intro x inside
  have positive : 0 < x := inside.1
  have zero := (mul_eq_zero.mp (tests x ⟨positive.le, inside.2⟩)).resolve_left
    (Real.sqrt_pos.mpr positive).ne'
  rw [slopeRate, zero, mul_zero, zero_div]

end
end Zorich.MathematicalAnalysis2.Chapter10
