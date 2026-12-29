import Zorich.MathematicalAnalysis2.Chapter10.MovingDescentMinimum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {g u b A B c h : ℝ} {f : differentiableCurves 0 b}

-- PDF 112:47–49. Integrate the horizontal component with the
-- same primitive as for (10.90). Its initial value must now be
-- subtracted because the initial angle is no longer zero.
theorem movingHorizontal (ordered : 0 < b) (positive : 0 < h) (scale : c ≠ 0)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (slope : ∀ x ∈ Icc 0 b, graphSpeedSlope (curveIntegrand f.val.2 x) =
      c * Real.sqrt (x + h)) {x : ℝ} (member : x ∈ Icc 0 b) :
    curveIntegrand f.val.1 x =
      descentPrimitive c (movingAngle c h x) + (A - descentPrimitive c (movingAngle c h 0)) := by
  let remainder := curveIntegrand f.val.1 - descentPrimitive c ∘ movingAngle c h
  have flat (t : ℝ) (inside : t ∈ Icc 0 b) : HasDerivWithinAt remainder 0 (Icc 0 b) t := by
    have derivative : HasDerivWithinAt (curveIntegrand f.val.1)
        (curveIntegrand f.val.2 t) (Icc 0 b) t := by
      rw [curveIntegrandAt _ inside]
      exact f.property ⟨t, inside⟩
    have primitive := movingPrimitiveDerivative scale (add_pos_of_nonneg_of_pos inside.1 positive)
      (slope t inside)
    have rate := derivative.sub primitive.hasDerivWithinAt
    rwa [sub_self] at rate
  have continuous : ContinuousOn remainder (Icc 0 b) :=
    fun _ inside => (flat _ inside).continuousWithinAt
  have constant := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => (0 : ℝ)) member.1 (continuous.mono (Icc_subset_Icc_right member.2))
    (fun t ht => (flat t ⟨ht.1.le, ht.2.le.trans member.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le member.2))) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at constant
  have initial := sub_eq_zero.mp constant.symm
  simp only [remainder, Pi.sub_apply, Function.comp_apply,
    curveIntegrandAt _ (left_mem_Icc.mpr ordered.le), fixed.1] at initial
  exact sub_eq_iff_eq_add'.mp initial

-- The cycloid is unchanged in the translated coordinate
-- X = x+h. In the original coordinates the cusp lies higher
-- than the initial point and the parameter starts away from 0.
theorem movingCycloidCoordinates (ordered : 0 < b) (positive : 0 < h) (scale : c ≠ 0)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (slope : ∀ x ∈ Icc 0 b, graphSpeedSlope (curveIntegrand f.val.2 x) =
      c * Real.sqrt (x + h)) :
    let t := fun x => 2 * movingAngle c h x
    let shift := A - descentPrimitive c (movingAngle c h 0)
    t 0 ≠ 0 ∧ ∀ x ∈ Icc 0 b,
      x = cycloidDepth (cycloidScale c) (t x) - h ∧
      curveIntegrand f.val.1 x = cycloidHorizontal (cycloidScale c) shift (t x) := by
  intro t shift
  have coordinates (x : ℝ) (inside : x ∈ Icc 0 b) :
      x = cycloidDepth (cycloidScale c) (t x) - h ∧
      curveIntegrand f.val.1 x = cycloidHorizontal (cycloidScale c) shift (t x) := by
    obtain ⟨depth, horizontal⟩ := descentCycloidCoordinates c shift (movingAngle c h x)
    refine ⟨?_, (movingHorizontal ordered positive scale fixed slope inside).trans horizontal⟩
    unfold t
    rw [← depth, depthByAngle, (movingAngleAt (slope x inside)).2, mul_pow,
      Real.sq_sqrt (add_nonneg inside.1 positive.le), mul_div_cancel_left₀ _ (pow_ne_zero 2 scale),
      add_sub_cancel_right]
  refine ⟨?_, coordinates⟩
  intro zero
  have start := (coordinates 0 (left_mem_Icc.mpr ordered.le)).1
  rw [zero, cycloidDepth, Real.cos_zero, sub_self, mul_zero] at start
  linarith

-- A from-rest extremal must have zero initial slope, ruling
-- out the same trajectory when u > 0 and A ≠ B.
theorem distinctMovingDescent (gravity : 0 < g) (ordered : 0 < b) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B) (positive : 0 < h) (scale : c ≠ 0)
    (slope : ∀ x ∈ Icc 0 b, graphSpeedSlope (curveIntegrand f.val.2 x) =
      c * Real.sqrt (x + h)) :
    ¬ affineExtremum (travelTime g) (fixedEndpointCurves ordered.le A B) f := by
  intro rest
  have start := left_mem_Icc.mpr ordered.le
  obtain ⟨k, _, atRest⟩ := formula_10_86 gravity ordered separate fixed rest
  have equal := (slope 0 start).symm.trans (atRest 0 start)
  rw [zero_add, Real.sqrt_zero, mul_zero] at equal
  exact mul_ne_zero scale (Real.sqrt_pos.mpr positive).ne' equal

end
end Zorich.MathematicalAnalysis2.Chapter10
