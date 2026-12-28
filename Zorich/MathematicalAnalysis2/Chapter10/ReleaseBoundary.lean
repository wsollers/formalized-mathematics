import Zorich.MathematicalAnalysis2.Chapter10.WeightedFirstVariation
import Mathlib.Topology.Piecewise

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {b : ℝ}

-- PDF 112:43–46. Extend h(x)/x to the release point by h′(0).
-- The derivative within the closed interval suffices here.
theorem releaseQuotient (ordered : 0 < b) (h : differentiableCurves 0 b)
    (left : curveIntegrand h.val.1 0 = 0) :
    ∃ H : ℝ → ℝ, ContinuousOn H (Icc 0 b) ∧ ∀ x, curveIntegrand h.val.1 x = x * H x := by
  let u := curveIntegrand h.val.1
  let start : Icc (0 : ℝ) b := ⟨0, left_mem_Icc.mpr ordered.le⟩
  refine ⟨Function.update (slope u 0) 0 (h.val.2 start), ?_, ?_⟩
  · intro x inside
    by_cases zero : x = 0
    · subst x
      rw [continuousWithinAt_update_same]
      exact hasDerivWithinAt_iff_tendsto_slope.mp (h.property start)
    rw [continuousWithinAt_update_of_ne zero]
    have quotient : slope u 0 = curveIntegrand h.val.1 / id := by
      funext t
      simp only [slope_def_field, u, left, sub_zero, Pi.div_apply, id_eq]
    rw [quotient]
    exact (curveIntegrandContinuous h.val.1 x inside).div continuousWithinAt_id zero
  intro x
  by_cases zero : x = 0
  · rw [zero, left, zero_mul]
  rw [Function.update_of_ne zero, slope_def_field]
  simp only [u, left, sub_zero, mul_div_cancel₀ _ zero]

theorem depthWeight_mul_depth {x : ℝ} (nonnegative : 0 ≤ x) :
    depthWeight x * x = Real.sqrt x := by
  rcases nonnegative.eq_or_lt with zero | positive
  · simp [← zero]
  rw [depthWeight, ← Real.sq_sqrt nonnegative, Real.sqrt_sq (Real.sqrt_nonneg _), sq,
    inv_mul_cancel_left₀ (Real.sqrt_pos.2 positive).ne']

-- Unlike the slope, its product with an admissible variation
-- extends continuously to zero, with zero as its limiting value.
theorem releaseProductContinuous (f : differentiableCurves 0 b)
    {u H : ℝ → ℝ} (regular : ContinuousOn H (Icc 0 b))
    (factor : ∀ x, u x = x * H x) :
    ContinuousOn (fun x => weightedSlope f x * u x) (Icc 0 b) := by
  refine ((Real.continuous_sqrt.continuousOn.mul
    (slopeCoefficientContinuous f)).mul regular).congr ?_
  intro x inside
  simp only [weightedSlope_eq, factor x, Pi.mul_apply]
  rw [← depthWeight_mul_depth inside.1]
  ring

end
end Zorich.MathematicalAnalysis2.Chapter10
