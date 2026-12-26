import Zorich.MathematicalAnalysis2.Chapter10.CompactLipschitz
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set MeasureTheory

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : ℝ → Y} {D : ℝ → continuousLinearSubspace ℝ ℝ Y}

-- PDF 96:31–33. As in the arc length parameter on PDF 90, integrate
-- speed over the parameter interval. Only a real integral is required.
def smoothPathLength (f : ℝ → Y) : ℝ := ∫ t in (0 : ℝ)..1, ‖deriv f t‖

-- At every interior parameter the velocity is the differential
-- applied to one unit of parameter change.
theorem smoothPathVelocity (smooth : continuouslyDifferentiableOnSet (Icc (0 : ℝ) 1) f D)
    {t : ℝ} (member : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt f ((D t).val 1) t := by
  have inside : t ∈ interior (Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  obtain ⟨α, expansion⟩ := smooth.expansion t (interior_subset inside)
  have shifted : Tendsto (fun h => t + h) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using (show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).const_add t
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  apply Asymptotics.IsLittleO.of_bound
  intro ε positive
  filter_upwards [shifted.eventually (mem_interior_iff_mem_nhds.mp inside),
    (remainderLittleONhds inside expansion).bound positive] with h admissible small
  have action : (D t).val h = h • (D t).val 1 := by
    simpa only [smul_eq_mul, mul_one] using (D t).val.map_smul h (1 : ℝ)
  rw [expansion.1 h admissible, action, add_sub_cancel_left]
  exact small

-- The operator field supplies continuous velocity also at the endpoints.
theorem smoothPathVelocityContinuous (smooth : continuouslyDifferentiableOnSet (Icc (0 : ℝ) 1) f D) :
    ContinuousOn (fun t => (D t).val 1) (Icc (0 : ℝ) 1) := by
  letI := p093_l09 ℝ ℝ Y
  intro t member
  apply tendsto_iff_dist_tendsto_zero.mpr
  have limit := tendsto_iff_dist_tendsto_zero.mp (smooth.derivativeContinuous t member).tendsto
  apply squeeze_zero (fun _ => dist_nonneg) _ limit
  intro s
  rw [dist_eq_norm, dist_eq_norm]
  let A := D s - D t
  have finite := (finiteLinearNorm_iff_continuous A.val).mpr A.property
  have estimate := formula_10_28 A.val finite 1
  rw [norm_one, mul_one] at estimate
  exact estimate

-- The integrable continuous speed gives the same length for any
-- representing differential. Endpoint values do not affect the integral.
theorem exercise_10_4_2_a (smooth : continuouslyDifferentiableOnSet (Icc (0 : ℝ) 1) f D) :
    IntervalIntegrable (fun t => ‖(D t).val 1‖) volume 0 1 ∧
    smoothPathLength f = (∫ t in (0 : ℝ)..1, ‖(D t).val 1‖) ∧
    0 ≤ smoothPathLength f := by
  refine ⟨(smoothPathVelocityContinuous smooth).norm.intervalIntegrable_of_Icc zero_le_one, ?_,
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _⟩
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t member
  exact congrArg norm (smoothPathVelocity smooth member).deriv

abbrev LengthOfSmoothPath := @exercise_10_4_2_a

end
end Zorich.MathematicalAnalysis2.Chapter10
