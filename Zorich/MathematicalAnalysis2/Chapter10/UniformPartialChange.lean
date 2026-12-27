import Zorich.MathematicalAnalysis2.Chapter10.TrajectoryVariation
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Filter Topology Metric

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 107:54–56. The three partials are uniformly continuous
-- together on every closed ball in three-space. Enlarge a ball
-- containing the original trajectory by one to accommodate all
-- the short segments starting on that trajectory.
theorem uniformPartialChange (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) {ε : ℝ} (positive : 0 < ε) :
    ∀ᶠ h in 𝓝 (0 : differentiableCurves a b), ∀ x : Icc a b,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ i,
        partialChange L (trajectory f x.val) (trajectoryVariation h x) t i < ε := by
  obtain ⟨R, bound⟩ := isCompact_Icc.bddAbove_image (trajectoryContinuous f).norm
  have compact := isCompact_closedBall (0 : LagrangianPoint) (R + 1)
  have uniform := compact.uniformContinuousOn_of_continuous
    (lagrangianGradient_continuous smooth).continuousOn
  obtain ⟨δ, radius, close⟩ := Metric.uniformContinuousOn_iff.mp uniform ε positive
  -- Smallness in the C¹ norm controls both moving coordinates.
  have shrinks : Tendsto (fun h : differentiableCurves a b => Real.sqrt 3 * ‖h‖)
      (𝓝 0) (𝓝 0) := by
    have continuous : Continuous (fun h : differentiableCurves a b => Real.sqrt 3 * ‖h‖) :=
      continuous_const.mul continuous_id.norm
    simpa using continuous.tendsto 0
  filter_upwards [shrinks.eventually (gt_mem_nhds (lt_min zero_lt_one radius))]
    with h small
  intro x t member i
  let u := trajectory f x.val
  let Δ := trajectoryVariation h x
  have original : ‖u‖ ≤ R := bound (mem_image_of_mem _ x.property)
  have coordinate (j : Fin 3) : |Δ j| ≤ ‖h‖ :=
    (norm_le_pi_norm Δ.ofLp j).trans (trajectoryVariation_bound h x)
  have length : ‖t • Δ‖ < min 1 δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg member.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) member.2).trans
      (threeCoordinateBound Δ (norm_nonneg _) coordinate)).trans_lt small
  have start : u ∈ closedBall 0 (R + 1) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have finish : u + t • Δ ∈ closedBall 0 (R + 1) := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add original (lt_min_iff.mp length).1.le)
  have near : dist (u + t • Δ) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (lt_min_iff.mp length).2
  have changes := close _ finish _ start near
  rw [dist_eq_norm] at changes
  exact (PiLp.norm_apply_le _ i).trans_lt changes

end Zorich.MathematicalAnalysis2.Chapter10
