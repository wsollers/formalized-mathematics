import Zorich.MathematicalAnalysis2.Chapter10.NormalizedDescentCycloid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

-- PDF 111:23–24. Depth is the vertical coordinate. Compare the
-- horizontal displacement t − sin t with the depth 1 − cos t.
-- The derivative 1 − cos u is increasing on the small positive arc.
theorem cycloidSecantEstimate {t : ℝ} (positive : 0 < t) (small : t < Real.pi) :
    0 < 1 - Real.cos t ∧ 0 < t - Real.sin t ∧
    (t - Real.sin t) / (1 - Real.cos t) ≤ t := by
  have depth : 0 < 1 - Real.cos t := by
    have strict := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le)
      (show t ∈ Icc 0 Real.pi from ⟨positive.le, small.le⟩) positive
    rw [Real.cos_zero] at strict
    exact sub_pos.mpr strict
  refine ⟨depth, sub_pos.mpr (Real.sin_lt positive), ?_⟩
  obtain ⟨u, inside, mean⟩ := exists_hasDerivAt_eq_slope
    (fun x => x - Real.sin x) (fun x => 1 - Real.cos x) positive
    (continuous_id.sub Real.continuous_sin).continuousOn
    (fun x _ => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x))
  simp only [Real.sin_zero, sub_zero] at mean
  have bounded : (t - Real.sin t) / t ≤ 1 - Real.cos t := by
    rw [← mean]
    exact sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi inside.1.le small.le inside.2.le) 1
  rw [div_le_iff₀ depth, mul_comm]
  exact (div_le_iff₀ positive).mp bounded

-- The symmetric branches have the same positive depth and
-- opposite horizontal displacements.
theorem cycloidBranches {a t : ℝ} (scale : 0 < a) (positive : 0 < t) (small : t < Real.pi) :
    0 < (descentCycloid a t).1 ∧ 0 < (descentCycloid a t).2 ∧
      (descentCycloid a (-t)).1 = (descentCycloid a t).1 ∧
      (descentCycloid a (-t)).2 = -(descentCycloid a t).2 := by
  obtain ⟨depth, horizontal, _⟩ := cycloidSecantEstimate positive small
  refine ⟨mul_pos scale depth, mul_pos scale horizontal, ?_, ?_⟩
  · simp [descentCycloid]
  simp only [descentCycloid, Real.sin_neg]
  ring

-- On both sides of zero the secant displacement ratio is
-- bounded by |t|. Its limit gives the vertical tangent line.
theorem cycloidVerticalSecants {a : ℝ} (scale : 0 < a) :
    Tendsto (fun t => (descentCycloid a t).2 / (descentCycloid a t).1)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have limit : Tendsto (fun t : ℝ => |t|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have identity : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      nhdsWithin_le_nhds
    simpa using identity.abs
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ limit
  filter_upwards [self_mem_nhdsWithin, limit.eventually (Iio_mem_nhds Real.pi_pos)] with t ne small
  have positive : 0 < |t| := abs_pos.mpr ne
  obtain ⟨depth, horizontal, bound⟩ := cycloidSecantEstimate positive small
  have same : |(descentCycloid a t).2 / (descentCycloid a t).1| =
      (|t| - Real.sin |t|) / (1 - Real.cos |t|) := by
    have absolute : |t - Real.sin t| = |t| - Real.sin |t| := by
      rcases le_total 0 t with sign | sign
      · rw [abs_of_nonneg sign] at horizontal ⊢
        exact abs_of_pos horizontal
      rw [abs_of_nonpos sign, Real.sin_neg] at horizontal ⊢
      rw [abs_of_neg (by linarith : t - Real.sin t < 0)]
      ring
    simp only [descentCycloid, mul_div_mul_left _ _ scale.ne', abs_div, absolute]
    rw [Real.cos_abs] at depth ⊢
    rw [abs_of_pos depth]
  exact same.le.trans bound

end
end Zorich.MathematicalAnalysis2.Chapter10
