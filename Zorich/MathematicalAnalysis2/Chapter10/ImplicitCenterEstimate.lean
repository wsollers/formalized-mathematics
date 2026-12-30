import Zorich.MathematicalAnalysis2.Chapter10.ImplicitIteration
import Zorich.MathematicalAnalysis2.Chapter10.InversePerturbationBound

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 115:33–49. For the closed ball of radius ε, first bound the
-- displacement of its center. The inverse is fixed. Multiply its
-- norm by the continuous residual norm before choosing δ, so the
-- argument also works when the inverse has norm zero.
theorem formula_10_98 (data : ImplicitIterationData α β F D) {γ : ℝ} :
    ∀ ε ∈ Ioo (0 : ℝ) γ, ∃ δ ∈ Ioo (0 : ℝ) γ, ∀ x ∈ ball (0 : X) δ,
      ‖implicitIteration data x 0‖ = ‖implicitInverse data (F (x,0))‖ ∧
      ‖implicitInverse data (F (x,0))‖ ≤ ‖implicitInverse data‖ * ‖F (x,0)‖ ∧
      ‖implicitInverse data‖ * ‖F (x,0)‖ < (1 / 2 : ℝ) * ε := by
  intro ε radius
  let estimate := fun p => ‖implicitInverse data‖ * ‖F p‖
  have continuous : ContinuousAt estimate 0 := continuousAt_const.mul data.continuous.norm
  have small : estimate 0 < (1 / 2 : ℝ) * ε := by
    simp only [estimate, data.vanishes, norm_zero, mul_zero]
    exact mul_pos (by norm_num) radius.1
  obtain ⟨r, positive, near⟩ := Metric.mem_nhds_iff.mp
    (continuous.preimage_mem_nhds (gt_mem_nhds small))
  obtain ⟨δ, lower, upper⟩ := exists_between (lt_min positive (radius.1.trans radius.2))
  obtain ⟨within, smaller⟩ := lt_min_iff.mp upper
  refine ⟨δ, ⟨lower, smaller⟩, ?_⟩
  intro x inside
  refine ⟨by rw [implicitIteration, zero_sub, norm_neg], ?_, ?_⟩
  · rw [← textbookOperatorNorm]
    exact formula_10_28 (implicitInverse data).toLinearMap
      ((finiteLinearNorm_iff_continuous _).mpr (implicitInverse data).continuous) _
  · have pair : (x, (0 : Y)) ∈ ball (0 : X × Y) r := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (lt_trans inside within) (by simpa using positive)
    exact near pair

abbrev ImplicitIterationAtCenter := @formula_10_98

end Zorich.MathematicalAnalysis2.Chapter10
