import Lebl.GuideToCultivatingComplexAnalysis.AppendixA.Compact

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Definition A.5.1. The preimage of a ball about f c
contains a ball about c. Conversely every neighborhood of
f c contains such a target ball, so its preimage is a
neighborhood of c. -/
theorem definition_A_5_1 {f : X → Y} {c : X} :
    ContinuousAt f c ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, dist x c < δ → dist (f x) (f c) < ε := by
  rw [ContinuousAt, Filter.tendsto_def]
  constructor
  · intro continuous ε positive
    obtain ⟨δ, radius, inside⟩ := Metric.mem_nhds_iff.mp
      (continuous (Metric.ball (f c) ε) (Metric.ball_mem_nhds (f c) positive))
    exact ⟨δ, radius, fun _ near => Metric.mem_ball.mp (inside (Metric.mem_ball.mpr near))⟩
  · intro condition U neighborhood
    obtain ⟨ε, positive, contains⟩ := Metric.mem_nhds_iff.mp neighborhood
    obtain ⟨δ, radius, close⟩ := condition ε positive
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ, radius, ?_⟩
    intro x near
    exact contains (Metric.mem_ball.mpr (close x (Metric.mem_ball.mp near)))
abbrev MetricContinuityAtPoint := @definition_A_5_1 -- 257:21-26

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
