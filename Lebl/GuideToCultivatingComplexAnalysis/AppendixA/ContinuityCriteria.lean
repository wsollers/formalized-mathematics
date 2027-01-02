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

/-- The second clause of Definition A.5.1. Open preimages
give a neighborhood at every point. Conversely, if each
member of a preimage has that preimage as a neighborhood,
the preimage is open. This comparison works for arbitrary
topological spaces. -/
theorem p257_l27 {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B} :
    Continuous f ↔ ∀ c, ContinuousAt f c := by
  rw [continuous_def]
  constructor
  · intro preimages c
    rw [ContinuousAt, Filter.tendsto_def]
    intro V neighborhood
    obtain ⟨U, inside, openU, contains⟩ := mem_nhds_iff.mp neighborhood
    exact Filter.mem_of_superset ((preimages U openU).mem_nhds contains)
      (Set.preimage_mono inside)
  · intro pointwise V openV
    apply isOpen_iff_mem_nhds.mpr
    intro c inside
    have atPoint := pointwise c
    rw [ContinuousAt, Filter.tendsto_def] at atPoint
    exact atPoint V (openV.mem_nhds inside)
abbrev ContinuityAtAllPoints := @p257_l27 -- 257:27-27

/-- In the metric formulation, the source radius can
depend on both the point c and the tolerance ε. -/
theorem continuityAtAllMetricPoints {f : X → Y} :
    Continuous f ↔ ∀ c, ∀ ε > 0, ∃ δ > 0, ∀ x, dist x c < δ → dist (f x) (f c) < ε := by
  rw [ContinuityAtAllPoints]
  exact forall_congr' (fun _ => MetricContinuityAtPoint)

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
