import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Data.Fintype.Pi

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace Function
open scoped Topology
universe u v

theorem finiteProductProperties {ι : Type u} [Fintype ι] (X : ι → Type v)
    [∀ i, MetricSpace (X i)] [∀ i, Nonempty (X i)] :
    (CompleteSpace (∀ i, X i) ↔ ∀ i, CompleteSpace (X i)) ∧
    (CompactSpace (∀ i, X i) ↔ ∀ i, CompactSpace (X i)) ∧
    (SeparableSpace (∀ i, X i) ↔ ∀ i, SeparableSpace (X i)) ∧
    (TotallyBounded (univ : Set (∀ i, X i)) ↔ ∀ i, TotallyBounded (univ : Set (X i))) ∧
    (Metric.ediam (univ : Set (∀ i, X i)) < ⊤ ↔ ∀ i, Metric.ediam (univ : Set (X i)) < ⊤) := by
  classical
  let x₀ : ∀ i, X i := fun i => Classical.arbitrary (X i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h i
      letI := h
      have hi : Isometry (update x₀ i) := by
        apply Isometry.of_dist_eq
        intro x y
        apply le_antisymm
        · apply (dist_pi_le_iff dist_nonneg).mpr
          intro j
          by_cases hj : j = i
          · subst j; simp
          · simp [update_of_ne hj, dist_nonneg]
        · simpa using dist_le_pi_dist (update x₀ i x) (update x₀ i y) i
      exact hi.isUniformInducing.completeSpace (isClosedEmbedding_update x₀ i).isClosed_range.isComplete
    · intro h
      letI := h
      infer_instance
  · constructor
    · intro h i
      letI := h
      exact (surjective_eval i).compactSpace (continuous_apply i)
    · intro h
      letI := h
      infer_instance
  · constructor
    · intro h i
      letI := h
      exact (surjective_eval i).denseRange.separableSpace (continuous_apply i)
    · intro h
      letI := h
      infer_instance
  · constructor
    · intro h i
      simpa only [image_univ, (surjective_eval i).range_eq] using h.image (Pi.uniformContinuous_proj X i)
    · intro h
      apply Metric.totallyBounded_iff.mpr
      intro ε hε
      choose T hT hcover using fun i => Metric.totallyBounded_iff.mp (h i) ε hε
      refine ⟨pi univ T, Set.Finite.pi hT, ?_⟩
      intro x _
      have he (i : ι) : ∃ y ∈ T i, dist (x i) y < ε := by
        simpa only [mem_iUnion, Metric.mem_ball, exists_prop] using hcover i (mem_univ (x i))
      choose y hy hxy using he
      exact mem_iUnion₂.mpr ⟨y, fun i _ => hy i, Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr hxy)⟩
  · simp only [lt_top_iff_ne_top, ← Metric.isBounded_iff_ediam_ne_top]
    have he : pi univ (fun i => (univ : Set (X i))) = univ := by simp
    rw [← he]
    exact Bornology.isBounded_pi_of_nonempty (by rw [he]; exact univ_nonempty)
abbrev FiniteProductProperties := @finiteProductProperties

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1

