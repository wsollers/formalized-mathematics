import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.Precompactness
import Mathlib.Topology.Bornology.Constructions

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section6_1
open Set Filter TopologicalSpace
open scoped Topology
universe u v

abbrev productMetric (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β] :
    MetricSpace (α × β) := Prod.metricSpaceMax
abbrev ProductMetric := productMetric

theorem theorem_76 (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β]
    [Nonempty α] [Nonempty β] :
    (CompleteSpace (α × β) ↔ CompleteSpace α ∧ CompleteSpace β) ∧
    (CompactSpace (α × β) ↔ CompactSpace α ∧ CompactSpace β) ∧
    (SeparableSpace (α × β) ↔ SeparableSpace α ∧ SeparableSpace β) ∧
    (TotallyBounded (univ : Set (α × β)) ↔ TotallyBounded (univ : Set α) ∧ TotallyBounded (univ : Set β)) ∧
    (Metric.ediam (univ : Set (α × β)) < ⊤ ↔
      Metric.ediam (univ : Set α) < ⊤ ∧ Metric.ediam (univ : Set β) < ⊤) := by
  refine ⟨completeSpace_prod_of_nonempty, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      letI := h
      exact ⟨Function.Surjective.compactSpace (f := (Prod.fst : α × β → α)) continuous_fst Prod.fst_surjective,
        Function.Surjective.compactSpace (f := (Prod.snd : α × β → β)) continuous_snd Prod.snd_surjective⟩
    · rintro ⟨hα, hβ⟩
      letI := hα
      letI := hβ
      infer_instance
  · constructor
    · intro h
      letI := h
      exact ⟨(show Function.Surjective (Prod.fst : α × β → α) from Prod.fst_surjective).denseRange.separableSpace continuous_fst,
        (show Function.Surjective (Prod.snd : α × β → β) from Prod.snd_surjective).denseRange.separableSpace continuous_snd⟩
    · rintro ⟨hα, hβ⟩
      letI := hα
      letI := hβ
      infer_instance
  · constructor
    · intro h
      constructor
      · simpa only [image_univ, Prod.range_fst] using h.image uniformContinuous_fst
      · simpa only [image_univ, Prod.range_snd] using h.image uniformContinuous_snd
    · rintro ⟨hα, hβ⟩
      apply Metric.totallyBounded_iff.mpr
      intro ε hε
      obtain ⟨S, hs, hS⟩ := Metric.totallyBounded_iff.mp hα ε hε
      obtain ⟨T, ht, hT⟩ := Metric.totallyBounded_iff.mp hβ ε hε
      refine ⟨S ×ˢ T, hs.prod ht, ?_⟩
      intro p _
      obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hS (mem_univ p.1))
      obtain ⟨y, hy, hpy⟩ := mem_iUnion₂.mp (hT (mem_univ p.2))
      exact mem_iUnion₂.mpr ⟨(x, y), ⟨hx, hy⟩,
        Metric.mem_ball.mpr (max_lt (Metric.mem_ball.mp hpx) (Metric.mem_ball.mp hpy))⟩
  · simp only [lt_top_iff_ne_top, ← Metric.isBounded_iff_ediam_ne_top]
    rw [← univ_prod_univ]
    exact Bornology.isBounded_prod_of_nonempty (univ_nonempty.prod univ_nonempty)
abbrev ProductMetricSpaceProperties := theorem_76

end Kaplansky.SetTheoryAndMetricSpaces.Section6_1
