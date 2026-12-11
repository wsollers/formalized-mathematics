import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u v

theorem theorem_75 {α : Type u} [MetricSpace α] [CompactSpace α]
    {ι : Type v} [Nonempty ι] (U : ι → Set α) (ho : ∀ i, IsOpen (U i))
    (hc : (⋃ i, U i) = univ) : ∃ ε, lebesgueNumber U ε := by
  obtain ⟨ε, hε, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (show (univ : Set α) ⊆ ⋃ i, U i by rw [hc])
  refine ⟨ε, hε, ?_⟩
  intro A hA
  rcases A.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact ⟨Classical.arbitrary ι, he ▸ empty_subset _⟩
  · obtain ⟨i, hi⟩ := h x (mem_univ x)
    refine ⟨i, fun y hy => hi ?_⟩
    apply Metric.mem_ball.mpr
    have hh := (Metric.edist_le_ediam_of_mem hy hx).trans_lt hA
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hh
abbrev CompactOpenCoverHasLebesgueNumber := @theorem_75

theorem compactSubsetClosed {α : Type u} [MetricSpace α] {A : Set α}
    (h : IsCompact A) : IsClosed A := h.isClosed
abbrev CompactSubsetClosed := @compactSubsetClosed

theorem realCompactCriterion (A : Set ℝ) :
    IsCompact A ↔ IsClosed A ∧ Bornology.IsBounded A := Metric.isCompact_iff_isClosed_bounded
abbrev RealCompactCriterion := realCompactCriterion

theorem closedContainsSupremum (A : Set ℝ) (hc : IsClosed A) (hn : A.Nonempty)
    (hb : BddAbove A) : sSup A ∈ A := hc.csSup_mem hn hb
abbrev ClosedContainsSupremum := closedContainsSupremum

theorem upperSemicontinuousCriterion {α : Type u} [MetricSpace α] (f : α → ℝ) :
    UpperSemicontinuous f ↔ ∀ t : ℝ, IsClosed {x | t ≤ f x} :=
  upperSemicontinuous_iff_isClosed_preimage
abbrev UpperSemicontinuousCriterion := @upperSemicontinuousCriterion

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
