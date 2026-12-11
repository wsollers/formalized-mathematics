import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.RemainingClosed
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u

theorem exercise_10 (α : Type u) [MetricSpace α] :
    ((∀ s : ℕ → α, CauchySeq s → ∃ x, ∀ᶠ n in atTop, s n = x) ↔
      (CompleteSpace α ∧ DiscreteTopology α)) ∧
    ((CompleteSpace α ∧ DiscreteTopology α) ↔ ∀ A : Set α, IsComplete A) := by
  have hab : (∀ s : ℕ → α, CauchySeq s → ∃ x, ∀ᶠ n in atTop, s n = x) →
      CompleteSpace α ∧ DiscreteTopology α := by
    intro h
    refine ⟨Metric.complete_of_cauchySeq_tendsto (fun s hs => ?_), ?_⟩
    · obtain ⟨x, hx⟩ := h s hs
      exact ⟨x, tendsto_const_nhds.congr' (hx.mono fun _ h => h.symm)⟩
    · apply (Section4_3.exercise_16 α).mpr
      intro s x hs
      obtain ⟨y, hy⟩ := h s hs.cauchySeq
      have he : x = y := tendsto_nhds_unique hs (tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm))
      simpa only [he] using hy
  refine ⟨⟨hab, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨hc, hd⟩ s hs
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs
    exact ⟨x, (Section4_3.exercise_16 α).mp hd s x hx⟩
  · rintro ⟨hc, hd⟩ A
    exact (isClosed_discrete A).isComplete
  · intro h
    refine ⟨completeSpace_iff_isComplete_univ.mpr (h univ), ?_⟩
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    exact isClosed_compl_iff.mp (h {x}ᶜ).isClosed
abbrev CompleteDiscreteEquivalences := exercise_10

theorem exercise_11 : ∃ A : ℕ → Set ℝ, Antitone A ∧ (∀ n, (A n).Nonempty) ∧
    (∀ n, IsClosed (A n)) ∧ (⋂ n, A n) = ∅ := by
  refine ⟨fun n => Ici (n : ℝ), fun m n h => Ici_subset_Ici.mpr (Nat.cast_le.mpr h),
    fun n => ⟨n, mem_Ici.mpr le_rfl⟩, fun _ => isClosed_Ici, ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact hn.not_ge (mem_iInter.mp hx n)
abbrev DescendingClosedEmptyIntersection := exercise_11

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
