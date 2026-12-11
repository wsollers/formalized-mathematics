import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u

theorem theorem_50 (α : Type u) [MetricSpace α] : CompleteSpace α ↔
    ∀ A : ℕ → Set α, Antitone A → (∀ n, (A n).Nonempty) → (∀ n, IsClosed (A n)) →
      Tendsto (fun n => Metric.ediam (A n)) atTop (nhds 0) → (⋂ n, A n).Nonempty := by
  classical
  constructor
  · intro hc A hanti hne hclosed hdiam
    choose a ha using hne
    have hs : CauchySeq a := by
      apply EMetric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiam.eventually (gt_mem_nhds hε))
      refine ⟨N, fun m hm n hn => ?_⟩
      exact (Metric.edist_le_ediam_of_mem (hanti hm (ha m)) (hanti hn (ha n))).trans_lt (hN N le_rfl)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hs
    refine ⟨x, mem_iInter.mpr fun n => ?_⟩
    apply (hclosed n).mem_of_tendsto hx
    exact eventually_atTop.mpr ⟨n, fun m hm => hanti hm (ha m)⟩
  · intro h
    apply Metric.complete_of_cauchySeq_tendsto
    intro s hs
    let A : ℕ → Set α := fun n => closure (s '' Ici n)
    have hanti : Antitone A := fun m n hmn => closure_mono (image_mono (Ici_subset_Ici.mpr hmn))
    have hne (n : ℕ) : (A n).Nonempty := ⟨s n, subset_closure ⟨n, mem_Ici.mpr le_rfl, rfl⟩⟩
    have hdiam : Tendsto (fun n => Metric.ediam (A n)) atTop (nhds 0) := by
      apply ENNReal.tendsto_atTop_zero.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hs ε hε
      refine ⟨N, fun n hn => ?_⟩
      change Metric.ediam (closure (s '' Ici n)) ≤ ε
      rw [Metric.ediam_closure]
      apply Metric.ediam_le
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (hN i (hn.trans hi) j (hn.trans hj)).le
    obtain ⟨x, hx⟩ := h A hanti hne (fun _ => isClosed_closure) hdiam
    refine ⟨x, EMetric.tendsto_atTop.mpr ?_⟩
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiam.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn => ?_⟩
    exact (Metric.edist_le_ediam_of_mem
      (subset_closure (mem_image_of_mem s hn) : s n ∈ A N) (mem_iInter.mp hx N)).trans_lt (hN N le_rfl)
abbrev CompletenessIffShrinkingClosedIntersectionProperty := @theorem_50

theorem shrinkingIntersectionSubsingleton {α : Type u} [MetricSpace α] (A : ℕ → Set α)
    (h : Tendsto (fun n => Metric.ediam (A n)) atTop (nhds 0)) : (⋂ n, A n).Subsingleton := by
  intro x hx y hy
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  exact ge_of_tendsto h (Eventually.of_forall fun n =>
    Metric.edist_le_ediam_of_mem (mem_iInter.mp hx n) (mem_iInter.mp hy n))
abbrev ShrinkingIntersectionSubsingleton := @shrinkingIntersectionSubsingleton

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1

