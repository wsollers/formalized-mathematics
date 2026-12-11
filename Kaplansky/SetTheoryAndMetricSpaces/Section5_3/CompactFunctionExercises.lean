import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactBasics
import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set Filter TopologicalSpace
open scoped Topology
universe u

theorem exercise_5 {α : Type u} [MetricSpace α] (A B : Set α)
    (ha : IsClosed A) (hb : IsCompact B) (hd : Disjoint A B) :
    0 < Section4_3.setDistance A B := by
  rcases B.eq_empty_or_nonempty with he | hn
  · simp [he, Section4_3.setDistance, Metric.infEDist_empty]
  obtain ⟨b, hB, hmin⟩ := hb.exists_isMinOn hn Metric.continuous_infEDist.continuousOn
  have hp : 0 < Metric.infEDist b A := Metric.infEDist_pos_iff_notMem_closure.mpr (by
    rw [ha.closure_eq]
    exact fun hA => disjoint_left.mp hd hA hB)
  apply hp.trans_le
  apply le_iInf
  intro a
  apply le_iInf
  intro hA
  apply le_iInf
  intro y
  apply le_iInf
  intro hY
  exact (hmin hY).trans (by simpa only [edist_comm] using Metric.infEDist_le_edist_of_mem hA)
abbrev ClosedCompactPositiveDistance := @exercise_5

theorem exercise_6 {α : Type u} [MetricSpace α] [CompactSpace α] (f : α → ℝ)
    (hf : UpperSemicontinuous f) : BddAbove (range f) ∧
      (Nonempty α → ∃ a : α, ∀ x, f x ≤ f a) := by
  refine ⟨?_, ?_⟩
  · simpa only [image_univ] using (hf.upperSemicontinuousOn univ).bddAbove_of_isCompact isCompact_univ
  · intro hn
    letI := hn
    obtain ⟨a, _, ha⟩ := (hf.upperSemicontinuousOn univ).exists_isMaxOn univ_nonempty isCompact_univ
    exact ⟨a, fun x => ha (mem_univ x)⟩
abbrev UpperSemicontinuousAttainsMaximum := @exercise_6

theorem exercise_7 {α : Type u} [MetricSpace α] (F : ℕ → α → α) (f : α → α)
    (hF : ∀ n, Isometry (F n)) (_hs : ∀ n, Function.Surjective (F n))
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x))) :
    Isometry f ∧ (CompactSpace α → TendstoUniformly F f atTop) := by
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    apply tendsto_nhds_unique ((hp x).dist (hp y))
    simpa only [funext (fun n => (hF n).dist_eq x y)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => dist x y) atTop (nhds (dist x y)))
  · intro hc
    letI := hc
    have he : Equicontinuous F := by
      intro x
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      exact ⟨ε, hε, fun y hy n => by simpa only [(hF n).dist_eq, dist_comm] using hy⟩
    exact UniformFun.tendsto_iff_tendstoUniformly.mp
      ((he.tendsto_uniformFun_iff_pi atTop f).mpr (tendsto_pi_nhds.mpr hp))
abbrev PointwiseLimitIsometries := @exercise_7

theorem exercise_8 {α : Type u} [MetricSpace α] [CompactSpace α]
    (F : ℕ → α → ℝ) (f : α → ℝ) (hF : ∀ n, Continuous (F n)) (hm : Antitone F)
    (hf : Continuous f) (hp : ∀ x, Tendsto (fun n => F n x) atTop (nhds (f x))) :
    TendstoUniformly F f atTop := Antitone.tendstoUniformly_of_forall_tendsto hF hm hf hp
abbrev DiniUniformConvergence := @exercise_8

theorem exercise_9 {α : Type u} [MetricSpace α] (A : Set α) :
    IsClosed A ↔ ∀ K : Set α, IsCompact K → IsClosed (A ∩ K) :=
  CompactlyGeneratedSpace.isClosed_iff_of_t2 A
abbrev ClosedIffCompactIntersectionsClosed := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
