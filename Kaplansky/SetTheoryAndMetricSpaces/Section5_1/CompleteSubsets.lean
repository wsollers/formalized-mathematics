import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u

theorem exercise_5 {α : Type u} [MetricSpace α]
    (h : ∀ A : Set α, A.Countable → IsClosed A → CompleteSpace A) : CompleteSpace α := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  by_contra hn
  have hclosed : IsClosed (range s) := isClosed_range_of_not_tendsto fun x φ hφ hx =>
    hn ⟨x, tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop hx⟩
  letI := h (range s) (countable_range s) hclosed
  let t : ℕ → range s := fun n => ⟨s n, mem_range_self n⟩
  have ht : CauchySeq t := Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := s)).mp hs)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ht
  exact hn ⟨x.val, continuous_subtype_val.tendsto x |>.comp hx⟩
abbrev CountableClosedSubsetsDetectComplete := @exercise_5

theorem exercise_6 {α : Type u} [MetricSpace α]
    (h : ∀ x : α, ∀ r : ℝ, CompleteSpace (Metric.closedBall x r)) : CompleteSpace α := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hs
  letI := h (s 0) R
  let t : ℕ → Metric.closedBall (s 0) R := fun n => ⟨s n, (hR n 0).le⟩
  have ht : CauchySeq t := Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := s)).mp hs)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ht
  exact ⟨x.val, continuous_subtype_val.tendsto x |>.comp hx⟩
abbrev ClosedBallsDetectComplete := @exercise_6

theorem exercise_7 {α : Type u} [MetricSpace α] {A B : Set α}
    (hA : IsComplete A) (hB : IsComplete B) : IsComplete (A ∪ B) ∧ IsComplete (A ∩ B) := by
  refine ⟨hA.union hB, ?_⟩
  intro l hl hlAB
  letI : NeBot l := hl.1
  obtain ⟨x, hx, hlim⟩ := hA l hl (hlAB.trans (principal_mono.mpr inter_subset_left))
  exact ⟨x, ⟨hx, hB.isClosed.mem_of_tendsto hlim
    (le_principal_iff.mp (hlAB.trans (principal_mono.mpr inter_subset_right)))⟩, hlim⟩
abbrev CompleteUnionAndIntersection := @exercise_7

theorem exercise_8 {α : Type u} [MetricSpace α] (a : α) :
    UniformContinuous (fun x => dist a x) := uniformContinuous_const.dist uniformContinuous_id
abbrev PointDistanceUniformlyContinuous := @exercise_8

theorem exercise_9 {α : Type u} [MetricSpace α] (A : Set α) (_hA : A.Nonempty) :
    UniformContinuous (fun x => Metric.infDist x A) := Metric.uniformContinuous_infDist_pt A
abbrev SetDistanceUniformlyContinuous := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1

