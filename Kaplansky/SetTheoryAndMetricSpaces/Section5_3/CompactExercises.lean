import Kaplansky.SetTheoryAndMetricSpaces.Section5_3.CompactClaims
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_3
open Set TopologicalSpace
universe u v

theorem exercise_1 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    [CompactSpace α] (f : α → β) (hf : Continuous f) : IsCompact (range f) :=
  isCompact_range hf
abbrev ContinuousImageCompact := @exercise_1

theorem exercise_2 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    [CompactSpace α] (f : α → β) (hf : Continuous f) : IsClosedMap f := by
  intro A hA
  exact (hA.isCompact.image hf).isClosed
abbrev ContinuousCompactMapClosed := @exercise_2

theorem exercise_3 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    [CompactSpace α] (f : α ≃ β) (hf : Continuous f) : Continuous f.symm :=
  hf.continuous_symm_of_equiv_compact_to_t2
abbrev ContinuousCompactBijectionInverse := @exercise_3

end Kaplansky.SetTheoryAndMetricSpaces.Section5_3
