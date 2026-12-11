import Kaplansky.SetTheoryAndMetricSpaces.Section5_1.RationalCauchy
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Rat.Encodable

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace
open scoped Topology
universe u v

theorem exercise_1 {α : Type u} [MetricSpace α] [SeparableSpace α] (A : Set α) :
    SeparableSpace A := by
  haveI : SecondCountableTopology α := UniformSpace.secondCountable_of_separable α
  infer_instance
abbrev SeparableSubspaces := @exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] (A : ℕ → Set α)
    (hA : ∀ n, SeparableSpace (A n)) : SeparableSpace (⋃ n, A n) := by
  apply IsSeparable.separableSpace
  apply IsSeparable.iUnion
  intro n
  letI := hA n
  simpa only [Subtype.range_coe] using
    (isSeparable_range (f := (Subtype.val : A n → α)) continuous_subtype_val)
abbrev CountableUnionSeparable := @exercise_2

theorem exercise_3 :
    (∀ (α : Type u) (β : Type v) [MetricSpace α] [MetricSpace β] [SeparableSpace α]
      (f : α → β), Continuous f → Function.Surjective f → SeparableSpace β) ∧
    (∃ f : ℕ → ℚ, CompleteSpace ℕ ∧ Continuous f ∧ Function.Surjective f ∧ ¬ CompleteSpace ℚ) := by
  constructor
  · intro α β _ _ _ f hf hs
    exact hs.denseRange.separableSpace hf
  · obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
    refine ⟨f, inferInstance, continuous_of_discreteTopology, hf, ?_⟩
    intro hc
    obtain ⟨s, hs, _, hn⟩ := Section5_1.rationalCauchyNoLimit
    exact hn (cauchySeq_tendsto_of_complete hs)
abbrev ContinuousImagesSeparableNotComplete := exercise_3

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
