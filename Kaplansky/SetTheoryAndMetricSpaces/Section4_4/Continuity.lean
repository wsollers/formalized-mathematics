import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Homeomorph.Defs

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set Filter
open scoped Topology
universe u v

abbrev continuityAt {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) (x : α) := ContinuousAt f x
abbrev ContinuityAt := @continuityAt
abbrev continuity {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) := Continuous f
abbrev Continuity := @continuity
abbrev denseSet {α : Type u} [TopologicalSpace α] (A : Set α) := Dense A
abbrev DenseSet := @denseSet
abbrev homeomorphism (α : Type u) (β : Type v) [TopologicalSpace α] [TopologicalSpace β] := α ≃ₜ β
abbrev Homeomorphism := homeomorphism
abbrev openMap {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) := IsOpenMap f
abbrev OpenMap := @openMap
abbrev closedMap {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]
    (f : α → β) := IsClosedMap f
abbrev ClosedMap := @closedMap

theorem theorem_38 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (f : α → β) (x : α) :
    ContinuousAt f x ↔ ∀ V ∈ nhds (f x), ∃ U ∈ nhds x, f '' U ⊆ V := by
  constructor
  · intro h V hV
    exact ⟨f ⁻¹' V, h hV, image_preimage_subset f V⟩
  · intro h
    change Filter.Tendsto f (nhds x) (nhds (f x))
    intro V hV
    obtain ⟨U, hU, hu⟩ := h V hV
    change f ⁻¹' V ∈ nhds x
    exact Filter.mem_of_superset hU (image_subset_iff.mp hu)
abbrev ContinuityAtPointIffNeighborhoodCriterion := @theorem_38

theorem theorem_39 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (f : α → β) (x : α) :
    ContinuousAt f x ↔ ∀ s : ℕ → α, Tendsto s atTop (nhds x) →
      Tendsto (f ∘ s) atTop (nhds (f x)) := tendsto_nhds_iff_seq_tendsto
abbrev ContinuityAtPointIffSequentialContinuity := @theorem_39

theorem theorem_40 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β] (f : α → β) :
    (Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U)) ∧
    (Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F)) :=
  ⟨continuous_def, continuous_iff_isClosed⟩
abbrev ContinuityIffOpenAndClosedPreimageCriteria := @theorem_40

theorem theorem_41 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    {f g : α → β} (hf : Continuous f) (hg : Continuous g) : IsClosed {x | f x = g x} :=
  isClosed_eq hf hg
abbrev ContinuousEqualizerIsClosed := @theorem_41

theorem theorem_42 {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    {A : Set α} (hA : Dense A) {f g : α → β} (hf : Continuous f) (hg : Continuous g)
    (he : EqOn f g A) : f = g := by
  funext x
  exact he.closure hf hg (hA x)
abbrev ContinuousMapsAgreeingOnDenseSetAreEqual := @theorem_42

theorem continuityMetricCriterion {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (f : α → β) (x : α) : ContinuousAt f x ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ ⦃y : α⦄, dist y x < δ → dist (f y) (f x) < ε := Metric.continuousAt_iff
abbrev ContinuityMetricCriterion := @continuityMetricCriterion

theorem continuityPointwiseCriterion {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (f : α → β) : Continuous f ↔ ∀ x, ContinuousAt f x := continuous_iff_continuousAt
abbrev ContinuityPointwiseCriterion := @continuityPointwiseCriterion

theorem densityClosureCriterion {α : Type u} [MetricSpace α] (A : Set α) :
    Dense A ↔ closure A = univ := dense_iff_closure_eq
abbrev DensityClosureCriterion := @densityClosureCriterion

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
