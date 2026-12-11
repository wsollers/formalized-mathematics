import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology
universe u v

abbrev cauchySequence {α : Type u} [UniformSpace α] (s : ℕ → α) := CauchySeq s
abbrev CauchySequence := @cauchySequence
abbrev complete (α : Type u) [UniformSpace α] := CompleteSpace α
abbrev Complete := complete
abbrev uniformContinuity {α : Type u} {β : Type v} [UniformSpace α] [UniformSpace β]
    (f : α → β) := UniformContinuous f
abbrev UniformContinuity := @uniformContinuity
abbrev completion (α : Type u) [UniformSpace α] := UniformSpace.Completion α
abbrev Completion := completion
abbrev uniformConvergence {α : Type u} {β : Type v} [UniformSpace β]
    (s : ℕ → α → β) (f : α → β) := TendstoUniformly s f atTop
abbrev UniformConvergence := @uniformConvergence
abbrev subsequence {α : Type u} (s : ℕ → α) (φ : ℕ ↪o ℕ) := s ∘ φ
abbrev Subsequence := @subsequence
abbrev boundedContinuousFunctions (α : Type u) (β : Type v) [TopologicalSpace α] [PseudoMetricSpace β] :=
  BoundedContinuousFunction α β
abbrev BoundedContinuousFunctions := boundedContinuousFunctions
abbrev boundedFunction {α : Type u} {β : Type v} [Bornology β] (f : α → β) := Bornology.IsBounded (range f)
abbrev BoundedFunction := @boundedFunction

def metricConvex (α : Type u) [MetricSpace α] : Prop :=
  ∀ x y : α, x ≠ y → ∃ z, z ≠ x ∧ z ≠ y ∧ dist x y = dist x z + dist z y
abbrev MetricConvex := metricConvex

theorem theorem_43 {α : Type u} [MetricSpace α] {s : ℕ → α} {x : α}
    (h : Tendsto s atTop (nhds x)) : CauchySeq s := h.cauchySeq
abbrev ConvergentSequencesAreCauchy := @theorem_43

theorem theorem_44 {α : Type u} [MetricSpace α] {s : ℕ → α} (hs : CauchySeq s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : α} (ht : Tendsto (s ∘ φ) atTop (nhds x)) :
    Tendsto s atTop (nhds x) := tendsto_nhds_of_cauchySeq_of_subseq hs hφ.tendsto_atTop ht
abbrev CauchySequenceWithConvergentSubsequenceConverges := @theorem_44

theorem theorem_45 {α : Type u} [MetricSpace α] {s : ℕ → α} (hs : CauchySeq s) :
    Metric.ediam (range s) ≠ ⊤ := hs.isBounded_range.ediam_ne_top
abbrev CauchySequenceHasBoundedRange := @theorem_45

theorem theorem_46 {α : Type u} [LinearOrder α] (s : ℕ → α) (hs : Function.Injective s) :
    ∃ φ : ℕ ↪o ℕ, StrictMono (s ∘ φ) ∨ StrictAnti (s ∘ φ) := by
  obtain ⟨φ, hp | hn⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) s
  · exact ⟨φ, Or.inl hp⟩
  · refine ⟨φ, Or.inr ?_⟩
    intro m n hmn
    exact lt_of_le_of_ne (le_of_not_gt (hn m n hmn)) ((hs.ne (φ.strictMono hmn).ne).symm)
abbrev DistinctSequenceInChainHasMonotoneSubsequence := @theorem_46

theorem theorem_47 : CompleteSpace ℝ := inferInstance
abbrev RealNumbersAreComplete := theorem_47

theorem theorem_48 {α : Type u} [MetricSpace α] [CompleteSpace α] {A : Set α} (hA : IsClosed A) :
    CompleteSpace A := hA.isComplete.completeSpace_coe
abbrev ClosedSubsetOfCompleteSpaceIsComplete := @theorem_48

theorem theorem_49 {α : Type u} [MetricSpace α] (A : Set α) [CompleteSpace A] : IsClosed A :=
  (completeSpace_coe_iff_isComplete.mp inferInstance).isClosed
abbrev CompleteSubspaceIsClosed := @theorem_49

theorem cauchyMetricCriterion {α : Type u} [MetricSpace α] (s : ℕ → α) :
    CauchySeq s ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (s m) (s n) < ε := Metric.cauchySeq_iff
abbrev CauchyMetricCriterion := @cauchyMetricCriterion

theorem completenessSequenceCriterion (α : Type u) [MetricSpace α] :
    CompleteSpace α ↔ ∀ s : ℕ → α, CauchySeq s → ∃ x, Tendsto s atTop (nhds x) :=
  ⟨fun _ _ hs => cauchySeq_tendsto_of_complete hs, Metric.complete_of_cauchySeq_tendsto⟩
abbrev CompletenessSequenceCriterion := completenessSequenceCriterion

theorem uniformContinuityMetricCriterion {α : Type u} {β : Type v} [MetricSpace α] [MetricSpace β]
    (f : α → β) : UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ x y,
      dist x y < δ → dist (f x) (f y) < ε := Metric.uniformContinuous_iff
abbrev UniformContinuityMetricCriterion := @uniformContinuityMetricCriterion

theorem uniformConvergenceMetricCriterion {α : Type u} {β : Type v} [MetricSpace β]
    (s : ℕ → α → β) (f : α → β) : TendstoUniformly s f atTop ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (s n x) (f x) < ε := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, dist_comm]
abbrev UniformConvergenceMetricCriterion := @uniformConvergenceMetricCriterion

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
