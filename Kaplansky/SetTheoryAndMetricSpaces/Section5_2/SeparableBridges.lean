import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Sets.OpenCover
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace
open scoped Topology
universe u v

abbrev openCover {α : Type u} [TopologicalSpace α] {ι : Type v} (U : ι → Opens α) := IsOpenCover U
abbrev OpenCover := @openCover
abbrev subcover {α : Type u} [TopologicalSpace α] {ι : Type v}
    (U : ι → Opens α) (J : Set ι) := IsOpenCover (fun j : J => U j)
abbrev Subcover := @subcover

theorem separabilityCriterion (α : Type u) [TopologicalSpace α] :
    SeparableSpace α ↔ ∃ S : Set α, S.Countable ∧ Dense S :=
  ⟨fun _ => exists_countable_dense α, fun h => ⟨h⟩⟩
abbrev SeparabilityCriterion := separabilityCriterion

theorem countableBaseCriterion (α : Type u) [TopologicalSpace α] :
    SecondCountableTopology α ↔ ∃ B : Set (Set α), B.Countable ∧ IsTopologicalBasis B := by
  constructor
  · intro h
    obtain ⟨B, hc, _, hB⟩ := exists_countable_basis α
    exact ⟨B, hc, hB⟩
  · rintro ⟨B, hc, hB⟩
    exact hB.secondCountableTopology hc
abbrev CountableBaseCriterion := countableBaseCriterion

theorem openBaseCriterion {α : Type u} [TopologicalSpace α] (B : Set (Set α)) :
    IsTopologicalBasis B ↔ (∀ U ∈ B, IsOpen U) ∧
      ∀ U : Set α, IsOpen U → ∃ C ⊆ B, U = ⋃₀ C := by
  constructor
  · intro h; exact ⟨fun _ hU => h.isOpen hU, fun _ hU => h.open_eq_sUnion hU⟩
  · rintro ⟨ho, hc⟩
    apply isTopologicalBasis_of_isOpen_of_nhds ho
    intro x U hx hU
    obtain ⟨C, hCB, rfl⟩ := hc U hU
    obtain ⟨V, hVC, hxV⟩ := hx
    exact ⟨V, hCB hVC, hxV, subset_sUnion_of_mem hVC⟩
abbrev OpenBaseCriterion := @openBaseCriterion

theorem lindelofCoverCriterion (α : Type u) [TopologicalSpace α] :
    LindelofSpace α ↔ ∀ (ι : Type u) (U : ι → Set α), (∀ i, IsOpen (U i)) →
      (⋃ i, U i) = univ → ∃ J : Set ι, J.Countable ∧ (⋃ i ∈ J, U i) = univ := by
  rw [← isLindelof_univ_iff, isLindelof_iff_countable_subcover]
  simp only [univ_subset_iff]
abbrev LindelofCoverCriterion := lindelofCoverCriterion

theorem allOpensBase {α : Type u} [TopologicalSpace α] :
    IsTopologicalBasis {U : Set α | IsOpen U} := isTopologicalBasis_opens
abbrev AllOpensBase := @allOpensBase

theorem allBallsBase {α : Type u} [MetricSpace α] :
    IsTopologicalBasis {U : Set α | ∃ x : α, ∃ r : ℝ, U = Metric.ball x r} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro U ⟨x, r, rfl⟩; exact Metric.isOpen_ball
  · intro x U hx hU
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
    exact ⟨Metric.ball x r, ⟨x, r, rfl⟩, Metric.mem_ball_self hr, hsub⟩
abbrev AllBallsBase := @allBallsBase

theorem realSpaceSeparable : SeparableSpace ℝ ∧ DenseRange ((↑) : ℚ → ℝ) :=
  ⟨inferInstance, Rat.denseRange_cast⟩
abbrev RealSpaceSeparable := realSpaceSeparable
theorem euclideanSpaceSeparable (n : ℕ) : SeparableSpace (EuclideanSpace ℝ (Fin n)) ∧
    DenseRange (fun q : Fin n → ℚ => WithLp.toLp 2 (fun i => (q i : ℝ))) := by
  refine ⟨inferInstance, ?_⟩
  exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.surjective.denseRange.comp
    (DenseRange.piMap (fun _ : Fin n => Rat.denseRange_cast))
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).symm.continuous
abbrev EuclideanSpaceSeparable := euclideanSpaceSeparable

theorem discreteDenseSubset {α : Type u} [TopologicalSpace α] [DiscreteTopology α] (S : Set α) :
    Dense S ↔ S = univ := by rw [dense_iff_closure_eq, (isClosed_discrete S).closure_eq]
abbrev DiscreteDenseSubset := @discreteDenseSubset
theorem uncountableDiscreteNotSeparable (α : Type u) [TopologicalSpace α] [DiscreteTopology α]
    (h : ¬ _root_.Countable α) : ¬ SeparableSpace α := fun hc =>
  h (separableSpace_iff_countable.mp hc)
abbrev UncountableDiscreteNotSeparable := uncountableDiscreteNotSeparable

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
