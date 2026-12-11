import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Order

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_2
open Set Filter
open scoped Topology
universe u

abbrev openBall {α : Type u} [MetricSpace α] (x : α) (r : ℝ) := Metric.ball x r
abbrev OpenBall := @openBall
abbrev closedBall {α : Type u} [MetricSpace α] (x : α) (r : ℝ) := Metric.closedBall x r
abbrev ClosedBall := @closedBall
abbrev openSet {α : Type u} [TopologicalSpace α] (U : Set α) := IsOpen U
abbrev OpenSet := @openSet
abbrev neighborhood {α : Type u} [TopologicalSpace α] (x : α) (U : Set α) := U ∈ nhds x
abbrev Neighborhood := @neighborhood
abbrev isolated {α : Type u} [TopologicalSpace α] (x : α) := IsOpen ({x} : Set α)
abbrev Isolated := @isolated
abbrev discrete (α : Type u) [TopologicalSpace α] := DiscreteTopology α
abbrev Discrete := discrete

theorem theorem_27 {α : Type u} [MetricSpace α] (x : α) (r : ℝ) :
    IsOpen (Metric.ball x r) := Metric.isOpen_ball
abbrev OpenBallsAreOpen := @theorem_27

theorem theorem_28 {α : Type u} [MetricSpace α] (S : Set (Set α))
    (h : ∀ U ∈ S, IsOpen U) : IsOpen (⋃₀ S) := isOpen_sUnion h
abbrev ArbitraryUnionsOfOpenSetsAreOpen := @theorem_28

theorem theorem_29 {α : Type u} [MetricSpace α] (S : Set (Set α))
    (hS : S.Finite) (h : ∀ U ∈ S, IsOpen U) : IsOpen (⋂₀ S) := hS.isOpen_sInter h
abbrev FiniteIntersectionsOfOpenSetsAreOpen := @theorem_29

theorem theorem_30 {α : Type u} [MetricSpace α] (U : Set α) :
    IsOpen U ↔ ∃ C : Set (α × ℝ), (∀ p ∈ C, 0 < p.2) ∧
      U = ⋃ p ∈ C, Metric.ball p.1 p.2 := by
  constructor
  · intro hU
    refine ⟨{p | 0 < p.2 ∧ Metric.ball p.1 p.2 ⊆ U}, fun p hp => hp.1, ?_⟩
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
      exact mem_iUnion.mpr ⟨(x,r), mem_iUnion.mpr ⟨⟨hr,hsub⟩, Metric.mem_ball_self hr⟩⟩
    · intro hx
      obtain ⟨p, hp⟩ := mem_iUnion.mp hx
      obtain ⟨hC, hx⟩ := mem_iUnion.mp hp
      exact hC.2 hx
  · rintro ⟨C, _, rfl⟩
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
abbrev OpenIffUnionOfOpenBalls := @theorem_30

theorem theorem_31 {α : Type u} [MetricSpace α] (U : Set α) :
    IsOpen U ↔ ∀ x ∈ U, ∃ N : Set α, N ∈ nhds x ∧ N ⊆ U := by
  constructor
  · intro h x hx; exact ⟨U, h.mem_nhds hx, Subset.rfl⟩
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨N, hN, hsub⟩ := h x hx
    exact mem_of_superset hN hsub
abbrev OpenIffContainsNeighborhoodAtEachPoint := @theorem_31

theorem openBallCriterion {α : Type u} [MetricSpace α] (U : Set α) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U := Metric.isOpen_iff
abbrev OpenBallCriterion := @openBallCriterion

theorem emptyOpen (α : Type u) [MetricSpace α] : IsOpen (∅ : Set α) := isOpen_empty
abbrev EmptyOpen := emptyOpen

theorem univOpen (α : Type u) [MetricSpace α] : IsOpen (univ : Set α) := isOpen_univ
abbrev UnivOpen := univOpen

theorem neighborhoodOpenCriterion {α : Type u} [MetricSpace α] (x : α) (N : Set α) :
    N ∈ nhds x ↔ ∃ U ⊆ N, IsOpen U ∧ x ∈ U := mem_nhds_iff
abbrev NeighborhoodOpenCriterion := @neighborhoodOpenCriterion

theorem neighborhoodBallCriterion {α : Type u} [MetricSpace α] (x : α) (N : Set α) :
    N ∈ nhds x ↔ ∃ r > 0, Metric.ball x r ⊆ N := Metric.mem_nhds_iff
abbrev NeighborhoodBallCriterion := @neighborhoodBallCriterion

theorem neighborhoodContainingBall {α : Type u} [MetricSpace α] (x : α) (N : Set α) :
    N ∈ nhds x ↔ ∃ c r, 0 < r ∧ x ∈ Metric.ball c r ∧ Metric.ball c r ⊆ N := by
  constructor
  · intro h
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
    exact ⟨x,r,hr,Metric.mem_ball_self hr,hsub⟩
  · rintro ⟨c,r,_,hx,hsub⟩
    exact mem_of_superset (Metric.isOpen_ball.mem_nhds hx) hsub
abbrev NeighborhoodContainingBall := @neighborhoodContainingBall

theorem closedBallNeighborhood {α : Type u} [MetricSpace α] (x : α) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x r ∈ nhds x := Metric.closedBall_mem_nhds x hr
abbrev ClosedBallNeighborhood := @closedBallNeighborhood

theorem discreteCriteria (α : Type u) [MetricSpace α] :
    (DiscreteTopology α ↔ ∀ U : Set α, IsOpen U) ∧
    (DiscreteTopology α ↔ ∀ x : α, IsOpen ({x} : Set α)) :=
  ⟨discreteTopology_iff_forall_isOpen, discreteTopology_iff_isOpen_singleton⟩
abbrev DiscreteCriteria := discreteCriteria

end Kaplansky.SetTheoryAndMetricSpaces.Section4_2

