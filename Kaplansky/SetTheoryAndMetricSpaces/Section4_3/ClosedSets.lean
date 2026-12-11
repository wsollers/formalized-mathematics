import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

abbrev convergence {α : Type u} [TopologicalSpace α] (s : ℕ → α) (x : α) := Tendsto s atTop (nhds x)
abbrev Convergence := @convergence
abbrev closedSet {α : Type u} [TopologicalSpace α] (S : Set α) := IsClosed S
abbrev ClosedSet := @closedSet
abbrev setClosure {α : Type u} [TopologicalSpace α] (S : Set α) := closure S
abbrev SetClosure := @setClosure
abbrev limitPoint {α : Type u} [TopologicalSpace α] (S : Set α) (x : α) := AccPt x (𝓟 S)
abbrev LimitPoint := @limitPoint
abbrev connected (α : Type u) [TopologicalSpace α] := PreconnectedSpace α
abbrev Connected := connected

abbrev sphere {α : Type u} [MetricSpace α] (x : α) (r : ℝ) := Metric.sphere x r
abbrev Sphere := @sphere
abbrev setDistance {α : Type u} [MetricSpace α] (A B : Set α) := ⨅ a ∈ A, Metric.infEDist a B
abbrev SetDistance := @setDistance

theorem theorem_32 {α : Type u} [MetricSpace α] (A : Set α) (x : α) :
    (∃ s : ℕ → α, (∀ n, s n ∈ A) ∧ Tendsto s atTop (nhds x)) ↔
      ∀ r > 0, (Metric.ball x r ∩ A).Nonempty := by
  rw [← mem_closure_iff_seq_limit]
  exact mem_closure_iff_nhds_basis' Metric.nhds_basis_ball
abbrev SequentialApproachIffEveryBallMeetsSet := @theorem_32

theorem theorem_33 {α : Type u} [MetricSpace α] (A : Set α) :
    IsClosed A ↔ IsOpen Aᶜ := isOpen_compl_iff.symm
abbrev ClosedIffComplementOpen := @theorem_33

theorem theorem_34 {α : Type u} [MetricSpace α] (S : Set (Set α))
    (h : ∀ A ∈ S, IsClosed A) : IsClosed (⋂₀ S) := isClosed_sInter h
abbrev ArbitraryIntersectionsOfClosedSetsAreClosed := @theorem_34

theorem theorem_35 {α : Type u} [MetricSpace α] (S : Set (Set α))
    (hS : S.Finite) (h : ∀ A ∈ S, IsClosed A) : IsClosed (⋃₀ S) := by
  simpa only [sUnion_eq_biUnion] using hS.isClosed_biUnion h
abbrev FiniteUnionsOfClosedSetsAreClosed := @theorem_35

theorem theorem_36 {α : Type u} [MetricSpace α] (A : Set α) (x : α) :
    (x ∈ closure A ↔ ∀ N ∈ nhds x, (N ∩ A).Nonempty) ∧
    (x ∈ closure A ↔ ∃ s : ℕ → α, (∀ n, s n ∈ A) ∧ Tendsto s atTop (nhds x)) :=
  ⟨mem_closure_iff_nhds, mem_closure_iff_seq_limit⟩
abbrev ClosureNeighborhoodAndSequenceCharacterizations := @theorem_36

theorem theorem_37 {α : Type u} [MetricSpace α] {s t : ℕ → α} {x y : α}
    (hs : Tendsto s atTop (nhds x)) (ht : Tendsto t atTop (nhds y)) :
    Tendsto (fun n => dist (s n) (t n)) atTop (nhds (dist x y)) := hs.dist ht
abbrev DistancePreservesSequenceLimits := @theorem_37

theorem convergenceMetricCriterion {α : Type u} [MetricSpace α] (s : ℕ → α) (x : α) :
    Tendsto s atTop (nhds x) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (s n) x < ε := Metric.tendsto_atTop
abbrev ConvergenceMetricCriterion := @convergenceMetricCriterion

theorem convergenceNeighborhoodCriterion {α : Type u} [MetricSpace α] (s : ℕ → α) (x : α) :
    Tendsto s atTop (nhds x) ↔ ∀ N ∈ nhds x, ∃ k, ∀ n ≥ k, s n ∈ N := by
  simp only [Filter.Tendsto, Filter.le_def, Filter.mem_map, mem_atTop_sets, mem_preimage]
abbrev ConvergenceNeighborhoodCriterion := @convergenceNeighborhoodCriterion

theorem closedSequenceCriterion {α : Type u} [MetricSpace α] (A : Set α) :
    IsClosed A ↔ IsSeqClosed A := isSeqClosed_iff_isClosed.symm
abbrev ClosedSequenceCriterion := @closedSequenceCriterion

theorem limitPointClosureCriterion {α : Type u} [MetricSpace α] (A : Set α) (x : α) :
    AccPt x (𝓟 A) ↔ x ∈ closure (A \ {x}) := by
  rw [accPt_principal_iff_nhdsWithin, mem_closure_iff_nhdsWithin_neBot]
abbrev LimitPointClosureCriterion := @limitPointClosureCriterion

theorem trivialClopen (α : Type u) [MetricSpace α] :
    IsClopen (∅ : Set α) ∧ IsClopen (univ : Set α) := ⟨isClopen_empty, isClopen_univ⟩
abbrev TrivialClopen := trivialClopen

theorem discreteClopen {α : Type u} [MetricSpace α] [DiscreteTopology α] (A : Set α) :
    IsClopen A := ⟨isClosed_discrete A, isOpen_discrete A⟩
abbrev DiscreteClopen := @discreteClopen

theorem connectedClopenCriterion (α : Type u) [MetricSpace α] :
    PreconnectedSpace α ↔ ∀ A : Set α, IsClopen A → A = ∅ ∨ A = univ :=
  preconnectedSpace_iff_clopen
abbrev ConnectedClopenCriterion := connectedClopenCriterion

theorem realConnected : PreconnectedSpace ℝ := inferInstance
abbrev RealConnected := realConnected

theorem closureIntersection {α : Type u} [MetricSpace α] (A : Set α) :
    closure A = ⋂₀ {F : Set α | IsClosed F ∧ A ⊆ F} := rfl
abbrev ClosureIntersection := @closureIntersection

theorem closureSmallest {α : Type u} [MetricSpace α] (A : Set α) :
    IsClosed (closure A) ∧ A ⊆ closure A ∧
      ∀ F : Set α, IsClosed F → A ⊆ F → closure A ⊆ F :=
  ⟨isClosed_closure, subset_closure, fun _ hF hsub => closure_minimal hsub hF⟩
abbrev ClosureSmallest := @closureSmallest

theorem limitPointOutside {α : Type u} [MetricSpace α] {A : Set α} {x : α} (hx : x ∉ A) :
    AccPt x (𝓟 A) ↔ x ∈ closure A := by
  rw [limitPointClosureCriterion, sdiff_singleton_eq_self hx]
abbrev LimitPointOutside := @limitPointOutside

theorem reciprocalSequence : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat
abbrev ReciprocalSequence := reciprocalSequence

theorem alternatingReciprocalSequence :
    Tendsto (fun n : ℕ => if n % 2 = 0 then 1 / (((n/2 : ℕ) : ℝ)+1) else 0) atTop (nhds 0) := by
  have hd : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    exact eventually_atTop.mpr ⟨2*n, fun m hm => by omega⟩
  exact (reciprocalSequence.comp hd).if' tendsto_const_nhds
abbrev AlternatingReciprocalSequence := alternatingReciprocalSequence

theorem zeroSequence : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
abbrev ZeroSequence := zeroSequence

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
