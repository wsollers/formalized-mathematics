import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Bases

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Filter Topology TopologicalSpace
universe u v w

theorem metricTopology (X : Type u) [MetricSpace X] (s : Set X) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, Metric.ball x ε ⊆ s := Metric.isOpen_iff
abbrev MetricTopology := @metricTopology

theorem openSetAxioms (X : Type u) [TopologicalSpace X] :
    IsOpen (∅ : Set X) ∧ IsOpen (univ : Set X) ∧
    (∀ S : Set (Set X), (∀ s ∈ S, IsOpen s) → IsOpen (⋃₀ S)) ∧
    (∀ S : Set (Set X), S.Finite → (∀ s ∈ S, IsOpen s) → IsOpen (⋂₀ S)) :=
  ⟨isOpen_empty, isOpen_univ, fun _ h => isOpen_sUnion h,
    fun _ hf h => hf.isOpen_sInter h⟩
abbrev OpenSetAxioms := @openSetAxioms

theorem closedSetAxioms (X : Type u) [TopologicalSpace X] :
    IsClosed (∅ : Set X) ∧ IsClosed (univ : Set X) ∧
    (∀ S : Set (Set X), (∀ s ∈ S, IsClosed s) → IsClosed (⋂₀ S)) ∧
    (∀ S : Set (Set X), S.Finite → (∀ s ∈ S, IsClosed s) → IsClosed (⋃₀ S)) :=
  ⟨isClosed_empty, isClosed_univ, fun _ h => isClosed_sInter h,
    fun _ hf h => by simpa only [sUnion_eq_biUnion] using hf.isClosed_biUnion h⟩
abbrev ClosedSetAxioms := @closedSetAxioms

theorem neighborhoodCriterion {X : Type u} [TopologicalSpace X] (x : X) (s : Set X) :
    s ∈ 𝓝 x ↔ ∃ t ⊆ s, IsOpen t ∧ x ∈ t := mem_nhds_iff
abbrev NeighborhoodCriterion := @neighborhoodCriterion

theorem sequenceConvergenceCriterion {X : Type u} [TopologicalSpace X]
    (s : ℕ → X) (x : X) :
    Tendsto s atTop (𝓝 x) ↔ ∀ U ∈ 𝓝 x, ∃ N, ∀ n ≥ N, s n ∈ U := by
  simp only [Filter.tendsto_def, Filter.mem_atTop_sets, Set.mem_preimage]
abbrev SequenceConvergenceCriterion := @sequenceConvergenceCriterion

theorem closedImpliesSequentiallyClosed {X : Type u} [TopologicalSpace X]
    (s : Set X) (hs : IsClosed s) : IsSeqClosed s := hs.isSeqClosed
abbrev ClosedImpliesSequentiallyClosed := @closedImpliesSequentiallyClosed

theorem continuityCriteria {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) :
    (∀ x, ContinuousAt f x ↔ ∀ U ∈ 𝓝 (f x), f ⁻¹' U ∈ 𝓝 x) ∧
    (Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U)) :=
  ⟨fun _ => Filter.tendsto_def, continuous_def⟩
abbrev ContinuityCriteria := @continuityCriteria

theorem compactnessHomeomorphismInvariant {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (s : Set X) :
    IsCompact (e '' s) ↔ IsCompact s := e.isEmbedding.isCompact_iff.symm
abbrev CompactnessHomeomorphismInvariant := @compactnessHomeomorphismInvariant

theorem countableCompactnessCriterion {X : Type u} [TopologicalSpace X] [T1Space X]
    (A : Set X) : IsCountablyCompact A ↔
      ∀ B ⊆ A, B.Infinite → ∃ a ∈ A, AccPt a (𝓟 B) :=
  isCountablyCompact_iff_infinite_subset_has_accPt
abbrev CountableCompactnessCriterion := @countableCompactnessCriterion

theorem properImpliesLocallyCompact (X : Type u) [MetricSpace X] [ProperSpace X] :
    LocallyCompactSpace X := inferInstance
abbrev ProperImpliesLocallyCompact := @properImpliesLocallyCompact

theorem compactHausdorffClosed {X : Type u} [TopologicalSpace X] [T2Space X]
    (s : Set X) (hs : IsCompact s) : IsClosed s := hs.isClosed
abbrev CompactHausdorffClosed := @compactHausdorffClosed

theorem tietzeExtension {X : Type u} [TopologicalSpace X] [NormalSpace X]
    (s : Set X) (hs : IsClosed s) (f : C(s, ℝ)) :
    ∃ g : C(X, ℝ), ∀ x : s, g x = f x := by
  obtain ⟨g,hg⟩ := f.exists_extension hs.isClosedEmbedding_subtypeVal
  exact ⟨g,fun x => congrArg (fun h : C(s,ℝ) => h x) hg⟩
abbrev TietzeExtension := @tietzeExtension

theorem metricNormalAndTietze (X : Type u) [MetricSpace X] :
    NormalSpace X ∧ ∀ (s : Set X), IsClosed s → ∀ f : C(s,ℝ),
      ∃ g : C(X,ℝ), ∀ x : s, g x = f x :=
  ⟨inferInstance, fun s hs f => tietzeExtension s hs f⟩
abbrev MetricNormalAndTietze := @metricNormalAndTietze

theorem tychonoff {ι : Type u} (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] : CompactSpace (∀ i, X i) := inferInstance
abbrev Tychonoff := @tychonoff

theorem productTopologyBasis {ι : Type u} (X : ι → Type v)
    [∀ i, TopologicalSpace (X i)] :
    IsTopologicalBasis {S : Set (∀ i, X i) | ∃ (U : ∀ i, Set (X i)) (F : Finset ι),
      (∀ i ∈ F, IsOpen (U i)) ∧ S = (F : Set ι).pi U} :=
  isTopologicalBasis_pi (fun _ => isTopologicalBasis_opens)
abbrev ProductTopologyBasis := @productTopologyBasis

theorem connectednessCriterion (X : Type u) [TopologicalSpace X] :
    PreconnectedSpace X ↔ ∀ s : Set X, IsClopen s → s = ∅ ∨ s = univ :=
  preconnectedSpace_iff_clopen
abbrev ConnectednessCriterion := @connectednessCriterion

theorem realIntervalsConnected : ConnectedSpace ℝ ∧
    ∀ s : Set ℝ, OrdConnected s → IsPreconnected s :=
  ⟨inferInstance, fun _ hs => hs.isPreconnected⟩
abbrev RealIntervalsConnected := @realIntervalsConnected

theorem nontrivialDiscreteNotConnected (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] [Nontrivial X] : ¬ PreconnectedSpace X := by
  intro h
  letI := h
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have he := (isClopen_discrete ({x} : Set X)).eq_univ (singleton_nonempty x)
  exact hxy (Eq.symm (show y = x from by simpa using (he ▸ mem_univ y : y ∈ ({x} : Set X))))
abbrev NontrivialDiscreteNotConnected := @nontrivialDiscreteNotConnected
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3
