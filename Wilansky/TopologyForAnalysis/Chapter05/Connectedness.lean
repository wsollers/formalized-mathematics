import Wilansky.TopologyForAnalysis.Chapter05.Invariants
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A B : Set X}

def p088_l59 (X : Type*) [TopologicalSpace X] :=
  ∃ U : Set X, IsClopen U ∧ U ≠ ∅ ∧ U ≠ univ
abbrev Disconnected := p088_l59

theorem p088_l60 (both : IsClopen A) (inhabited : A ≠ ∅) (proper : A ≠ univ) :
    IsClopen Aᶜ ∧ Aᶜ ≠ ∅ ∧ Aᶜ ≠ univ :=
  ⟨both.compl,mt compl_eq_empty_iff.mp proper,mt compl_eq_univ_iff.mp inhabited⟩
abbrev ComplementOfClopenPiece := @p088_l60

theorem p088_l62 : ¬ Disconnected X ↔ PreconnectedSpace X := by
  rw [preconnectedSpace_iff_clopen]
  simp [Disconnected,p088_l59,or_iff_not_imp_left]
abbrev EmptyAllowedConnectedness := @p088_l62

theorem p088_l63 : IsPreconnected (∅ : Set X) := isPreconnected_empty
abbrev EmptySetConnected := @p088_l63

theorem p089_l19 : IsPreconnected A ↔ PreconnectedSpace A :=
  isPreconnected_iff_preconnectedSpace
abbrev ConnectedSubsetCriterion := @p089_l19

def p089_l21 (x : X) := ¬ IsPreconnected ({x}ᶜ : Set X)
abbrev RemovalDisconnects := @p089_l21

theorem example_5_2_3 (S : Set ℝ) : IsPreconnected S ↔ OrdConnected S :=
  isPreconnected_iff_ordConnected
abbrev ConnectedRealSetsAreIntervals := example_5_2_3

theorem example_5_2_1 : ¬ IsPreconnected (Ioo (0 : ℝ) 1 ∪ Ioo 2 3) := by
  intro connected
  have middle := connected.ordConnected.out
    (show (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 ∪ Ioo 2 3 by left; norm_num)
    (show (5:ℝ)/2 ∈ Ioo (0:ℝ) 1 ∪ Ioo 2 3 by right; norm_num)
    (show (1:ℝ) ∈ Icc ((1:ℝ)/2) (5/2) by norm_num)
  norm_num at middle
abbrev TwoOpenIntervalsDisconnected := example_5_2_1

theorem example_5_2_2 : PreconnectedSpace ℝ := inferInstance
abbrev RealLineConnected := example_5_2_2

theorem p089_l09 {F : Set ℝ} (closed : IsClosed F) (proper : F ≠ univ)
    (inhabited : F.Nonempty) : ¬ IsOpen F :=
  fun opened => proper (IsClopen.eq_univ ⟨closed,opened⟩ inhabited)
abbrev ProperClosedRealSetNotOpen := @p089_l09

theorem p089_l30 [DiscreteTopology X] [DiscreteTopology Y] (first : X ≃ Bool)
    (second : Y ≃ Bool) : Homeomorphic X Y :=
  ⟨Homeomorph.ofDiscrete (first.trans second.symm)⟩
abbrev TwoPointDiscreteModel := @p089_l30

theorem lemma_5_2_1 : PreconnectedSpace X ↔
    ∀ map : X → Bool, Continuous map → ∀ x y, map x = map y :=
  ⟨fun connected _ regular _ _ => connected.constant regular,
    preconnectedSpace_of_forall_constant⟩
abbrev BinaryTestForConnectedness := @lemma_5_2_1

theorem p089_l41 : ∃ S T : Set ℝ, IsPreconnected S ∧ IsPreconnected T ∧
    ¬ IsPreconnected (S ∪ T) :=
  ⟨_,_,isPreconnected_Ioo,isPreconnected_Ioo,example_5_2_1⟩
abbrev UnionCanDisconnect := p089_l41

theorem theorem_5_2_1_i {family : Set (Set X)}
    (each : ∀ U ∈ family, IsPreconnected U)
    (overlap : ∀ U ∈ family, ∀ V ∈ family, U ≠ V → (U ∩ V).Nonempty) :
    IsPreconnected (⋃₀ family) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨U,left,first⟩ y ⟨V,right,second⟩
  by_cases equal : U = V
  · subst V; exact ⟨U,subset_sUnion_of_mem left,first,second,each _ left⟩
  exact ⟨U ∪ V,union_subset (subset_sUnion_of_mem left) (subset_sUnion_of_mem right),
    .inl first,.inr second,(each _ left).union' (overlap _ left _ right equal) (each _ right)⟩
abbrev PairwiseMeetingUnion := @theorem_5_2_1_i

theorem theorem_5_2_1_ii {family : Set (Set X)}
    (each : ∀ U ∈ family, IsPreconnected U) (center : A ∈ family)
    (overlap : ∀ U ∈ family, U ≠ A → (U ∩ A).Nonempty) :
    IsPreconnected (⋃₀ family) := by
  apply isPreconnected_of_forall_pair
  rintro x ⟨U,left,first⟩ y ⟨V,right,second⟩
  have meet {S : Set X} {point : X} (belongs : S ∈ family) (inside : point ∈ S) :
      (S ∩ A).Nonempty := by
    by_cases equal : S = A
    · subst S; exact ⟨point,inside,inside⟩
    exact overlap _ belongs equal
  refine ⟨U ∪ A ∪ V,union_subset (union_subset (subset_sUnion_of_mem left)
    (subset_sUnion_of_mem center)) (subset_sUnion_of_mem right),.inl (.inl first),.inr second,
    ((each _ left).union' (meet left first) (each _ center)).union' ?_ (each _ right)⟩
  obtain ⟨z,member,shared⟩ := meet right second
  exact ⟨z,.inr shared,member⟩
abbrev UnionMeetingOneMember := @theorem_5_2_1_ii

theorem example_5_2_4 (n : ℕ) : PreconnectedSpace (EuclideanSpace ℝ (Fin n)) :=
  inferInstance
abbrev EuclideanSpaceConnected := example_5_2_4

def p090_l10 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  ∃ map : X → Y, Continuous map ∧ Function.Surjective map
abbrev ContinuousImage := p090_l10

theorem theorem_5_2_2 [PreconnectedSpace X] (image : ContinuousImage X Y) :
    PreconnectedSpace Y := by
  obtain ⟨map,regular,onto⟩ := image
  exact onto.denseRange.preconnectedSpace regular
abbrev ContinuousImageConnected := @theorem_5_2_2

theorem p090_l19 (connected : IsPreconnected A) (map : A → Y) (regular : Continuous map) :
    IsPreconnected (range map) := by
  letI := isPreconnected_iff_preconnectedSpace.1 connected
  exact isPreconnected_range regular
abbrev SubspaceMapNeedsNoExtension := @p090_l19

theorem corollary_5_2_1 {Z : Type*} {fine coarse : TopologicalSpace Z} (weaker : fine ≤ coarse)
    (connected : @PreconnectedSpace Z fine) : @PreconnectedSpace Z coarse :=
  @theorem_5_2_2 Z Z fine coarse connected
    ⟨id,continuous_iff_le_induced.2 (by rwa [TopologicalSpace.induced_id]),Function.surjective_id⟩
abbrev WeakenTopologyPreservesConnectedness := @corollary_5_2_1

theorem example_5_2_5 {a b : ℝ} (ordered : a ≤ b) {map : ℝ → ℝ}
    (regular : ContinuousOn map (Icc a b)) (positive : 0 < map a) (negative : map b < 0) :
    ∃ x ∈ Icc a b, map x = 0 :=
  intermediate_value_Icc' ordered regular ⟨negative.le,positive.le⟩
abbrev OppositeSignsGiveRoot := @example_5_2_5

theorem p090_l41 {a b value : ℝ} (ordered : a ≤ b) {map : ℝ → ℝ}
    (regular : ContinuousOn map (Icc a b)) (between : value ∈ uIcc (map a) (map b)) :
    ∃ x ∈ Icc a b, map x = value := by
  rw [← uIcc_of_le ordered] at regular ⊢
  exact intermediate_value_uIcc regular between
abbrev EveryIntermediateValueAttained := @p090_l41

theorem p090_l52 {property : Set X → Prop} (stable : ∀ S, property S → property (closure S))
    (holds : property A) (maximal : ∀ S, A ⊆ S → property S → S ⊆ A) : IsClosed A :=
  closure_eq_iff_isClosed.1 (Subset.antisymm (maximal _ subset_closure (stable _ holds)) subset_closure)
abbrev MaximalClosureStableSetsClosed := @p090_l52

theorem theorem_5_2_3 (connected : IsPreconnected A) : IsPreconnected (closure A) :=
  connected.closure
abbrev ClosurePreservesConnectedness := @theorem_5_2_3

abbrev p091_l11 (x : X) := connectedComponent x
abbrev Component := @p091_l11
theorem p091_l14 (x : X) : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
abbrev ComponentsConnected := @p091_l14
theorem p091_l15 (x : X) (member : x ∈ A) (connected : IsPreconnected A) :
    A ⊆ connectedComponent x := connected.subset_connectedComponent member
abbrev ComponentMaximality := @p091_l15
theorem p091_l16 (x y : X) : connectedComponent x = connectedComponent y ∨
    Disjoint (connectedComponent x) (connectedComponent y) :=
  or_iff_not_imp_left.2 connectedComponent_disjoint
abbrev ComponentsEqualOrDisjoint := @p091_l16
theorem theorem_5_2_4 (x : X) : IsClosed (connectedComponent x) := isClosed_connectedComponent
abbrev ComponentsClosed := @theorem_5_2_4

def p091_l38 (property : Set X → Prop) (x : X) :=
  ∀ U ∈ 𝓝 x, ∃ V, x ∈ V ∧ V ⊆ U ∧ property V
abbrev ArbitrarilySmallSets := @p091_l38
def p091_l40 (property : Set X → Prop) :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, property V ∧ V ⊆ U
abbrev LocalProperty := @p091_l40

theorem p091_l43 : LocallyConnectedSpace X ↔ LocalProperty (X := X) IsPreconnected :=
  locallyConnectedSpace_iff_connected_subsets
abbrev LocalConnectednessCriterion := @p091_l43
theorem p091_l45 [DiscreteTopology X] : LocallyConnectedSpace X :=
  locallyConnectedSpace_iff_connected_subsets.2 fun x _ near =>
    ⟨{x},(isOpen_discrete _).mem_nhds rfl,isPreconnected_singleton,
      singleton_subset_iff.2 (mem_of_mem_nhds near)⟩
abbrev DiscreteLocallyConnected := @p091_l45

theorem p091_l53 (someNeighborhood : ∀ x : X, ∃ V ∈ 𝓝 x, IsPreconnected V)
    (x : X) : IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent,isOpen_iff_mem_nhds.2 ?_⟩
  intro y member
  obtain ⟨V,near,connected⟩ := someNeighborhood y
  rw [connectedComponent_eq member]
  exact mem_of_superset near (connected.subset_connectedComponent (mem_of_mem_nhds near))
abbrev OneConnectedNeighborhoodSuffices := @p091_l53

theorem theorem_5_2_5 [LocallyConnectedSpace X] (x : X) : IsClopen (connectedComponent x) :=
  isClopen_connectedComponent
abbrev LocalConnectednessGivesClopenComponents := @theorem_5_2_5
theorem p092_l12 [LocallyConnectedSpace X] (opened : IsOpen A) : LocallyConnectedSpace A :=
  opened.locallyConnectedSpace
abbrev OpenSubspacesLocallyConnected := @p092_l12
theorem p092_l16 [LocallyConnectedSpace X] (x : X) (near : A ∈ 𝓝 x) :
    ∃ V, V ⊆ A ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x A near
abbrev ShrinkToOpenConnectedNeighborhood := @p092_l16

end Wilansky.TopologyForAnalysis.Chapter05
