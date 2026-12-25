import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.MetricSpace.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Filter Function Topology TopologicalSpace SeparationQuotient
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem theorem_6_7_5_a (quotient : IsQuotientMap f) :
    T1Space Y ↔ ∀ y, IsClosed (f ⁻¹' {y}) := by
  exact ⟨fun _ y => isClosed_singleton.preimage quotient.continuous,
    fun closed => ⟨fun y => (problem_6_5_4 quotient _).mpr (closed y)⟩⟩
abbrev ClosedFibersCharacterizeClosedPoints := @theorem_6_7_5_a
theorem theorem_6_7_5_b (quotient : IsQuotientMap f) (dense : ∀ y, Dense (f ⁻¹' {y})) :
    IndiscreteTopology Y := by
  constructor
  apply top_unique
  intro U opened
  apply (isOpen_top_iff _).mpr
  rcases U.eq_empty_or_nonempty with empty | ⟨y,member⟩
  · exact .inl empty
  right
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,rfl⟩ := quotient.surjective y
  obtain ⟨w,inside,same⟩ := (dense z).inter_open_nonempty _ (opened.preimage quotient.continuous)
    ⟨x,member⟩
  exact (show f w = z from same) ▸ (show f w ∈ U from inside)
abbrev DenseFibersGiveIndiscreteQuotient := @theorem_6_7_5_b
theorem p136_l34 : ¬ @T1Space Bool ⊤ ∧
    @IsQuotientMap Bool Unit ⊤ inferInstance (fun _ => ()) ∧ T1Space Unit := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨fun _ => Chapter04.example_4_1_1 Bool inferInstance,?_,inferInstance⟩
  exact problem_6_5_10 continuous_const (g := fun _ => true) continuous_const
    (fun _ => Subsingleton.elim _ _)
abbrev QuotientTOneWithoutSourceTOne := p136_l34

theorem example_6_7_4_a [R0Space X] (x y : X) :
    mk x = mk y ↔ x ∈ closure {y} := by
  rw [mk_eq_mk,← specializes_iff_mem_closure,specializes_iff_inseparable]
  exact ⟨Inseparable.symm,Inseparable.symm⟩
abbrev SymmetricClassBySingletonClosure := @example_6_7_4_a
theorem example_6_7_4_b [R0Space X] : T1Space (SeparationQuotient X) := t1Space_iff.mpr inferInstance
abbrev SymmetricClassSpaceTOne := @example_6_7_4_b
theorem example_6_7_5_a {M : Type*} [PseudoMetricSpace M] (x y : M) :
    mk x = mk y ↔ dist x y = 0 := mk_eq_mk.trans Metric.inseparable_iff
abbrev ZeroDistanceClasses := @example_6_7_5_a
theorem example_6_7_5_b {M : Type*} [PseudoMetricSpace M] {x y a b : M}
    (first : dist x a = 0) (second : dist y b = 0) : dist x y = dist a b := by
  rw [← dist_mk,← dist_mk a b,(example_6_7_5_a x a).mpr first,(example_6_7_5_a y b).mpr second]
abbrev DistanceIndependentOfRepresentatives := @example_6_7_5_b
theorem example_6_7_5_c (M : Type*) [PseudoMetricSpace M] :
    MetrizableSpace (SeparationQuotient M) ∧
    (∀ x y : M, dist (mk x) (mk y) = dist x y) ∧ IsQuotientMap (mk : M → SeparationQuotient M) :=
  ⟨inferInstance,dist_mk,isQuotientMap_mk⟩
abbrev MetricIdentificationTopology := example_6_7_5_c
theorem problem_6_7_108_a (X : Type*) [TopologicalSpace X] :
    IsOpenMap (mk : X → SeparationQuotient X) := isOpenMap_mk
abbrev SeparationProjectionOpen := problem_6_7_108_a
theorem problem_6_7_108_b (X : Type*) [TopologicalSpace X] :
    IsClosedMap (mk : X → SeparationQuotient X) := isClosedMap_mk
abbrev SeparationProjectionClosed := problem_6_7_108_b
theorem problem_6_7_109_a [RegularSpace X] : T3Space (SeparationQuotient X) := inferInstance
abbrev RegularClassSpaceTThree := @problem_6_7_109_a
theorem problem_6_7_109_b [R0Space X] [NormalSpace X] : T4Space (SeparationQuotient X) := by
  haveI := example_6_7_4_b (X := X)
  infer_instance
abbrev NormalSymmetricClassSpaceTFour := @problem_6_7_109_b
theorem problem_6_7_110_a [T3Space (SeparationQuotient X)] : RegularSpace X :=
  isInducing_mk.regularSpace
abbrev RegularityFromClassSpace := @problem_6_7_110_a
theorem problem_6_7_110_b [T4Space (SeparationQuotient X)] : NormalSpace X := by
  constructor
  intro A B left right apart
  have separate : Disjoint (mk '' A) (mk '' B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,first,rfl⟩ second
    have member : x ∈ mk ⁻¹' (mk '' B) := second
    rw [preimage_image_mk_closed right] at member
    exact Set.disjoint_left.mp apart first member
  obtain ⟨U,V,openU,openV,coverA,coverB,away⟩ :=
    normal_separation (isClosedMap_mk A left) (isClosedMap_mk B right) separate
  exact ⟨_,_,openU.preimage continuous_mk,openV.preimage continuous_mk,
    image_subset_iff.mp coverA,image_subset_iff.mp coverB,away.preimage mk⟩
abbrev NormalityFromClassSpace := @problem_6_7_110_b
abbrev problem_6_7_111_def (X : Type*) [TopologicalSpace X] := DiscreteTopology (SeparationQuotient X)
abbrev Semidiscrete := problem_6_7_111_def
theorem problem_6_7_111_a [R0Space X] : Semidiscrete X ↔ ∀ x : X, IsOpen (closure {x}) := by
  have same (x : X) : SeparationQuotient.mk ⁻¹' {SeparationQuotient.mk x} = closure {x} := by
    ext y
    exact example_6_7_4_a y x
  change DiscreteTopology (SeparationQuotient X) ↔ _
  rw [discreteTopology_iff_isOpen_singleton]
  constructor
  · intro discrete x
    rw [← same x]
    exact (discrete _).preimage continuous_mk
  intro opened y
  obtain ⟨x,rfl⟩ := surjective_mk y
  apply isQuotientMap_mk.isCoinducing.isOpen_preimage.mp
  rw [same x]
  exact opened x
abbrev SemidiscreteSingletonCriterion := @problem_6_7_111_a
theorem problem_6_7_111_b [R0Space X] (discrete : Semidiscrete X) (S : Set X) :
    IsOpen (closure S) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x member
  exact ⟨_,closure_minimal (singleton_subset_iff.mpr member) isClosed_closure,
    problem_6_7_111_a.mp discrete x,subset_closure rfl⟩
abbrev SemidiscreteClosuresOpen := @problem_6_7_111_b
theorem problem_6_7_111_c [Finite X] [R0Space X] : Semidiscrete X := by
  haveI := example_6_7_4_b (X := X)
  haveI : Finite (SeparationQuotient X) := Finite.of_surjective _ surjective_mk
  exact inferInstanceAs (DiscreteTopology (SeparationQuotient X))
abbrev FiniteSymmetricSemidiscrete := @problem_6_7_111_c

theorem localCompactImage (regular : Continuous f) (opened : IsOpenMap f) (onto : Surjective f)
    [LocallyCompactSpace X] : LocallyCompactSpace Y := by
  constructor
  intro y U near
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨K,neighbor,inside,compact⟩ := local_compact_nhds (regular.continuousAt near)
  exact ⟨f '' K,opened.image_mem_nhds neighbor,image_subset_iff.mpr inside,compact.image regular⟩
theorem problem_6_7_123 [Countable X] [LocallyCompactSpace X] [RegularSpace X] :
    SecondCountableTopology X := by
  haveI : Countable (SeparationQuotient X) := surjective_mk.countable
  haveI : LocallyCompactSpace (SeparationQuotient X) :=
    localCompactImage continuous_mk isOpenMap_mk surjective_mk
  haveI := Chapter05.problem_5_4_202 (X := SeparationQuotient X)
  exact isInducing_mk.secondCountableTopology
abbrev CountableLocallyCompactRegularSecondCountable := @problem_6_7_123
theorem problem_6_5_105_b : ¬ DiscreteTopology (ConnectedComponents ℚ) := by
  intro discrete
  have opened := ConnectedComponents.discreteTopology_iff.mp discrete 0
  rw [connectedComponent_eq_singleton] at opened
  exact not_isOpen_singleton (0:ℚ) opened
abbrev ComponentsNotAlwaysDiscrete := problem_6_5_105_b
theorem problem_6_5_109_a : @LocallyConnectedSpace ℚ ⊥ ∧
    Continuous[⊥,inferInstance] (@id ℚ) ∧ Surjective (@id ℚ) ∧ ¬ LocallyConnectedSpace ℚ := by
  refine ⟨?_,continuous_bot,surjective_id,fun _ => problem_6_5_105_b inferInstance⟩
  letI : TopologicalSpace ℚ := ⊥
  haveI : DiscreteTopology ℚ := ⟨rfl⟩
  infer_instance
abbrev LocalConnectednessLostBySurjection := problem_6_5_109_a

end Wilansky.TopologyForAnalysis.Chapter06
