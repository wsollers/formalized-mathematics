import OSearcoid.MetricSpaces.Chapter11.Criteria
import OSearcoid.MetricSpaces.Chapter03.Closure
import OSearcoid.MetricSpaces.Chapter06.Subspaces
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Filter Metric Chapter02 Chapter03 Chapter06
open scoped Topology

variable {X : Type*} [MetricSpace X] {C D : Set X}

def definition_11_5_1 (C : Set X) :=
  IsPreconnected C ∧ ∀ D : Set X, IsPreconnected D → C ⊆ D → D ⊆ C
abbrev Component {X : Type*} [MetricSpace X] := @definition_11_5_1 X _

theorem example_11_5_2 (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ∀ C : Set X, Component C ↔ C = univ := by
  rw [preconnectedSpace_iff_univ]
  constructor
  · intro connected C
    exact ⟨fun component => univ_subset_iff.mp (component.2 _ connected (subset_univ _)),
      fun equal => equal.symm ▸ (show Component (univ : Set X) from
        ⟨connected, fun _ _ _ => subset_univ _⟩)⟩
  intro only
  exact ((only univ).mpr rfl).1
abbrev ConnectedExactlyWhenTheWholeSpaceIsItsUniqueComponent := example_11_5_2

theorem p213_l30 (x : X) : Component (connectedComponent x) :=
  ⟨isPreconnected_connectedComponent, fun _ connected contains =>
    connected.subset_connectedComponent (contains mem_connectedComponent)⟩
abbrev UnionOfConnectedSetsThroughAPointIsMaximal := @p213_l30

theorem componentAt {x : X} (component : Component C) (member : x ∈ C) :
    C = connectedComponent x := by
  have inside := component.1.subset_connectedComponent member
  exact Subset.antisymm inside (component.2 _ isPreconnected_connectedComponent inside)

theorem componentNonempty [Nonempty X] (component : Component C) : C.Nonempty := by
  by_contra empty
  let x := Classical.arbitrary X
  have inside : C ⊆ {x} := fun _ member => (empty ⟨_, member⟩).elim
  exact empty ⟨x, component.2 _ isPreconnected_singleton inside rfl⟩

theorem theorem_11_5_3_i (first : Component C) (second : Component D) (distinct : C ≠ D) :
    Disjoint C D := by
  apply disjoint_left.mpr
  intro x left right
  exact distinct ((componentAt first left).trans (componentAt second right).symm)
abbrev DifferentComponentsAreDisjoint := @theorem_11_5_3_i

theorem theorem_11_5_3_ii (component : Component C) : IsClosed C :=
  isClosed_of_closure_subset (component.2 _ component.1.closure subset_closure)
abbrev EveryComponentIsClosed := @theorem_11_5_3_ii

theorem theorem_11_5_3_iii (X : Type*) [MetricSpace X] :
    ⋃₀ {C : Set X | Component C} = univ :=
  eq_univ_of_forall fun x => mem_sUnion.mpr ⟨_, p213_l30 x, mem_connectedComponent⟩
abbrev ComponentsCoverTheWholeSpace := theorem_11_5_3_iii

theorem p213_l13 [DiscreteTopology X] (x : X) :
    IsClopen ({x} : Set X) ∧ Component ({x} : Set X) :=
  ⟨isClopen_discrete _, isPreconnected_singleton,
    fun _ connected contains _ member => connected.subsingleton member (contains rfl)⟩
abbrev DiscreteSingletonsAreClopenComponents := @p213_l13

theorem p213_l15_counterexample : DiscreteTopology Empty ∧ (∅ : Set Empty).Countable ∧
    Component (∅ : Set Empty) ∧
    ¬∃ x : Empty, (∅ : Set Empty) = {x} := by
  exact ⟨inferInstance, countable_empty,
    ⟨isPreconnected_empty, fun _ _ _ x => nomatch x⟩, fun ⟨x, _⟩ => nomatch x⟩
abbrev EmptyCarrierHasAnEmptyMaximalConnectedSubset := p213_l15_counterexample

-- `[Nonempty X]` added because of Errata OSearcoid-032.
theorem p213_l15_inhabited [DiscreteTopology X] [Nonempty X] :
    Component C ↔ ∃ x, C = {x} := by
  constructor
  · intro component
    obtain ⟨x, member⟩ := componentNonempty component
    exact ⟨x, Subset.antisymm (fun _ point => component.1.subsingleton point member)
      (singleton_subset_iff.mpr member)⟩
  rintro ⟨x, rfl⟩
  exact (p213_l13 x).2
abbrev InhabitedDiscreteSpacesHaveExactlyTheSingletonComponents := @p213_l15_inhabited

theorem p213_l16 [DiscreteTopology X] :
    Function.Bijective (fun x : X =>
      (⟨{x}, (p213_l13 x).2, x, rfl⟩ : {C : Set X // Component C ∧ ∃ y, C = {y}})) := by
  constructor
  · intro x y equal
    exact singleton_injective (congrArg Subtype.val equal)
  rintro ⟨C, _, x, rfl⟩
  exact ⟨x, rfl⟩
abbrev DiscreteCarriersRealizeEveryCardinalityOfSingletonComponents := @p213_l16

-- `[Nonempty X]` added because of Errata OSearcoid-032.
theorem p213_l17_inhabited [Nonempty X] (component : Component C) (small : C.Countable) :
    ∃ x, C = {x} := by
  obtain ⟨x, member⟩ := componentNonempty component
  exact ⟨x, Subset.antisymm (fun _ point => (question_11_2_4 small).mp component.1 point member)
    (singleton_subset_iff.mpr member)⟩
abbrev CountableComponentsInInhabitedSpacesAreSingletons := @p213_l17_inhabited

theorem p305_l65 (component : Component C) :
    Cᶜ = ⋃ D ∈ {D : Set X | Component D} \ {C}, D := by
  ext x
  simp only [mem_iUnion, Set.mem_sdiff, mem_setOf_eq, mem_singleton_iff, mem_compl_iff]
  constructor
  · intro outside
    exact ⟨_, ⟨p213_l30 x, fun equal => outside (equal ▸ mem_connectedComponent)⟩,
      mem_connectedComponent⟩
  rintro ⟨D, ⟨other, distinct⟩, member⟩
  exact disjoint_left.mp (theorem_11_5_3_i other component distinct) member
abbrev ComplementOfAComponentIsTheUnionOfTheOthers := @p305_l65

theorem p305_l65_closed (finite : {D : Set X | Component D}.Finite) (C : Set X) :
    IsClosed (⋃ D ∈ {D : Set X | Component D} \ {C}, D) :=
  finite.sdiff.isClosed_biUnion fun _ member => theorem_11_5_3_ii member.1
abbrev FiniteUnionOfRemainingComponentsIsClosed := @p305_l65_closed

theorem exercise_11_4_closed (_finite : {D : Set X | Component D}.Finite)
    (component : Component C) : IsClosed C :=
  theorem_11_5_3_ii component
abbrev ComponentsOfFiniteComponentPartitionsAreClosed := @exercise_11_4_closed

theorem exercise_11_4_open (finite : {D : Set X | Component D}.Finite) (component : Component C) :
    IsOpen C := by
  apply isClosed_compl_iff.mp
  rw [p305_l65 component]
  exact p305_l65_closed finite C
abbrev ComponentsOfFiniteComponentPartitionsAreOpen := @exercise_11_4_open

theorem p214_l11 {A B C : Set X} (first : Component A) (second : Component B)
    (third : Component C) (differentB : A ≠ B) (differentC : A ≠ C)
    (cover : A ∪ (B ∪ C) = univ) : A = (B ∪ C)ᶜ ∧ IsOpen A := by
  have equal : A = (B ∪ C)ᶜ := by
    ext x
    constructor
    · intro member
      rintro (inB | inC)
      · exact disjoint_left.mp (theorem_11_5_3_i first second differentB) member inB
      exact disjoint_left.mp (theorem_11_5_3_i first third differentC) member inC
    intro outside
    have covered : x ∈ A ∪ (B ∪ C) := by rw [cover]; exact trivial
    exact covered.resolve_right outside
  exact ⟨equal, by rw [equal]; exact ((theorem_11_5_3_ii second).union
    (theorem_11_5_3_ii third)).isOpen_compl⟩
abbrev EachOfThreeComponentsIsOpenByTakingTheComplementOfTheOtherTwo := @p214_l11

abbrev teeth := insert (0 : ℝ) reciprocals
abbrev limitTooth : teeth := ⟨0, mem_insert _ _⟩

theorem p214_l09 {U : Set ℝ} (opened : IsOpen U) (containsZero : 0 ∈ U) :
    ∃ n, reciprocal n ∈ U :=
  (example_6_1_7.eventually (opened.mem_nhds containsZero)).exists
abbrev EveryOpenNeighborhoodOfZeroContainsAReciprocal := @p214_l09

theorem question_11_5_4 : Component ({limitTooth} : Set teeth) ∧
    IsClosed ({limitTooth} : Set teeth) ∧ ¬ IsOpen ({limitTooth} : Set teeth) := by
  have countable : teeth.Countable := (countable_range reciprocal).insert 0
  letI := countable.to_subtype
  refine ⟨⟨isPreconnected_singleton, fun S connected contains _ member =>
    (question_11_2_4 (to_countable S)).mp connected member (contains rfl)⟩,
    isClosed_singleton, fun opened => ?_⟩
  obtain ⟨U, ambient, trace⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp opened
  have contains : limitTooth ∈ Subtype.val ⁻¹' U := by rw [trace]; exact rfl
  obtain ⟨n, near⟩ := p214_l09 ambient contains
  let term : teeth := ⟨reciprocal n, Or.inr ⟨n, rfl⟩⟩
  have member : term ∈ Subtype.val ⁻¹' U := near
  rw [trace] at member
  exact (reciprocalBounds n).1.ne' (congrArg Subtype.val (show term = limitTooth from member))
abbrev ReciprocalLimitComponentIsClosedButNotOpen := question_11_5_4

def definition_11_6_1 (X : Type*) [MetricSpace X] :=
  ∀ C : Set X, Component C → ∃ x, C = {x}
abbrev AllComponentsAreSingletons (X : Type*) [MetricSpace X] := definition_11_6_1 X

theorem allSingletonsIff (X : Type*) [MetricSpace X] :
    AllComponentsAreSingletons X ↔ Nonempty X ∧ TotallyDisconnectedSpace X := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  constructor
  · intro single
    constructor
    · by_contra empty
      have component : Component (∅ : Set X) :=
        ⟨isPreconnected_empty, fun _ _ _ x => (empty ⟨x⟩).elim⟩
      obtain ⟨x, _⟩ := single _ component
      exact empty ⟨x⟩
    intro x
    obtain ⟨y, equal⟩ := single _ (p213_l30 x)
    have same : x ∈ ({y} : Set X) := equal ▸ mem_connectedComponent
    exact equal.trans (congrArg (fun z : X => ({z} : Set X)) (show x = y from same).symm)
  rintro ⟨inhabited, single⟩ C component
  obtain ⟨x, member⟩ := componentNonempty component
  exact ⟨x, (componentAt component member).trans (single x)⟩

-- `[Nonempty X]` added because of Errata OSearcoid-032.
theorem example_11_6_2_discrete_inhabited [Nonempty X] [DiscreteTopology X] :
    AllComponentsAreSingletons X := fun _ component => p213_l15_inhabited.mp component
abbrev InhabitedDiscreteSpacesAreTotallyDisconnected := @example_11_6_2_discrete_inhabited

theorem p214_l25 (U : Set ℚ) : IsOpen U ↔ ∃ V : Set ℝ, IsOpen V ∧
    ((↑) : ℚ → ℝ) ⁻¹' V = U := Rat.isEmbedding_coe_real.isInducing.isOpen_iff
abbrev RationalOpensAreRealOpenTraces := p214_l25

theorem p214_l25_singleton (q : ℚ) : ¬ IsOpen ({q} : Set ℚ) := not_isOpen_singleton q
abbrev NoRationalSingletonIsOpen := p214_l25_singleton

theorem p214_l28 {S : Set ℝ} (interval : S.OrdConnected) (rational : S ⊆ range ((↑) : ℚ → ℝ)) :
    S.Subsingleton :=
  (question_11_2_4 ((countable_range _).mono rational)).mp
    (isPreconnected_iff_ordConnected.mpr interval)
abbrev AnIntervalOfRationalsHasAtMostOnePoint := @p214_l28

theorem example_11_6_2 : AllComponentsAreSingletons ℚ ∧ ¬ DiscreteTopology ℚ := by
  refine ⟨fun C component => p213_l17_inhabited component (to_countable C), fun discrete => ?_⟩
  exact p214_l25_singleton 0 (isOpen_discrete _)
abbrev RationalsAreTotallyDisconnectedButNotDiscrete := example_11_6_2

theorem p214_l31 {a b : ℝ} (ordered : a < b) : ∃ t ∈ Ioo a b, t ∉ cantorSet := by
  apply not_subset.mp
  intro inside
  obtain ⟨t, between⟩ := exists_between ordered
  have impossible := interior_maximal inside isOpen_Ioo (show t ∈ Ioo a b from between)
  rw [example_3_6_6.2] at impossible
  exact impossible
abbrev EveryNondegenerateRealIntervalHasAPointOutsideCantor := @p214_l31

theorem example_11_6_3 : AllComponentsAreSingletons cantorSet := by
  have inhabited : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  refine (allSingletonsIff _).mpr ⟨inhabited, ⟨fun S _ connected a ha b hb => ?_⟩⟩
  have interval := (connected.image Subtype.val continuous_subtype_val.continuousOn).ordConnected
  have reverse (x y : cantorSet) (hx : x ∈ S) (hy : y ∈ S) : y.val ≤ x.val := by
    by_contra! lt
    obtain ⟨t, between, outside⟩ := p214_l31 lt
    obtain ⟨z, _, rfl⟩ := interval.out (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (show t ∈ Icc x.val y.val from ⟨between.1.le, between.2.le⟩)
    exact outside z.property
  exact Subtype.ext (le_antisymm (reverse b a hb ha) (reverse a b ha hb))
abbrev CantorSetIsTotallyDisconnected := example_11_6_3

theorem exercise_11_7_connected (X : Type*) [MetricSpace X] [Unique X] :
    PreconnectedSpace X :=
  preconnectedSpace_iff_univ.mpr (Set.Subsingleton.isPreconnected
    (fun _ _ _ _ => Subsingleton.elim _ _))
abbrev OnePointSpacesAreConnected := exercise_11_7_connected

theorem exercise_11_7_totally_disconnected (X : Type*) [MetricSpace X] [Unique X] :
    AllComponentsAreSingletons X := example_11_6_2_discrete_inhabited
abbrev OnePointSpacesAreTotallyDisconnected := exercise_11_7_totally_disconnected

end OSearcoid.MetricSpaces.Chapter11
