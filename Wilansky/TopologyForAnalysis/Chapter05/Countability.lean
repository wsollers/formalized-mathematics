import Wilansky.TopologyForAnalysis.Chapter05.ProgressionSpace
import Wilansky.TopologyForAnalysis.Chapter05.SmallSpaces
import Wilansky.TopologyForAnalysis.Chapter03.Density
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter04.ZeroSets
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Discrete

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter04
universe u
variable {X : Type u} [topology : TopologicalSpace X]

abbrev p095_l42 (X : Type*) [TopologicalSpace X] := SeparableSpace X
abbrev Separable := p095_l42
theorem p095_l43 : SeparableSpace ℝ := inferInstance
abbrev SeparableRealLine := p095_l43
theorem p095_l44 [Uncountable X] [DiscreteTopology X] : ¬ SeparableSpace X :=
  fun separable => not_countable (separableSpace_iff_countable.1 separable)
abbrev UncountableDiscreteNotSeparable := @p095_l44
theorem p095_l46 : SecondCountableTopology X ↔
    ∃ B : Set (Set X), B.Countable ∧ IsTopologicalBasis B := by
  constructor
  · intro countable
    exact ⟨_,countable_countableBasis X,isBasis_countableBasis X⟩
  · rintro ⟨_,small,basis⟩
    exact basis.secondCountableTopology small
abbrev CountableBasisCriterion := @p095_l46
theorem p095_l47 : SecondCountableTopology ℝ := inferInstance
abbrev SecondCountableRealLine := p095_l47
theorem p095_l48 [Uncountable X] [DiscreteTopology X] :
    FirstCountableTopology X ∧ ¬ SecondCountableTopology X :=
  ⟨inferInstance,fun _ => p095_l44 (X := X) inferInstance⟩
abbrev UncountableDiscreteFirstNotSecond := @p095_l48
theorem p095_l50 [SecondCountableTopology X] : FirstCountableTopology X := inferInstance
abbrev CountableBasisGivesCountableLocalBases := @p095_l50
theorem p095_l51 [SecondCountableTopology X] : SeparableSpace X := inferInstance
abbrev CountableBasisGivesSeparable := @p095_l51

theorem theorem_5_3_1 (M : Type*) [PseudoMetricSpace M] :
    SeparableSpace M ↔ SecondCountableTopology M :=
  ⟨fun _ => UniformSpace.secondCountable_of_separable M,fun _ => inferInstance⟩
abbrev SemimetricSeparableIffSecondCountable := theorem_5_3_1
theorem theorem_5_3_2 [SecondCountableTopology X] {ι : Type*} (U : ι → Set X)
    (opened : ∀ i, IsOpen (U i)) (cover : univ ⊆ ⋃ i, U i) :
    ∃ J : Set ι, J.Countable ∧ univ ⊆ ⋃ i ∈ J, U i :=
  isLindelof_univ.elim_countable_subcover U opened cover
abbrev ExtractCountableSubcover := @theorem_5_3_2
abbrev p096_l53 (X : Type*) [TopologicalSpace X] := LindelofSpace X
abbrev Lindelof := p096_l53
abbrev p097_l05 (X : Type*) [TopologicalSpace X] := HereditarilyLindelofSpace X
abbrev HereditarilyLindelof := p097_l05
theorem theorem_5_3_3 [LindelofSpace X] {F : Set X} (closed : IsClosed F) : LindelofSpace F :=
  isLindelof_iff_lindelofSpace.mp closed.isLindelof
abbrev ClosedSubspaceLindelof := @theorem_5_3_3
theorem theorem_5_3_4 (M : Type*) [PseudoMetricSpace M] :
    (LindelofSpace M ↔ SecondCountableTopology M) ∧ (LindelofSpace M ↔ SeparableSpace M) := by
  have equivalent : LindelofSpace M ↔ SecondCountableTopology M :=
    ⟨fun _ => inferInstance,fun _ => inferInstance⟩
  exact ⟨equivalent,equivalent.trans (theorem_5_3_1 M).symm⟩
abbrev SemimetricLindelofEquivalences := theorem_5_3_4
theorem lemma_5_3_1 {A B : Set X} (left : HasSeparatingCover A B)
    (right : HasSeparatingCover B A) : SeparatedNhds A B :=
  hasSeparatingCovers_iff_separatedNhds.mp ⟨left,right⟩
abbrev PairedCountableCoversSeparate := @lemma_5_3_1
theorem theorem_5_3_5 [RegularSpace X] [LindelofSpace X] :
    NormalSpace X ∧ CompletelyRegularSpace X := ⟨inferInstance,inferInstance⟩
abbrev RegularLindelofSeparation := @theorem_5_3_5

def p098_l45 (X : Type*) [TopologicalSpace X] :=
  ∀ F : Set X, IsClosed F → IsDiscrete F → F.Countable
abbrev DiscreteSeparable := p098_l45

theorem example_5_3_4_a [Countable X] : SeparableSpace X ∧ LindelofSpace X :=
  ⟨inferInstance,inferInstance⟩
abbrev CountableSeparableAndLindelof := @example_5_3_4_a
theorem example_5_3_4_b [Countable X] [RegularSpace X] : NormalSpace X := inferInstance
abbrev CountableRegularNormal := @example_5_3_4_b
theorem example_5_3_4_c [Countable X] [FirstCountableTopology X] :
    SecondCountableTopology X := by
  choose V _ basis using fun x : X => problem_3_1_7 (x := x) inferInstance
  let family : X × ℕ → Set X := fun i => interior (V i.1 i.2)
  apply p095_l46.2
  refine ⟨_,countable_range family,isTopologicalBasis_of_isOpen_of_nhds ?_ ?_⟩
  · rintro _ ⟨_,rfl⟩; exact isOpen_interior
  · intro x U member opened
    obtain ⟨_,⟨n,rfl⟩,inside⟩ := (basis x).2 U (opened.mem_nhds member)
    exact ⟨_,mem_range_self (x,n),mem_interior_iff_mem_nhds.2
      ((basis x).1 _ (mem_range_self n)),interior_subset.trans inside⟩
abbrev CountablyManyLocalBases := @example_5_3_4_c
theorem p099_l15 : ¬ @SecondCountableTopology ℕ DensityTopology := by
  letI : TopologicalSpace ℕ := DensityTopology
  intro second
  exact problem_3_1_201_b (show (𝓝 (0:ℕ)).IsCountablyGenerated from inferInstance)
abbrev DensityTopologyNotSecondCountable := p099_l15

theorem problem_5_3_1_a [SecondCountableTopology X] (S : Set X) :
    SecondCountableTopology S := inferInstance
abbrev SubspacesHaveCountableBases := @problem_5_3_1_a
theorem problem_5_3_1_b [SecondCountableTopology X] : HereditarilyLindelofSpace X := inferInstance
abbrev HereditaryCountableSubcovers := @problem_5_3_1_b
theorem problem_5_3_1_c : (∀ S : Set ℕ, @LindelofSpace S
    (induced Subtype.val DensityTopology)) ∧ ¬ @SecondCountableTopology ℕ DensityTopology :=
  ⟨fun _ => inferInstance,p099_l15⟩
abbrev HereditaryLindelofNotSecondCountable := problem_5_3_1_c
theorem problem_5_3_2_a [SecondCountableTopology X] (S : Set X) : SeparableSpace S := inferInstance
abbrev HereditarySeparability := @problem_5_3_2_a
theorem problem_5_3_2_b : (∀ S : Set ℕ, @SeparableSpace S
    (induced Subtype.val DensityTopology)) ∧ ¬ @SecondCountableTopology ℕ DensityTopology :=
  ⟨fun _ => inferInstance,p099_l15⟩
abbrev HereditarySeparableNotSecondCountable := problem_5_3_2_b
theorem problem_5_3_5 [Uncountable X] [DiscreteTopology X] : ¬ LindelofSpace X :=
  fun _ => not_countable (countable_of_Lindelof_of_discrete (X := X))
abbrev UncountableDiscreteNotLindelof := @problem_5_3_5
theorem problem_5_3_6 : SecondCountableTopology X ↔
    ∃ B : Set (Set X), B.Countable ∧ topology = generateFrom B :=
  ⟨fun second => second.is_open_generated_countable,fun generators => ⟨generators⟩⟩
abbrev CountableSubbasisCriterion := @problem_5_3_6
theorem problem_5_3_7 {Y : Type*} [TopologicalSpace Y] [SeparableSpace X]
    {f : X → Y} (regular : Continuous f) (onto : Function.Surjective f) : SeparableSpace Y :=
  onto.denseRange.separableSpace regular
abbrev SurjectiveContinuousImageSeparable := @problem_5_3_7
theorem problem_5_3_8_a {coarse : TopologicalSpace X} (weaker : topology ≤ coarse)
    [separable : @SeparableSpace X topology] : @SeparableSpace X coarse :=
  @problem_5_3_7 X topology X coarse separable id (continuous_id_of_le weaker) Function.surjective_id
abbrev WeakenPreservesSeparability := @problem_5_3_8_a
theorem problem_5_3_8_b {coarse : TopologicalSpace X} (weaker : topology ≤ coarse)
    [lindelof : @LindelofSpace X topology] : @LindelofSpace X coarse :=
  @LindelofSpace.of_continuous_surjective X X topology coarse id lindelof
    (continuous_id_of_le weaker) Function.surjective_id
abbrev WeakenPreservesLindelof := @problem_5_3_8_b
theorem problem_5_3_8_c : (⊥ : TopologicalSpace ℕ) ≤ DensityTopology ∧
    @SecondCountableTopology ℕ ⊥ ∧ ¬ @SecondCountableTopology ℕ DensityTopology :=
  ⟨bot_le,by letI : TopologicalSpace ℕ := ⊥; letI : DiscreteTopology ℕ := ⟨rfl⟩; infer_instance,p099_l15⟩
abbrev WeakenCanLoseCountableBasis := problem_5_3_8_c

def p099_l44 {ι : Type*} (C : ι → Set X) := ∀ J : Set ι, J.Countable → (⋂ i ∈ J, C i).Nonempty
abbrev CountableIntersectionProperty := @p099_l44
theorem problem_5_3_9 : LindelofSpace X ↔ ∀ {ι : Type u} (C : ι → Set X),
    (∀ i, IsClosed (C i)) → CountableIntersectionProperty C → (⋂ i, C i).Nonempty := by
  rw [← isLindelof_univ_iff,isLindelof_iff_countable_subfamily_closed]
  simp only [univ_inter,CountableIntersectionProperty,p099_l44,nonempty_iff_ne_empty]
  constructor
  · intro reduce ι C closed fixed empty
    obtain ⟨J,small,free⟩ := reduce C closed empty
    exact fixed J small free
  · intro criterion ι C closed empty
    by_contra failure
    exact criterion C closed (fun J small free => failure ⟨J,small,free⟩) empty
abbrev LindelofClosedIntersectionTest := @problem_5_3_9

theorem problem_5_3_102 [Countable X] [RegularSpace X] : ZeroDimensional X :=
  problem_4_3_108
abbrev CountableRegularClopenBasis := @problem_5_3_102
theorem problem_5_3_103 : @T2Space ℕ+ ProgressionTopology ∧
    @Pseudocompact ℕ+ ProgressionTopology ∧ ¬ @T3Space ℕ+ ProgressionTopology := by
  letI : TopologicalSpace ℕ+ := ProgressionTopology
  letI := example_5_2_8
  refine ⟨p092_l52,fun f => ?_,p092_l26⟩
  have same : ∀ x ∈ range f, x = f 1 := by
    rintro _ ⟨y,rfl⟩; exact p092_l30 f f.continuous y 1
  exact ⟨⟨_,fun x member => (same x member).le⟩,⟨_,fun x member => (same x member).ge⟩⟩
abbrev PseudocompactHausdorffNotRegular := problem_5_3_103
open Cardinal in
theorem problem_5_3_104 [SeparableSpace X] [T2Space X] : #X ≤ 2 ^ 𝔠 := by
  obtain ⟨D,small,dense⟩ := exists_countable_dense X
  apply (problem_4_1_204 dense).trans
  apply power_le_power_left two_ne_zero
  rw [← two_power_aleph0]
  exact power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.mpr small)
abbrev SeparableHausdorffCardinalBound := @problem_5_3_104

theorem problem_5_3_202 : SeparableSpace C(unitInterval,ℝ) := inferInstance
abbrev SeparableContinuousIntervalFunctions := problem_5_3_202
open Cardinal in
theorem problem_5_3_203 [SeparableSpace X] : #(C(X,ℝ)) ≤ 𝔠 := by
  obtain ⟨D,small,dense⟩ := exists_countable_dense X
  let restrict (f : C(X,ℝ)) := fun x : D => f x
  have injective : Function.Injective restrict := by
    intro f g equal
    exact DFunLike.ext' (Continuous.ext_on dense f.continuous g.continuous fun x member =>
      congrFun equal ⟨x,member⟩)
  apply (mk_le_of_injective injective).trans
  simp only [mk_arrow,mk_real,lift_continuum,lift_uzero]
  exact (power_le_power_left continuum_ne_zero
    (le_aleph0_iff_set_countable.mpr small)).trans_eq continuum_power_aleph0
abbrev ContinuousRealFunctionsAtMostContinuum := @problem_5_3_203

end Wilansky.TopologyForAnalysis.Chapter05
