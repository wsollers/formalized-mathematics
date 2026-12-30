import Wilansky.TopologyForAnalysis.Appendix.CompactFactors
import Wilansky.TopologyForAnalysis.Appendix.TwoLimits
import Wilansky.TopologyForAnalysis.Chapter05.CompactRefinements
import Wilansky.TopologyForAnalysis.Chapter05.ProgressionSpace
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Wilansky.TopologyForAnalysis.Chapter06.SmallDeletions
import Wilansky.TopologyForAnalysis.Chapter09.Refinements

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter04 Chapter05 Chapter08 Chapter09

theorem p354_l17 :
    @SecondInItself ℚ ⊥ ∧ Continuous[⊥,inferInstance] (id : ℚ → ℚ) ∧
    Function.Surjective (id : ℚ → ℚ) ∧ IsMeagre (univ : Set ℚ) :=
  ⟨problem_9_3_204_c.2.2,p353_l61.2.1,Function.surjective_id,p354_l26⟩
abbrev SecondCategoryCanBeLostOnContinuousImages := p354_l17

theorem p360_l16 : @RegularSpace Bool ⊤ ∧ @NormalSpace Bool ⊤ ∧ @PreconnectedSpace Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  letI : IndiscreteTopology Bool := ⟨rfl⟩
  letI := pseudoMetrizableSpacePseudoMetric Bool
  exact ⟨inferInstance,inferInstance,p358_l29 Bool⟩
abbrev IndiscretePairRegularNormalAndConnected := p360_l16

theorem p362_l13 {X : Type*} [TopologicalSpace X] [Finite X] : FirstCountableTopology X :=
  inferInstance
abbrev FiniteSpacesFirstCountable := @p362_l13

theorem p362_l48_a (X : Type*) [Uncountable X] :
    ¬ @FirstCountableTopology X (CocountableTopology X) := by
  letI := CocountableTopology X
  intro first
  let x : X := Classical.arbitrary _
  obtain ⟨adherent,impossible⟩ := problem_3_1_4 (S := {x}ᶜ) (x := x)
    (by simpa using countable_singleton x) (not_not.mpr rfl)
  exact impossible ((theorem_3_1_1 (first.nhds_generated_countable x)).mp adherent)
abbrev UncountableCocountableFailsFirstCountability := p362_l48_a

theorem p362_l48 (X : Type*) [Uncountable X] : ¬ @FirstCountableTopology X .cofinite := by
  letI : TopologicalSpace X := .cofinite
  intro first
  let x : X := Classical.arbitrary _
  obtain ⟨sets,small,basis⟩ := (p047_l27 x).mp (first.nhds_generated_countable x)
  have few : (⋃ U ∈ sets, Uᶜ).Countable := by
    apply small.biUnion
    intro U member
    obtain ⟨V,inside,opened,hit⟩ := mem_nhds_iff.mp (basis.1 U member)
    exact (opened ⟨x,hit⟩).countable.mono (compl_subset_compl.mpr inside)
  haveI := p067_l08 X
  apply not_countable (α := X)
  apply countable_univ_iff.mp
  apply (few.insert x).mono
  intro y _
  by_cases same : y = x
  · exact .inl same
  obtain ⟨U,member,inside⟩ := basis.2 {y}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm same))
  exact .inr (mem_iUnion₂.mpr ⟨U,member,fun hit => inside hit rfl⟩)
abbrev UncountableCofiniteFailsFirstCountability := p362_l48

theorem p362_l58 : @T2Space ℝ Chapter06.refinedReal ∧
    (∀ x : ℝ, @IsGδ ℝ Chapter06.refinedReal {x}) ∧
    ¬ @FirstCountableTopology ℝ Chapter06.refinedReal :=
  ⟨t2Space_antitone inf_le_right (inferInstance : T2Space ℝ),
   Chapter06.problem_6_2_110_c.2,
   fun first => Chapter06.problem_6_2_110_d 0 (first.nhds_generated_countable 0)⟩
abbrev HausdorffGDeltaPointsWithoutCountableBases := p362_l58

theorem p380_l60 {X : Type*} [t : TopologicalSpace X] (maximal : MaximalCompact t) :
    T0Space X := by
  haveI := problem_5_4_106_b (p104_l24_reverse maximal)
  infer_instance
abbrev MaximalCompactSpacesKolmogorov := @p380_l60

theorem p378_l46 : @T1Space ℕ .cofinite ∧ @LocallyCompactSpace ℕ .cofinite ∧
    @CompactSpace ℕ .cofinite ∧ ¬ @PseudoMetrizableSpace ℕ .cofinite := by
  letI : TopologicalSpace ℕ := .cofinite
  haveI := p067_l08 ℕ
  refine ⟨inferInstance,⟨fun x U near => ⟨U,near,Subset.rfl,problem_5_4_14 _⟩⟩,
    p385_l12.2.1,fun pseudo => ?_⟩
  exact p067_l26 ℕ inferInstance
abbrev CofiniteCompactLocallyCompactNotPseudometrizable := p378_l46

theorem p369_l54_counterexample :
    letI : TopologicalSpace ℕ := .cofinite
    LocallyCompactSpace ℕ ∧ (⋃ n : ℕ, {n}) = (univ : Set ℕ) ∧
      (∀ n : ℕ, IsCompact {n} ∧ MetrizableSpace (↥({n} : Set ℕ))) ∧ ¬ MetrizableSpace ℕ := by
  letI : TopologicalSpace ℕ := .cofinite
  haveI := p378_l46.1
  refine ⟨p378_l46.2.1,eq_univ_of_forall fun n => mem_iUnion.mpr ⟨n,rfl⟩,?_,
    fun _ => p378_l46.2.2.2 inferInstance⟩
  intro n
  haveI : Finite ({n} : Set ℕ) := (finite_singleton n).to_subtype
  exact ⟨isCompact_singleton,inferInstance⟩
abbrev CofiniteCompactMetricSingletonCoverNotMetrizable := p369_l54_counterexample

theorem p369_l28_counterexample (X : Type*) [TopologicalSpace X] [Uncountable X]
    [DiscreteTopology X] :
    let D := range ((↑) : X → OnePoint X)
    let F := ({OnePoint.infty} : Set (OnePoint X))
    CompactSpace (OnePoint X) ∧ T2Space (OnePoint X) ∧ D ∪ F = univ ∧
      MetrizableSpace D ∧ MetrizableSpace F ∧ ¬ MetrizableSpace (OnePoint X) := by
  intro D F
  haveI : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp
    (OnePoint.isOpenEmbedding_coe (X := X)).isInducing.isDiscrete_range
  haveI : Finite F := (finite_singleton _).to_subtype
  refine ⟨inferInstance,inferInstance,?_,inferInstance,inferInstance,fun metric => ?_⟩
  · apply eq_univ_of_forall
    intro z
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x => exact Or.inl ⟨x,rfl⟩
  haveI := Chapter10.problem_10_1_1.mp metric
  exact (p095_l48 (X := X)).2 OnePoint.isOpenEmbedding_coe.isInducing.secondCountableTopology
abbrev TwoMetricPiecesNeedNotMetrizeACompactHausdorffSpace := @p369_l28_counterexample

section Progressions
local instance : TopologicalSpace ℕ+ := ProgressionTopology
local instance : T2Space ℕ+ := p092_l52
local instance : PreconnectedSpace ℕ+ := example_5_2_8
local instance : SecondCountableTopology ℕ+ := problem_5_2_113

theorem p360_l10 : T2Space ℕ+ ∧ SecondCountableTopology ℕ+ ∧ PreconnectedSpace ℕ+ :=
  ⟨inferInstance,inferInstance,inferInstance⟩
abbrev ProgressionsGiveCountableConnectedSecondCountableHausdorff := p360_l10

theorem p364_l47_a : ∃ S : Set ((ℕ+ × ℕ+) × ℕ+), Countable S ∧ Infinite S ∧
    T2Space S ∧ PreconnectedSpace S ∧ ¬ Homogeneous S := by
  -- Attach a copy of the progression space to its square at just one point.
  let a : ℕ+ × ℕ+ := (1,1)
  obtain ⟨b,apart⟩ := exists_ne a
  obtain ⟨c,different⟩ := exists_ne (1 : ℕ+)
  let S : Set ((ℕ+ × ℕ+) × ℕ+) := (univ ×ˢ {1}) ∪ ({a} ×ˢ univ)
  let joint : S := ⟨(a,1),.inl ⟨trivial,rfl⟩⟩
  let other : S := ⟨(b,1),.inl ⟨trivial,rfl⟩⟩
  let tip : S := ⟨(a,c),.inr ⟨rfl,trivial⟩⟩
  have large : Infinite S := Infinite.of_injective
    (fun n : ℕ+ => (⟨(a,n),.inr ⟨rfl,trivial⟩⟩ : S))
    (fun _ _ same => congrArg (fun z : S => z.val.2) same)
  have connected : IsPreconnected S :=
    IsPreconnected.union (a,1) ⟨trivial,rfl⟩ ⟨rfl,trivial⟩
      (isPreconnected_univ.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_univ)
  refine ⟨S,inferInstance,large,inferInstance,isPreconnected_iff_preconnectedSpace.mp connected,
    fun homogeneous => ?_⟩
  have intact : IsPreconnected ({other}ᶜ : Set S) := by
    apply IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp
    have remaining : Subtype.val '' ({other}ᶜ : Set S) =
        ({b}ᶜ ×ˢ {1}) ∪ ({a} ×ˢ (univ : Set ℕ+)) := by
      ext z
      constructor
      · rintro ⟨w,miss,rfl⟩
        rcases w.property with h | h
        · exact .inl ⟨fun eq => miss (Subtype.ext (Prod.ext eq h.2)),h.2⟩
        exact .inr h
      rintro (h | h)
      · exact ⟨⟨z,.inl ⟨trivial,h.2⟩⟩,fun eq => h.1 (congrArg (fun w : S => w.val.1) eq),rfl⟩
      exact ⟨⟨z,.inr h⟩,fun eq =>
        apart ((congrArg (fun w : S => w.val.1) eq).symm.trans h.1),rfl⟩
    rw [remaining]
    exact IsPreconnected.union (a,1) ⟨Ne.symm apart,rfl⟩ ⟨rfl,trivial⟩
      ((Chapter06.puncturedProduct b).prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_univ)
  obtain ⟨e,moves⟩ := homogeneous other joint
  rw [← e.isPreconnected_image,e.image_compl,image_singleton,moves] at intact
  let U := {z : S | z.val.1 ≠ a}
  let V := {z : S | z.val.2 ≠ 1}
  have cover : ({joint}ᶜ : Set S) ⊆ U ∪ V := by
    intro z outside
    exact or_iff_not_imp_left.mpr fun same equal =>
      outside (Subtype.ext (Prod.ext (not_not.mp same) equal))
  obtain ⟨z,_,first,second⟩ := intact U V
    (isOpen_compl_singleton.preimage (continuous_fst.comp continuous_subtype_val))
    (isOpen_compl_singleton.preimage (continuous_snd.comp continuous_subtype_val))
    cover ⟨other,fun h => apart (congrArg (fun w : S => w.val.1) h),apart⟩
      ⟨tip,fun h => different (congrArg (fun w : S => w.val.2) h),different⟩
  exact z.property.elim (fun h => second h.2) (fun h => first h.1)
abbrev CountableConnectedHausdorffSpaceWithDistinctOrbits := p364_l47_a

theorem p355_l96 : Pseudocompact ℕ+ ∧ SigmaCompactSpace ℕ+ ∧
    SecondCountableTopology ℕ+ ∧ T2Space ℕ+ ∧ ¬ CompactSpace ℕ+ :=
  ⟨p372_l07,p376_l07,inferInstance,inferInstance,fun _ => p092_l26 (X := ℕ+) inferInstance⟩
abbrev PseudocompactSecondCountableHausdorffNeedNotBeCompact := p355_l96

theorem p378_l44 : T2Space ℕ+ ∧ SecondCountableTopology ℕ+ ∧ PreconnectedSpace ℕ+ ∧
    (∃ parts : ℕ+ → Set ℕ+, (⋃ n, parts n) = univ ∧
      ∀ n, IsCompact (parts n) ∧ MetrizableSpace (parts n)) ∧ ¬ PseudoMetrizableSpace ℕ+ := by
  refine ⟨inferInstance,inferInstance,inferInstance,⟨fun n => {n},?_,?_⟩,
    fun _ => p092_l26 (X := ℕ+) inferInstance⟩
  · exact eq_univ_of_forall fun n => mem_iUnion.mpr ⟨n,rfl⟩
  · intro n
    haveI : Finite ({n} : Set ℕ+) := (finite_singleton n).to_subtype
    exact ⟨isCompact_singleton,inferInstance⟩
abbrev CountableCompactMetricCoverDoesNotGivePseudometrization := p378_l44

theorem p383_l49 : T2Space ℕ+ ∧ PreconnectedSpace ℕ+ ∧ LindelofSpace ℕ+ ∧
    SigmaCompactSpace ℕ+ ∧ ¬ T4Space ℕ+ :=
  ⟨inferInstance,inferInstance,inferInstance,p376_l07,fun _ => p092_l26 (X := ℕ+) inferInstance⟩
abbrev ConnectedCountableHausdorffLindelofCanFailNormality := p383_l49

end Progressions
end Wilansky.TopologyForAnalysis.Appendix
