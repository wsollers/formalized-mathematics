import Wilansky.TopologyForAnalysis.Appendix.CountableExamples
import Wilansky.TopologyForAnalysis.Appendix.CountableDeletions
import Wilansky.TopologyForAnalysis.Appendix.ClopenNeighborhoods
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane
import Wilansky.TopologyForAnalysis.Chapter07.ThinCubes
import Wilansky.TopologyForAnalysis.Chapter09.Boundaries

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter02 Chapter04 Chapter05 Chapter06 Chapter07
  Chapter08 Chapter09 Chapter10

theorem p353_l75 : @BaireSpace ℚ ⊤ ∧ ¬ BaireSpace ℚ := by
  refine ⟨?_,example_9_3_1_rationals⟩
  letI : TopologicalSpace ℚ := ⊤
  letI : IndiscreteTopology ℚ := ⟨rfl⟩
  infer_instance
abbrev RefiningIndiscreteToRationalsLosesBaire := p353_l75

theorem p356_l60 : LocallyCompactSpace ↥(Ioo (0:ℝ) 1) ∧ LindelofSpace ↥(Ioo (0:ℝ) 1) ∧
    BaireSpace ↥(Ioo (0:ℝ) 1) ∧ ¬ CompleteSpace ↥(Ioo (0:ℝ) 1) := by
  refine ⟨isOpen_Ioo.locallyCompactSpace,inferInstance,p199_l15,fun complete => ?_⟩
  have equal := (completeSpace_coe_iff_isComplete.mp complete).isClosed.closure_eq
  rw [closure_Ioo zero_ne_one] at equal
  have member : (0 : ℝ) ∈ Ioo (0:ℝ) 1 := equal ▸ (left_mem_Icc.mpr zero_le_one)
  exact lt_irrefl _ member.1
abbrev LocallyCompactBaireIntervalIncomplete := p356_l60

theorem p357_l57 : CompletelyRegularSpace ℕ ∧
    (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @CompletelyRegularSpace ℕ .cofinite := by
  refine ⟨inferInstance,problem_4_1_5,?_⟩
  letI : TopologicalSpace ℕ := .cofinite
  exact fun _ => p068_l47 ℕ inferInstance
abbrev CofiniteCoarseningLosesCompleteRegularity := p357_l57

theorem p361_l66 : @ExtremallyDisconnected ℚ ⊤ ∧ ¬ ExtremallyDisconnected ℚ := by
  refine ⟨?_,p361_l22.2.2⟩
  letI : TopologicalSpace ℚ := ⊤
  letI : IndiscreteTopology ℚ := ⟨rfl⟩
  infer_instance
abbrev RationalRefinementLosesOpenClosures := p361_l66

private theorem discreteOpenClosures (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    ExtremallyDisconnected X :=
  ⟨fun _ _ => isOpen_discrete _⟩

theorem p361_l68 : @ExtremallyDisconnected ℚ ⊥ ∧ ¬ ExtremallyDisconnected ℚ := by
  refine ⟨?_,p361_l22.2.2⟩
  letI : TopologicalSpace ℚ := ⊥
  letI : DiscreteTopology ℚ := ⟨rfl⟩
  exact discreteOpenClosures _
abbrev RationalCoarseningLosesOpenClosures := p361_l68

theorem p361_l87 : ExtremallyDisconnected ℕ ∧ T4Space ℕ ∧ Infinite ℕ :=
  ⟨discreteOpenClosures _,inferInstance,inferInstance⟩
abbrev InfiniteCountableNormalSpaceWithOpenClosures := p361_l87

theorem p362_l75 : FirstCountableTopology ℝ ∧
    (inferInstance : TopologicalSpace ℝ) ≤ .cofinite ∧
    ¬ @FirstCountableTopology ℝ .cofinite :=
  ⟨inferInstance,problem_4_1_5,p362_l48 ℝ⟩
abbrev CoarseningTheLineCanDestroyFirstCountability := p362_l75

theorem p362_l77 : MetrizableSpace ℝ ∧ refinedReal ≤ (inferInstance : TopologicalSpace ℝ) ∧
    ¬ @FirstCountableTopology ℝ refinedReal :=
  ⟨inferInstance,inf_le_right,p362_l58.2.2⟩
abbrev CountableDeletionRefinementLosesFirstCountability := p362_l77

theorem p365_l49 : @CompactlyCoherentSpace ℝ ⊥ ∧
    ¬ @CompactlyCoherentSpace ℝ (CocountableTopology ℝ) := by
  refine ⟨?_,problem_8_1_115_b⟩
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  infer_instance
abbrev CocountableCoarseningLosesCompactCoherence := p365_l49

theorem p365_l51 : @CompactlyCoherentSpace ℝ ⊤ ∧
    ¬ @CompactlyCoherentSpace ℝ (CocountableTopology ℝ) := by
  refine ⟨?_,problem_8_1_115_b⟩
  letI : TopologicalSpace ℝ := ⊤
  letI : IndiscreteTopology ℝ := ⟨rfl⟩
  exact problem_8_1_118_a
abbrev CocountableRefinementLosesCompactCoherence := p365_l51

theorem p366_l21 : @HereditarilyLindelofSpace ℝ RightHalfOpenTopology ∧
    ¬ @LindelofSpace (ℝ × ℝ) lowerPlane :=
  ⟨problem_5_3_101,example_6_7_3_d⟩
abbrev HereditarilyLindelofLineHasNonLindelofSquare := p366_l21

theorem p366_l79 {X : Type*} [TopologicalSpace X] [Uncountable X] [DiscreteTopology X] :
    MetrizableSpace X ∧ ¬ LindelofSpace X := ⟨inferInstance,problem_5_3_5⟩
abbrev UncountableDiscreteMetrizableNotLindelof := @p366_l79

theorem p366_l95 {X : Type*} [TopologicalSpace X] [Uncountable X] [DiscreteTopology X] :
    ZeroDimensional X ∧ T4Space X ∧ ¬ LindelofSpace X := by
  refine ⟨clopenLocalTest.mpr ?_,inferInstance,problem_5_3_5⟩
  intro x U inside _
  exact ⟨{x},⟨isClosed_singleton,isOpen_discrete _⟩,rfl,singleton_subset_iff.mpr inside⟩
abbrev UncountableDiscreteClopenNormalNotLindelof := @p366_l95

theorem p366_l97 : LindelofSpace ℝ ∧ ¬ @LindelofSpace ℝ ⊥ := by
  refine ⟨inferInstance,?_⟩
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  exact problem_5_3_5
abbrev DiscretizingRealLineLosesLindelof := p366_l97

theorem p366_l75 {G : Type*} [Group G] [TopologicalSpace G] [Uncountable G]
    [DiscreteTopology G] : IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ ¬ LindelofSpace G :=
  ⟨inferInstance,inferInstance,problem_5_3_5⟩
abbrev UncountableDiscreteLocallyCompactGroupNotLindelof := @p366_l75

theorem p376_l19 {G : Type*} [Group G] [TopologicalSpace G] [Uncountable G]
    [DiscreteTopology G] : IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ MetrizableSpace G ∧
    ¬ SigmaCompactSpace G := ⟨inferInstance,inferInstance,inferInstance,example_8_1_4_discrete⟩
abbrev UncountableDiscreteMetrizableGroupNotSigmaCompact := @p376_l19

theorem p368_l35 : @LocallyConnectedSpace ℚ ⊤ ∧ ¬ LocallyConnectedSpace ℚ := by
  refine ⟨?_,p368_l41⟩
  letI : TopologicalSpace ℚ := ⊤
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U opened x member
  rcases (isOpen_top_iff _).mp opened with rfl | rfl
  · exact (notMem_empty x member).elim
  · haveI := p358_l29 ℚ
    rw [connectedComponentIn_univ,PreconnectedSpace.connectedComponent_eq_univ]
    exact isOpen_univ
abbrev RefiningIndiscreteRationalsLosesLocalConnectedness := p368_l35

theorem p370_l59 : @NormalSpace ℕ ⊤ ∧ ¬ @NormalSpace ℕ .cofinite := by
  constructor
  · letI : TopologicalSpace ℕ := ⊤
    letI : IndiscreteTopology ℕ := ⟨rfl⟩
    letI := pseudoMetrizableSpacePseudoMetric ℕ
    infer_instance
  · letI : TopologicalSpace ℕ := .cofinite
    haveI := p067_l08 ℕ
    exact fun _ => p068_l47 ℕ inferInstance
abbrev CofiniteRefinementLosesNormality := p370_l59

theorem p370_l62 : NormalSpace ℕ ∧ (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @NormalSpace ℕ .cofinite :=
  ⟨inferInstance,problem_4_1_5,p370_l59.2⟩
abbrev CofiniteCoarseningLosesNormality := p370_l62

theorem p371_l78 : RegularParacompact ℕ ∧ (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @RegularParacompact ℕ .cofinite :=
  ⟨problem_10_2_123_discrete,problem_4_1_5,fun cover => p068_l47 ℕ cover.1⟩
abbrev CofiniteCoarseningLosesRegularParacompactness := p371_l78

theorem p371_l80 : @RegularParacompact ℕ ⊤ ∧ ¬ @RegularParacompact ℕ .cofinite := by
  refine ⟨?_,p371_l78.2.2⟩
  letI : TopologicalSpace ℕ := ⊤
  letI : IndiscreteTopology ℕ := ⟨rfl⟩
  haveI := p068_l33 ℕ
  exact problem_10_2_122
abbrev CofiniteRefinementLosesRegularParacompactness := p371_l80

theorem p375_l56 : RegularSpace ℕ ∧ (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @RegularSpace ℕ .cofinite := ⟨inferInstance,problem_4_1_5,p068_l47 ℕ⟩
abbrev CofiniteCoarseningLosesRegularity := p375_l56

theorem p376_l60 : SigmaCompactSpace ℝ ∧ ¬ @SigmaCompactSpace ℝ ⊥ := by
  refine ⟨inferInstance,?_⟩
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  exact example_8_1_4_discrete
abbrev DiscretizingRealLineLosesSigmaCompactness := p376_l60

theorem p377_l63 : SecondCountableTopology ℝ ∧ ¬ @SecondCountableTopology ℝ ⊥ := by
  refine ⟨inferInstance,?_⟩
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  exact p095_l48.2
abbrev DiscretizingRealLineLosesSecondCountability := p377_l63

theorem p378_l87 : MetrizableSpace ℕ ∧ (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @PseudoMetrizableSpace ℕ .cofinite := ⟨inferInstance,problem_4_1_5,p378_l46.2.2.2⟩
abbrev CofiniteCoarseningLosesPseudometrizability := p378_l87

theorem p382_l29 : @T2Space mixedCube mixedTopology ∧
    @CountablyCompactSpace mixedCube mixedTopology ∧ ¬ @T3Space mixedCube mixedTopology := by
  letI := mixedTopology
  exact ⟨p154_l10.1,p154_l10.2.2.1,fun _ => p154_l10.2.2.2 inferInstance⟩
abbrev CountablyCompactHausdorffCubeRefinementNotRegular := p382_l29

theorem p382_l75 : @T2Space mixedCube mixedTopology ∧
    @CountablyCompactSpace mixedCube mixedTopology ∧ ¬ @T35Space mixedCube mixedTopology := by
  letI := mixedTopology
  exact ⟨p382_l29.1,p382_l29.2.1,fun _ => p382_l29.2.2 inferInstance⟩
abbrev CountablyCompactHausdorffCubeRefinementNotTychonoff := p382_l75

theorem p383_l89 : T4Space ℕ ∧ (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧
    ¬ @T4Space ℕ .cofinite := by
  refine ⟨inferInstance,problem_4_1_5,?_⟩
  letI : TopologicalSpace ℕ := .cofinite
  exact fun _ => p370_l59.2 inferInstance
abbrev CofiniteCoarseningLosesNormalHausdorffSeparation := p383_l89

end Wilansky.TopologyForAnalysis.Appendix
