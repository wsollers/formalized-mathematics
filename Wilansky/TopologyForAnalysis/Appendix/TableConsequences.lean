import Wilansky.TopologyForAnalysis.Appendix.MapSubspaces
import Wilansky.TopologyForAnalysis.Appendix.CountableExamples
import Wilansky.TopologyForAnalysis.Appendix.ClopenNeighborhoods
import Wilansky.TopologyForAnalysis.Chapter06.SeparatedQuotients
import Wilansky.TopologyForAnalysis.Chapter09.Pseudocomplete
import Wilansky.TopologyForAnalysis.Chapter09.Residual
import Wilansky.TopologyForAnalysis.Chapter11.Completion
import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter13.CompactMetrization
import Mathlib.Topology.UniformSpace.CompactConvergence

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter01 Chapter02 Chapter04 Chapter05 Chapter08 Chapter09

theorem p364_l13 : IsTopologicalAddGroup (ℝ → ℝ) ∧ SeparableSpace (ℝ → ℝ) ∧
    ∃ S : Set (ℝ → ℝ), ¬ SeparableSpace S :=
  ⟨inferInstance,Chapter12.problem_12_1_122.2.2.1,p364_l19⟩
abbrev SeparableTopologicalGroupWithNonseparableSubspace := p364_l13

theorem p355_l37 {X : Type*} [UniformSpace X] (complete : Chapter11.NeumannComplete X)
    (bounded : TotallyBounded (univ : Set X)) : CompactSpace X :=
  isCompact_univ_iff.mp (complete univ isClosed_univ bounded)
abbrev NeumannCompleteTotallyBoundedSpacesCompact := @p355_l37

theorem p356_l28 {X : Type*} [UniformSpace X] (complete : Chapter11.NeumannComplete X)
    (bounded : TotallyBounded (univ : Set X)) : CompleteSpace X := by
  haveI := p355_l37 complete bounded
  infer_instance
abbrev NeumannCompletenessSufficesUnderTotalBoundedness := @p356_l28

theorem p353_l20 {X : Type*} [TopologicalSpace X] [T35Space X]
    [CountablyCompactSpace X] : BaireSpace X :=
  problem_9_3_3 fun _ => ⟨univ,Filter.univ_mem,CountablyCompactSpace.isCountablyCompact_univ⟩
abbrev CountablyCompactTychonoffSpacesBaire := @p353_l20

theorem p353_l89 : BaireSpace C(ℝ,ℝ) := by
  letI := Chapter13.p305_l41 (X := ℝ) (by
    obtain ⟨family,countable,compact,cofinal⟩ := p363_l59
    exact ⟨family,countable,fun _ member => (compact member).2,
      fun K small => cofinal K ⟨IsCompact.isClosed small,small⟩⟩)
  infer_instance
abbrev CompactOpenRealEndomorphismsBaire := p353_l89

theorem p354_l37 : SecondInItself C(ℝ,ℝ) := by
  haveI := p353_l89
  exact theorem_9_3_4
abbrev CompactOpenRealEndomorphismsSecondCategory := p354_l37

theorem p362_l08 {X : Type*} [TopologicalSpace X] [Countable X]
    [LocallyCompactSpace X] [RegularSpace X] : FirstCountableTopology X := by
  haveI : SecondCountableTopology X := Chapter06.problem_6_7_123
  infer_instance
abbrev CountableLocallyCompactRegularSpacesFirstCountable := @p362_l08

theorem p360_l46 {X : Type*} [TopologicalSpace X] [Countable X] [LocallyCompactSpace X]
    [T2Space X] [ExtremallyDisconnected X] : DiscreteTopology X := by
  haveI : FirstCountableTopology X := p362_l08
  exact Chapter14.theorem_14_1_5_b
abbrev CountableLocallyCompactExtremallyDisconnectedHausdorffDiscrete := @p360_l46

theorem p366_l113 (z : Beta ℕ) : LindelofSpace (AddedNaturalPoint z) := by
  haveI := (problem_8_3_103_count z).to_subtype
  infer_instance
abbrev SingleNaturalRemainderAdditionLindelof := p366_l113

theorem p363_l17 : Hemicompact ℝ ∧ IsGδ IrrationalNumbers ∧ ¬ Hemicompact ↥IrrationalNumbers := by
  refine ⟨p363_l59,(countable_range _).isGδ_compl,fun hemi => ?_⟩
  exact problem_9_3_110 (isSigmaCompact_iff_sigmaCompactSpace.mpr (problem_8_1_112_a hemi))
abbrev HemicompactRealLineHasNonhemicompactGDelta := p363_l17

theorem p385_l81 : ZeroDimensional RationalCopy ∧ ¬ ZeroDimensional (OnePoint RationalCopy) := by
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  refine ⟨problem_5_3_102,fun basis => ?_⟩
  haveI := problem_5_4_106_b problem_8_1_205.1
  haveI := problem_5_2_111_a basis
  let zero : RationalCopy := ⟨0,⟨0,by simp⟩⟩
  haveI : Nontrivial (OnePoint RationalCopy) := ⟨_,_,OnePoint.coe_ne_infty zero⟩
  exact (p088_l62.mpr problem_8_1_127_rationals.1) p360_l25
abbrev RationalExtensionLosesClopenBasis := p385_l81

theorem p385_l38 {X : Type*} [TopologicalSpace X] [T35Space X]
    [TotallyDisconnectedSpace (Beta X)] : ZeroDimensional (Beta X) ∧ ZeroDimensional X := by
  have basis : ZeroDimensional (Beta X) := Chapter14.p322_l49
  refine ⟨basis,clopenLocalTest.mpr ?_⟩
  intro x U member opened
  obtain ⟨V,ambient,rfl⟩ := etaEmbedding.isInducing.isOpen_iff.mp opened
  obtain ⟨W,both,inside,bound⟩ := clopenLocalTest.mp basis (eta x) V member ambient
  exact ⟨_,both.preimage etaEmbedding.continuous,inside,preimage_mono bound⟩
abbrev TotallyDisconnectedBetaGivesClopenBases := @p385_l38

theorem p387_l37 {X : Type*} [TopologicalSpace X] [T35Space X] (basis : ZeroDimensional X)
    (failure : ¬ ZeroDimensional (Beta X)) :
    TotallyDisconnectedSpace X ∧ ¬ TotallyDisconnectedSpace (Beta X) :=
  ⟨problem_5_2_111_a basis,fun _ => failure Chapter14.p322_l49⟩
abbrev FailureOfClopenBasisInBetaObstructsTotalDisconnection := @p387_l37

theorem p387_l39 {X : Type*} [TopologicalSpace X] [T35Space X] [Countable X]
    (t : Beta X) : ZeroDimensional ↥(insert t (range (eta (X := X)))) := by
  haveI := ((countable_range (eta (X := X))).insert t).to_subtype
  exact problem_5_3_102
abbrev CountableSourceWithOneBetaPointHasClopenBasis := @p387_l39

end Wilansky.TopologyForAnalysis.Appendix
