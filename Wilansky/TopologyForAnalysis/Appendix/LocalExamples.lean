import Wilansky.TopologyForAnalysis.Appendix.OrdinalExamples
import Wilansky.TopologyForAnalysis.Appendix.TableConsequences
import Wilansky.TopologyForAnalysis.Chapter08.Recovery
import Wilansky.TopologyForAnalysis.Chapter08.Saturation
import Wilansky.TopologyForAnalysis.Chapter10.Sums

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Order Chapter01 Chapter05 Chapter08 Chapter10 Chapter14
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval

theorem p366_l102 {X : Type*} [TopologicalSpace X] [T35Space X]
    {z : Beta X} (outside : z ∉ range eta) : ¬ LindelofSpace ↥({z}ᶜ : Set (Beta X)) := by
  intro small
  have delta := problem_5_3_105 (G := ({z}ᶜ : Set (Beta X)))
    isOpen_compl_singleton IsLindelof.of_coe
  exact problem_8_3_112_general outside (by simpa using delta)
abbrev PunctureAtRemainderPointNotLindelof := @p366_l102

theorem p376_l68 {X : Type*} [TopologicalSpace X] [T35Space X]
    {z : Beta X} (outside : z ∉ range eta) : ¬ SigmaCompactSpace ↥({z}ᶜ : Set (Beta X)) :=
  fun _ => p366_l102 outside inferInstance
abbrev PunctureAtRemainderPointNotSigmaCompact := @p376_l68

theorem p363_l65 {X : Type*} [TopologicalSpace X] [T35Space X]
    {z : Beta X} (outside : z ∉ range eta) : ¬ Hemicompact ↥({z}ᶜ : Set (Beta X)) :=
  fun hemi => p376_l68 outside (problem_8_1_112_a hemi)
abbrev PunctureAtRemainderPointNotHemicompact := @p363_l65

theorem p359_l90 : CompactSpace (Beta ℕ) ∧ IsSeqClosed (range (eta (X := ℕ))) ∧
    ¬ IsCountablyCompact (range (eta (X := ℕ))) := by
  refine ⟨inferInstance,?_,?_⟩
  · intro sequence z inside tends
    by_contra outside
    choose lift agrees using inside
    apply theorem_8_3_2_b outside lift
    rwa [show eta ∘ lift = sequence from funext agrees]
  · intro small
    haveI := isCountablyCompact_iff_countablyCompactSpace.mp small
    let chart := (etaEmbedding (X := ℕ)).toHomeomorph.symm
    apply problem_5_4_13 (X := ℕ)
    apply isCountablyCompact_univ_iff.mp
    simpa only [image_univ,chart.surjective.range_eq] using
      CountablyCompactSpace.isCountablyCompact_univ.image chart.continuous
abbrev NaturalCopySequentiallyClosedNotCountablyCompact := p359_l90

theorem p359_l98 : @CountablyCompactSpace ℕ .cofinite ∧
    (inferInstance : TopologicalSpace ℕ) ≤ .cofinite ∧ ¬ CountablyCompactSpace ℕ := by
  refine ⟨?_,Chapter04.problem_4_1_5,problem_5_4_13⟩
  letI : TopologicalSpace ℕ := .cofinite
  exact isCountablyCompact_univ_iff.mp (problem_5_4_14 univ).isCountablyCompact
abbrev DiscretizingCofiniteNaturalsLosesCountableCompactness := p359_l98

theorem p379_l52 {ι X : Type*} [Countable ι] [TopologicalSpace X] (pieces : ι → Set X)
    (cover : ⋃ i, pieces i = univ) (compact : ∀ i, IsCompact (pieces i))
    [∀ i, MetrizableSpace (pieces i)] : SeparableSpace X := by
  apply isSeparable_univ_iff.mp
  rw [← cover]
  apply IsSeparable.iUnion
  intro i
  haveI := isCompact_iff_compactSpace.mp (compact i)
  exact IsSeparable.of_subtype _
abbrev CountableCompactMetricCoverGivesSeparableSpace := @p379_l52

theorem p368_l41_a : ¬ LocallyConnectedSpace ↥IrrationalNumbers := by
  intro localStructure
  haveI := problem_5_2_111_a p385_l90
  haveI : DiscreteTopology ↥IrrationalNumbers := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    rw [← connectedComponent_eq_singleton]
    exact isOpen_connectedComponent
  exact problem_5_4_106_e p373_l34
abbrev IrrationalLineNotLocallyConnected := p368_l41_a

theorem p363_l38 : @Hemicompact ↥IrrationalNumbers ⊤ ∧
    ¬ Hemicompact ↥IrrationalNumbers := by
  refine ⟨?_,p363_l17.2.2⟩
  letI : TopologicalSpace ↥IrrationalNumbers := ⊤
  letI : IndiscreteTopology ↥IrrationalNumbers := ⟨rfl⟩
  exact p363_l13
abbrev IrrationalRefinementLosesHemicompactness := p363_l38

private theorem discreteOfHomogeneousIsolated {X : Type*} [TopologicalSpace X]
    (transitive : Homogeneous X) {x : X} (isolated : IsOpen {x}) : DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro y
  obtain ⟨move,carries⟩ := transitive x y
  simpa only [image_singleton,carries] using move.isOpenMap _ isolated

theorem p364_l41 : ¬ Homogeneous (Beta ℕ) := by
  intro transitive
  have discrete := discreteOfHomogeneousIsolated transitive (problem_8_3_107 0)
  haveI := (example_14_1_1 (X := ℕ)).2 discrete
  exact _root_.not_finite ℕ
abbrev BetaNaturalsNotHomogeneous := p364_l41

private theorem isolatedZero : IsOpen ({ordinalZero} : Set W) := by
  have equality : ({ordinalZero} : Set W) = Subtype.val ⁻¹' Iic (0 : Ordinal.{0}) := by
    ext x
    change x = ordinalZero ↔ x.val ≤ 0
    constructor
    · rintro rfl
      exact le_rfl
    · exact fun below => Subtype.ext (le_antisymm below bot_le)
  rw [equality]
  exact (p387_l70 0).2.preimage continuous_subtype_val

theorem p364_l44 : ¬ Homogeneous W := by
  intro transitive
  haveI := discreteOfHomogeneousIsolated transitive isolatedZero
  haveI : Infinite W := not_finite_iff_infinite.mp fun _ => p339_l50.2.2 inferInstance
  exact problem_5_4_13 p340_l17
abbrev CountableOrdinalsNotHomogeneous := p364_l44

theorem p364_l44_a : ¬ Homogeneous W₊ := by
  have inclusion : IsOpenEmbedding includeOrdinal :=
    ⟨includeOrdinalEmbedding,by rw [includeOrdinalRange]; exact isOpen_compl_singleton⟩
  have isolated : IsOpen ({includeOrdinal ordinalZero} : Set W₊) := by
    simpa using inclusion.isOpenMap _ isolatedZero
  intro transitive
  haveI := discreteOfHomogeneousIsolated transitive isolated
  exact p340_l03 (isOpen_discrete _)
abbrev ClosedOrdinalsNotHomogeneous := p364_l44_a

private theorem localOrdinalMetrics (x : W) :
    ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ MetrizableSpace U := by
  have countable : (Iio (succ x.val)).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one,Cardinal.mk_Iio_ordinal,Cardinal.lift_lt_aleph_one]
    exact Cardinal.lt_omega_iff_card_lt.mp (nextOrdinal x).property
  let U : Set W := Subtype.val ⁻¹' Iio (succ x.val)
  have opened : IsOpen U := isOpen_Iio.preimage continuous_subtype_val
  have small : U.Countable := countable.preimage Subtype.val_injective.injOn
  haveI := small.to_subtype
  haveI := p339_l50.1
  haveI := opened.locallyCompactSpace
  haveI : PseudoMetrizableSpace U := problem_10_1_109_a
  exact ⟨U,opened,mem_Iio.mpr (lt_succ x.val),inferInstance⟩

theorem p366_l77 : LocallyCompactSpace W ∧ T4Space W ∧ CountablyCompactSpace W ∧
    SeqCompactSpace W ∧ FirstCountableTopology W ∧
    (∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ MetrizableSpace U) ∧ ¬ LindelofSpace W :=
  ⟨p339_l50.1,p383_l32,p340_l17,problem_14_5_11_a,problem_14_5_6,
    localOrdinalMetrics,problem_14_5_107⟩
abbrev LocallyMetrizableCountablyCompactOrdinalsNotLindelof := p366_l77

theorem p371_l66 : LocallyCompactSpace W ∧ T4Space W ∧ CountablyCompactSpace W ∧
    SeqCompactSpace W ∧ FirstCountableTopology W ∧
    (∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ MetrizableSpace U) ∧ ¬ RegularParacompact W :=
  ⟨p339_l50.1,p383_l32,p340_l17,problem_14_5_11_a,problem_14_5_6,
    localOrdinalMetrics,p341_l08⟩
abbrev LocallyMetrizableCountablyCompactOrdinalsNotParacompact := p371_l66

theorem p378_l68 : LocallyCompactSpace W ∧ T4Space W ∧ CountablyCompactSpace W ∧
    SeqCompactSpace W ∧ FirstCountableTopology W ∧
    (∀ x : W, ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ MetrizableSpace U) ∧ ¬ PseudoMetrizableSpace W :=
  ⟨p339_l50.1,p383_l32,p340_l17,problem_14_5_11_a,problem_14_5_6,
    localOrdinalMetrics,fun _ => p340_l24_a inferInstance⟩
abbrev LocallyMetrizableCountablyCompactOrdinalsNotPseudometrizable := p378_l68

end Wilansky.TopologyForAnalysis.Appendix
