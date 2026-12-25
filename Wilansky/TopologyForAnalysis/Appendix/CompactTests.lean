import Wilansky.TopologyForAnalysis.Chapter08.CompactTests
import Wilansky.TopologyForAnalysis.Chapter08.Hemicompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology TopologicalSpace Chapter04 Chapter05 Chapter08
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem p361_l55 [CompactSpace X] (small : Pseudofinite X) : Finite X :=
  finite_univ_iff.mp (small univ isCompact_univ)
abbrev CompactPseudofiniteIsFinite := @p361_l55

theorem p363_l13 [CompactSpace X] : Hemicompact X := by
  refine ⟨{univ},countable_singleton _,?_,fun K _ => ⟨univ,rfl,subset_univ K⟩⟩
  rintro K member
  rw [mem_singleton_iff.mp member]
  exact ⟨isClosed_univ,isCompact_univ⟩
abbrev CompactSpacesHemicompact := @p363_l13

theorem p363_l40 [Countable X] (small : Pseudofinite X) : Hemicompact X := by
  let tests : Set (Set X) := {K | IsClosed K ∧ IsCompact K}
  refine ⟨tests,?_,Subset.rfl,fun K valid => ⟨K,valid,Subset.rfl⟩⟩
  apply (countable_setOf_finite_subset (countable_univ : (univ : Set X).Countable)).mono
  intro K valid
  exact ⟨small K valid.2,subset_univ K⟩
abbrev CountablePseudofiniteSpacesHemicompact := @p363_l40

theorem p373_l34 [DiscreteTopology X] : Pseudofinite X :=
  fun _ compact => isCompact_iff_finite.mp compact
abbrev DiscreteSpacesPseudofinite := @p373_l34

theorem p363_l07 [Countable X] [DiscreteTopology X] : Hemicompact X :=
  p363_l40 p373_l34
abbrev CountableDiscreteHemicompact := @p363_l07

theorem p363_l60 : Hemicompact ℕ := p363_l07
abbrev NaturalsHemicompact := p363_l60

theorem p363_l10 (hemi : Hemicompact X) {S : Set X} (closed : IsClosed S) :
    Hemicompact S := by
  obtain ⟨family,small,valid,dominates⟩ := hemi
  refine ⟨(fun K => (Subtype.val : S → X) ⁻¹' K) '' family,small.image _,?_,?_⟩
  · rintro _ ⟨K,member,rfl⟩
    exact ⟨(valid member).1.preimage continuous_subtype_val,
      closed.isClosedEmbedding_subtypeVal.isCompact_preimage (valid member).2⟩
  · intro K both
    obtain ⟨L,member,covers⟩ := dominates (Subtype.val '' K)
      ⟨closed.isClosedMap_subtype_val K both.1,both.2.image continuous_subtype_val⟩
    exact ⟨_,mem_image_of_mem _ member,fun _ inside => covers (mem_image_of_mem _ inside)⟩
abbrev HemicompactnessOnClosedSubspaces := @p363_l10

theorem p363_l41 : @Hemicompact RationalCopy ⊥ ∧ ¬ Hemicompact RationalCopy := by
  refine ⟨?_,RationalLineSigmaCompactNotHemicompact.2⟩
  haveI : Countable RationalCopy := (countable_range ((↑) : ℚ → ℝ)).to_subtype
  letI : TopologicalSpace RationalCopy := ⊥
  letI : DiscreteTopology RationalCopy := ⟨rfl⟩
  exact p363_l07
abbrev RationalCoarseningLosesHemicompactness := p363_l41

theorem p363_l11 : @Hemicompact RationalCopy ⊥ ∧
    Continuous[⊥,inferInstance] (id : RationalCopy → RationalCopy) ∧
    Function.Surjective (id : RationalCopy → RationalCopy) ∧ ¬ Hemicompact RationalCopy :=
  ⟨p363_l41.1,continuous_id_of_le bot_le,Function.surjective_id,p363_l41.2⟩
abbrev HemicompactSurjectionWithNonhemicompactImage := p363_l11

theorem p365_l29 [CompactlyCoherentSpace X] {q : X → Y}
    (quotient : IsQuotientMap q) : CompactlyCoherentSpace Y := by
  apply CompactlyCoherentSpace.of_isOpen
  intro U test
  apply quotient.isCoinducing.isOpen_preimage.mp
  apply CompactlyCoherentSpace.isOpen_iff.mpr
  intro K compact
  let restrict : K → q '' K := fun x => ⟨q x,mem_image_of_mem q x.property⟩
  have regular : Continuous restrict :=
    (quotient.continuous.comp continuous_subtype_val).subtype_mk _
  exact (test _ (compact.image quotient.continuous)).preimage regular
abbrev QuotientPreservesCompactCoherence := @p365_l29

private theorem pullCompactTest [CompactlyCoherentSpace X] {f : X → Y} (regular : Continuous f)
    {U : Set Y} (test : ∀ K : Set Y, IsCompact K → IsOpen ((Subtype.val : K → Y) ⁻¹' U)) :
    IsOpen (f ⁻¹' U) := by
  apply CompactlyCoherentSpace.isOpen_iff.mpr
  intro K compact
  let restricted : K → f '' K := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have continuous : Continuous restricted :=
    (regular.comp continuous_subtype_val).subtype_mk _
  exact (test _ (compact.image regular)).preimage continuous

theorem p365_l19 [CompactlyCoherentSpace X] {S : Set X} (closed : IsClosed S) :
    CompactlyCoherentSpace S := by
  apply CompactlyCoherentSpace.of_isClosed
  intro A test
  apply closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
  apply (CompactlyCoherentSpace.isClosed_iff _).mpr
  intro K compact
  let F := (Subtype.val : K → X) ⁻¹' S
  have closedF : IsClosed F := closed.preimage continuous_subtype_val
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  haveI : CompactSpace F := isCompact_iff_compactSpace.mp closedF.isCompact
  let inclusion : F → S := fun x => ⟨x.val.val,x.property⟩
  have regular : Continuous inclusion :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have imageClosed : IsClosed (inclusion ⁻¹' A) := by
    rw [← isOpen_compl_iff,← preimage_compl]
    apply pullCompactTest regular
    intro L small
    rw [preimage_compl]
    exact (test L small).isOpen_compl
  convert closedF.isClosedMap_subtype_val _ imageClosed using 1
  ext x
  constructor
  · rintro ⟨y,inside,equal⟩
    have member : x ∈ F := show x.val ∈ S from equal ▸ y.property
    refine ⟨⟨x,member⟩,?_,rfl⟩
    change inclusion ⟨x,member⟩ ∈ A
    rwa [show inclusion ⟨x,member⟩ = y from Subtype.ext equal.symm]
  · rintro ⟨y,inside,rfl⟩
    exact ⟨inclusion y,inside,rfl⟩
abbrev ClosedSubspacesPassCompactTests := @p365_l19

theorem p386_l43 [CompactlyCoherentSpace X] (localTests : ∀ K : Set X, IsCompact K →
    LocallyCompactSpace K) {S : Set X} (opened : IsOpen S) : CompactlyCoherentSpace S := by
  apply CompactlyCoherentSpace.of_isOpen
  intro U test
  apply opened.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
  apply CompactlyCoherentSpace.isOpen_iff.mpr
  intro K compact
  let V := (Subtype.val : K → X) ⁻¹' S
  have openV : IsOpen V := opened.preimage continuous_subtype_val
  haveI := localTests K compact
  haveI : LocallyCompactSpace V := openV.locallyCompactSpace
  let inclusion : V → S := fun x => ⟨x.val.val,x.property⟩
  have regular : Continuous inclusion :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  convert openV.isOpenMap_subtype_val _ (pullCompactTest regular test) using 1
  ext x
  constructor
  · rintro ⟨y,inside,equal⟩
    have member : x ∈ V := show x.val ∈ S from equal ▸ y.property
    refine ⟨⟨x,member⟩,?_,rfl⟩
    change inclusion ⟨x,member⟩ ∈ U
    rwa [show inclusion ⟨x,member⟩ = y from Subtype.ext equal.symm]
  · rintro ⟨y,inside,rfl⟩
    exact ⟨inclusion y,inside,rfl⟩
abbrev OpenSubspacesFromLocallyCompactTests := @p386_l43

theorem p365_l21 [CompactlyCoherentSpace X] [T2Space X] {S : Set X} (opened : IsOpen S) :
    CompactlyCoherentSpace S := by
  refine p386_l43 (fun K compact => ?_) opened
  haveI := isCompact_iff_compactSpace.mp compact
  infer_instance
abbrev OpenHausdorffSubspacesPassCompactTests := @p365_l21

theorem p365_l32 [SequentialSpace X] [T2Space X] : CompactlyCoherentSpace X :=
  inferInstance
abbrev SequentialHausdorffCompactCoherence := @p365_l32

theorem p365_l33 [T2Space X] [T2Space Y] [FirstCountableTopology X]
    [FirstCountableTopology Y] : CompactlyCoherentSpace (X × Y) := inferInstance
abbrev FirstCountableHausdorffPairCompactCoherence := @p365_l33

theorem p365_l89 {fine coarse : TopologicalSpace X} (refines : fine ≤ coarse)
    (closed : @CompactSetsClosed X coarse) : @CompactSetsClosed X fine := by
  intro K compact
  have oldCompact : @IsCompact X coarse K := by
    simpa only [image_id] using @IsCompact.image X X fine coarse K id compact
      (continuous_id_of_le refines)
  exact (closed K oldCompact).mono refines
abbrev RefinementPreservesClosedCompactSets := @p365_l89

theorem p387_l75 [CompactSpace X] (failure : ¬ T2Space X) :
    IsCompact (diagonal X) ∧ ¬ IsClosed (diagonal X) :=
  ⟨isCompact_diagonal,mt t2_iff_isClosed_diagonal.mpr failure⟩
abbrev NonHausdorffCompactDiagonalObstruction := @p387_l75

theorem p365_l92 : ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSetsClosed X ∧ ¬ CompactSetsClosed (X × X) := by
  obtain ⟨closed,compact,failure⟩ := problem_8_1_205
  obtain ⟨small,notClosed⟩ := p387_l75 failure
  exact ⟨OnePoint RationalCopy,inferInstance,closed,fun square => notClosed (square _ small)⟩
abbrev ClosedCompactSetsNeedNotSurviveSquaring := p365_l92

universe u v

def p386_l28 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] (f : X → Y),
    (∀ K : Set X, IsClosed K → IsCompact K → ContinuousOn f K) → Continuous f
abbrev ClosedCompactContinuityTest := @p386_l28.{u,v}

theorem p365_l17_counterexample {A : Type u} [TopologicalSpace A]
    (test : ClosedCompactContinuityTest.{u,u} A) : CompactlyCoherentSpace A := by
  have cont : Continuous (CompactCoherentification.mk A) :=
    test _ fun _ _ compact => CompactCoherentification.continuousOn_isCompact_mk compact
  apply CompactlyCoherentSpace.of_isOpen
  intro U traces
  have opened : IsOpen (CompactCoherentification.mk A '' U) := by
    rw [CompactCoherentification.isOpen_iff,Equiv.preimage_image]
    exact traces
  simpa only [Equiv.preimage_image] using opened.preimage cont
abbrev UnrestrictedClosedCompactTestForcesCompactCoherence := @p365_l17_counterexample

theorem p365_l57_counterexample : @Pseudofinite Bool ⊤ ∧
    ¬ @DiscreteTopology Bool ⊤ ∧ @CompactlyCoherentSpace Bool ⊤ := by
  letI : TopologicalSpace Bool := ⊤
  refine ⟨fun S _ => S.toFinite,?_,inferInstance⟩
  intro discrete
  have full := ((isOpen_top_iff _).mp (isOpen_discrete ({true} : Set Bool))).resolve_left
    (singleton_ne_empty true)
  exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [full]; trivial)
abbrev TwoIndistinguishablePointsPassCompactTests := p365_l57_counterexample

theorem p365_l57_corrected [T1Space X] (small : Pseudofinite X)
    (nondiscrete : ¬ DiscreteTopology X) : ¬ CompactlyCoherentSpace X :=
  fun _ => nondiscrete (problem_8_1_115_a small)
abbrev NondiscretePseudofiniteWithClosedPointsFailsCompactTests := @p365_l57_corrected

theorem p388_l05 [T2Space X] [FrechetUrysohnSpace X] (S : Set X) :
    CompactlyCoherentSpace S := inferInstance
abbrev FrechetHausdorffSubspacesPassCompactTests := @p388_l05

end Wilansky.TopologyForAnalysis.Appendix
