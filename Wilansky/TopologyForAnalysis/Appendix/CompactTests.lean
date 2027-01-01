import Wilansky.TopologyForAnalysis.Chapter08.CechComplete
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

theorem p386_l40 [LocallyCompactSpace X] [T2Space X] {q : X → Y}
    (quotient : IsQuotientMap q) {S : Set Y} (part : IsOpen S ∨ IsClosed S) :
    LocallyCompactSpace ↥(q ⁻¹' S) ∧
      IsQuotientMap (fun x : ↥(q ⁻¹' S) => (⟨q x.val,x.property⟩ : S)) ∧
      CompactlyCoherentSpace S := by
  let r : ↥(q ⁻¹' S) → S := fun x => ⟨q x.val,x.property⟩
  have regular : Continuous r := (quotient.continuous.comp continuous_subtype_val).subtype_mk _
  have onto : Function.Surjective r := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := quotient.surjective y
    exact ⟨⟨x,hy⟩,rfl⟩
  have trace (A : Set S) :
      q ⁻¹' (Subtype.val '' A) = Subtype.val '' (r ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨y,hit,equal⟩
      have member : q x ∈ S := equal ▸ y.property
      refine ⟨⟨x,member⟩,?_,rfl⟩
      change r ⟨x,member⟩ ∈ A
      rwa [show r ⟨x,member⟩ = y from Subtype.ext equal.symm]
    · rintro ⟨z,hit,rfl⟩
      exact ⟨r z,hit,rfl⟩
  have restricted : LocallyCompactSpace ↥(q ⁻¹' S) ∧ IsQuotientMap r := by
    rcases part with opened | closed
    · have openSource := opened.preimage quotient.continuous
      refine ⟨theorem_5_4_12 openSource,⟨isCoinducing_iff.mpr fun A =>
        ⟨fun hit => ?_,fun h => h.preimage regular⟩,onto⟩⟩
      apply opened.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen.mpr
      apply quotient.isCoinducing.isOpen_preimage.mp
      rw [trace]
      exact openSource.isOpenMap_subtype_val _ hit
    · have closedSource := closed.preimage quotient.continuous
      refine ⟨problem_5_4_3 closedSource,⟨isCoinducing_iff_isClosed.mpr fun A =>
        ⟨fun hit => ?_,fun h => h.preimage regular⟩,onto⟩⟩
      apply closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
      apply quotient.isCoinducing.isClosed_preimage.mp
      rw [trace]
      exact closedSource.isClosedMap_subtype_val _ hit
  haveI := restricted.1
  exact ⟨restricted.1,restricted.2,p365_l29 restricted.2⟩
abbrev RestrictLocallyCompactQuotientToOpenOrClosedPart := @p386_l40

open Filter in
theorem p365_l08 (complete : CechComplete X) : CompactlyCoherentSpace X := by
  obtain ⟨K,top,compact,separated,e,embedding,delta⟩ := complete
  letI : CompactSpace K := compact
  letI : T2Space K := separated
  apply CompactlyCoherentSpace.of_isClosed
  intro S test
  have trace (F : Set K) (closed : IsClosed F) (inside : F ⊆ range e) :
      IsClosed (F ∩ e '' S) := by
    have small := embedding.isInducing.isCompact_preimage' closed.isCompact inside
    haveI := isCompact_iff_compactSpace.mp small
    have equal : F ∩ e '' S =
        (e ∘ Subtype.val) '' ((Subtype.val : ↥(e ⁻¹' F) → X) ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨member,x,hit,rfl⟩
        exact ⟨⟨x,member⟩,hit,rfl⟩
      · rintro ⟨x,hit,rfl⟩
        exact ⟨x.property,x.val,hit,rfl⟩
    rw [equal]
    exact ((test _ small).isCompact.image (embedding.continuous.comp continuous_subtype_val)).isClosed
  apply closure_subset_iff_isClosed.mp
  intro x adherent
  by_contra outside
  rw [embedding.closure_eq_preimage_closure_image,mem_preimage] at adherent
  obtain ⟨U,opened,description⟩ := delta.eq_iInter_nat
  have hit : e x ∈ ⋂ n, U n := description ▸ mem_range_self x
  choose F near closed smaller using fun n =>
    exists_mem_nhds_isClosed_subset ((opened n).mem_nhds (mem_iInter.mp hit n))
  have core : (⋂ n, F n) ⊆ range e := by
    rw [description]
    exact iInter_mono smaller
  have missing : e x ∉ (⋂ n, F n) ∩ e '' S := fun h =>
    outside ((embedding.injective.mem_set_image).mp h.2)
  obtain ⟨W,around,closedW,away⟩ := exists_mem_nhds_isClosed_subset
    ((trace _ (isClosed_iInter closed) core).isOpen_compl.mem_nhds missing)
  -- All cluster points lie in the compact core; the finite prefixes add only original points.
  have select (n : ℕ) : ∃ y ∈ e '' S, y ∈ W ∧ ∀ i ≤ n, y ∈ F i := by
    have nbhd : (⋂ i ∈ Finset.range (n+1), F i) ∈ 𝓝 (e x) :=
      (biInter_finset_mem _).mpr fun i _ => near i
    obtain ⟨y,⟨inW,all⟩,member⟩ := mem_closure_iff_nhds.mp adherent _ (inter_mem around nbhd)
    exact ⟨y,member,inW,fun i le => mem_iInter₂.mp all i (Finset.mem_range.mpr (Nat.lt_succ_of_le le))⟩
  choose u member inW tail using select
  have original : closure (range u) ⊆ range e := by
    intro y limit
    by_contra absent
    apply absent
    apply core
    refine mem_iInter.mpr fun i => ?_
    have bound : range u ⊆ F i ∪ u '' Iio i := by
      rintro _ ⟨n,rfl⟩
      rcases le_or_gt i n with le | lt
      · exact Or.inl (tail n i le)
      · exact Or.inr ⟨n,lt,rfl⟩
    have alt : y ∈ F i ∨ y ∈ u '' Iio i :=
      closure_minimal bound ((closed i).union ((finite_Iio i).image u).isClosed) limit
    exact alt.resolve_right fun ⟨n,_,eq⟩ => absent (eq ▸ image_subset_range _ _ (member n))
  obtain ⟨z,cluster⟩ := exists_clusterPt_of_compactSpace (map u atTop)
  have inCore : z ∈ ⋂ i, F i := mem_iInter.mpr fun i =>
    (closed i).mem_of_mapClusterPt (show MapClusterPt z atTop u from cluster)
      ((eventually_ge_atTop i).mono fun n le => tail n i le)
  have inTrace := (trace _ isClosed_closure original).mem_of_mapClusterPt
    (show MapClusterPt z atTop u from cluster)
    (.of_forall fun n => ⟨subset_closure (mem_range_self n),member n⟩)
  exact away (closedW.mem_of_mapClusterPt (show MapClusterPt z atTop u from cluster)
    (.of_forall inW)) ⟨inCore,inTrace.2⟩
abbrev CechCompleteSpacesPassCompactTests := @p365_l08

private theorem pullCompactTest [CompactlyCoherentSpace X] {f : X → Y} (regular : Continuous f)
    {U : Set Y} (test : ∀ K : Set Y, IsCompact K → IsOpen ((Subtype.val : K → Y) ⁻¹' U)) :
    IsOpen (f ⁻¹' U) := by
  apply CompactlyCoherentSpace.isOpen_iff.mpr
  intro K compact
  let restricted : K → f '' K := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have continuous : Continuous restricted :=
    (regular.comp continuous_subtype_val).subtype_mk _
  exact (test _ (compact.image regular)).preimage continuous

theorem p365_l35 [CompactlyCoherentSpace X] [T2Space X] [LocallyCompactSpace Y] [T2Space Y] :
    CompactlyCoherentSpace (X × Y) := by
  apply CompactlyCoherentSpace.of_isOpen
  intro U test
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,y⟩ member
  have slice : IsOpen {b : Y | (x,b) ∈ U} :=
    pullCompactTest (f := fun b => (x,b)) (continuous_const.prodMk continuous_id) test
  obtain ⟨L,compact,near,inside⟩ := exists_compact_subset slice member
  haveI := isCompact_iff_compactSpace.mp compact
  let V := {a : X | ∀ b : L, (a,b.val) ∈ U}
  have opened : IsOpen V := by
    apply CompactlyCoherentSpace.isOpen_iff.mpr
    intro K small
    haveI := isCompact_iff_compactSpace.mp small
    let pair : K × L → X × Y := fun p => (p.1.val,p.2.val)
    have regular : Continuous pair := (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
    have bad : IsClosed (Prod.fst '' (pair ⁻¹' U)ᶜ) :=
      isClosedMap_fst_of_compactSpace _ (pullCompactTest regular test).isClosed_compl
    have equal : (Subtype.val : K → X) ⁻¹' V = (Prod.fst '' (pair ⁻¹' U)ᶜ)ᶜ := by
      ext a
      constructor
      · rintro all ⟨⟨c,b⟩,outside,same⟩
        change c = a at same
        subst c
        exact outside (all b)
      · intro avoids b
        by_contra outside
        exact avoids ⟨(a,b),outside,rfl⟩
    rw [equal]
    exact bad.isOpen_compl
  have contains : x ∈ V := fun b => inside b.property
  exact Filter.mem_of_superset ((opened.prod isOpen_interior).mem_nhds
    (show (x,y) ∈ V ×ˢ interior L from ⟨contains,near⟩))
    fun p h => h.1 ⟨p.2,interior_subset h.2⟩
abbrev HausdorffKSpaceTimesLocallyCompactHausdorff := @p365_l35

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

-- `[T2Space Z]` added because of Errata Wilansky-113.
theorem p386_l38_corrected {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CompactlyCoherentSpace Z] :
    ∃ (A : Type u) (_ : TopologicalSpace A), LocallyCompactSpace A ∧ T2Space A ∧
      ∃ q : A → Z, IsQuotientMap q := by
  let pieces := {K : Set Z // IsCompact K}
  let A := Σ K : pieces, ↥K.val
  let q : A → Z := fun p => p.2.val
  have locally : LocallyCompactSpace A := by
    constructor
    rintro ⟨K,x⟩ U near
    haveI : CompactSpace ↥K.val := isCompact_iff_compactSpace.mp K.property
    have chart := continuous_sigmaMk («σ» := fun L : pieces => ↥L.val) (i := K)
    have opened := isOpenMap_sigmaMk («σ» := fun L : pieces => ↥L.val) (i := K)
    obtain ⟨L,around,inside,small⟩ := local_compact_nhds (chart.continuousAt near)
    exact ⟨_,opened.image_mem_nhds around,image_subset_iff.mpr inside,small.image chart⟩
  have regular : Continuous q := continuous_sigma_iff.mpr fun _ => continuous_subtype_val
  refine ⟨A,inferInstance,locally,inferInstance,q,⟨isCoinducing_iff.mpr fun U =>
    ⟨fun opened => ?_,fun h => h.preimage regular⟩,?_⟩⟩
  · exact CompactlyCoherentSpace.isOpen_iff.mpr fun K small =>
      isOpen_sigma_iff.mp opened ⟨K,small⟩
  · intro z
    exact ⟨⟨⟨{z},isCompact_singleton⟩,⟨z,rfl⟩⟩,rfl⟩
abbrev HausdorffKSpaceAsQuotientOfCompactSummands := @p386_l38_corrected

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

-- `[T1Space X]` added because of Errata Wilansky-099.
theorem p365_l57_corrected [T1Space X] (small : Pseudofinite X)
    (nondiscrete : ¬ DiscreteTopology X) : ¬ CompactlyCoherentSpace X :=
  fun _ => nondiscrete (problem_8_1_115_a small)
abbrev NondiscretePseudofiniteWithClosedPointsFailsCompactTests := @p365_l57_corrected

theorem p388_l05 [T2Space X] [FrechetUrysohnSpace X] (S : Set X) :
    CompactlyCoherentSpace S := inferInstance
abbrev FrechetHausdorffSubspacesPassCompactTests := @p388_l05

end Wilansky.TopologyForAnalysis.Appendix
