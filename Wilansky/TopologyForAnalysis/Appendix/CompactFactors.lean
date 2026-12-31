import Wilansky.TopologyForAnalysis.Appendix.CoverConsequences
import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Chapter06.Products
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter08.BetaSubsets
import Wilansky.TopologyForAnalysis.Chapter08.NaturalRemainder
import Wilansky.TopologyForAnalysis.Chapter14.OpenClosures
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Homeomorph.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter03 Chapter04 Chapter05 Chapter08 Chapter10 Chapter14
variable {X Y : Type*} [topology : TopologicalSpace X] [TopologicalSpace Y]

theorem p355_l88 {basis : Set (Set X)} (generates : topology = generateFrom basis)
    (reduces : ∀ cover ⊆ basis, ⋃₀ cover = univ →
      ∃ part ⊆ cover, part.Finite ∧ ⋃₀ part = univ) : CompactSpace X :=
  compactSpace_generateFrom generates reduces
abbrev CompactnessBySubbasicCovers := @p355_l88

theorem p366_l99 : ∃ B : Set (Set (ℝ → ℕ)), Subbase B ∧
    (∀ cover ⊆ B, ⋃₀ cover = univ →
      ∃ part ⊆ cover, part.Countable ∧ ⋃₀ part = univ) ∧ ¬ LindelofSpace (ℝ → ℕ) := by
  let strip (i : ℝ) (n : ℕ) := {f : ℝ → ℕ | f i = n}
  let B := {U | ∃ i n, U = strip i n}
  refine ⟨B,(theorem_2_6_3 B).mpr ⟨?_,?_⟩,?_,fun _ =>
    Chapter06.problem_6_7_202 (theorem_5_3_5 (X := ℝ → ℕ)).1⟩
  · rintro _ ⟨i,n,rfl⟩
    have evaluation : Continuous (fun f : ℝ → ℕ => f i) := continuous_apply i
    exact (isOpen_discrete ({n} : Set ℕ)).preimage evaluation
  · intro f U near
    obtain ⟨S,finite,inside⟩ := Chapter06.p119_l36 near
    refine ⟨(fun i => strip i (f i)) '' S,finite.image _,?_,mem_sInter.mpr ?_,?_⟩
    · rintro _ ⟨i,_,rfl⟩
      exact ⟨i,f i,rfl⟩
    · rintro _ ⟨i,_,rfl⟩
      rfl
    · exact fun g hit => inside g fun i member =>
        mem_sInter.mp hit _ (mem_image_of_mem (fun j => strip j (f j)) member)
  · intro cover basic covers
    -- Otherwise the omitted values, chosen independently, avoid the entire cover.
    have full : ∃ i, ∀ n, strip i n ∈ cover := by
      by_contra! missing
      choose f avoids using missing
      obtain ⟨U,member,hit⟩ := mem_sUnion.mp (show f ∈ ⋃₀ cover by rw [covers]; trivial)
      obtain ⟨i,n,rfl⟩ := basic member
      exact avoids i ((show f i = n from hit).symm ▸ member)
    obtain ⟨i,allValues⟩ := full
    exact ⟨range (strip i),range_subset_iff.mpr allValues,countable_range _,
      eq_univ_of_forall fun f => mem_sUnion.mpr ⟨_,mem_range_self (f := strip i) (f i),rfl⟩⟩
abbrev CountableSubbasicReductionWithoutLindelof := p366_l99

theorem p371_l37 [CompactSpace Y] [T2Space Y] (paracompact : RegularParacompact X) :
    RegularParacompact (X × Y) := by
  obtain ⟨regular, refinements⟩ := paracompact
  exact ⟨inferInstance, inferInstance⟩
abbrev RegularParacompactTimesCompactHausdorff := @p371_l37

theorem p371_l35 {M : Type*} [MetricSpace M] [CompactSpace Y] [T2Space Y] :
    RegularParacompact (M × Y) := p371_l37 p338_l24
abbrev MetricTimesCompactHausdorffParacompact := @p371_l35

theorem p371_l32 {ι : Type*} (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [metric : ∀ i, MetrizableSpace (spaces i)]
    (few : {i | ¬ CompactSpace (spaces i)}.Countable) : RegularParacompact (∀ i, spaces i) := by
  classical
  let exceptional := fun i => ¬ CompactSpace (spaces i)
  let split := Homeomorph.piEquivPiSubtypeProd exceptional spaces
  haveI : Countable {i // exceptional i} := few.to_subtype
  haveI : ∀ i : {i // exceptional i}, MetrizableSpace (spaces i.val) := fun i => metric i.val
  haveI : ∀ i : {i // ¬ exceptional i}, CompactSpace (spaces i.val) :=
    fun i => not_not.mp i.property
  haveI : ∀ i : {i // ¬ exceptional i}, T2Space (spaces i.val) := fun i => inferInstance
  haveI : MetrizableSpace (∀ i : {i // exceptional i}, spaces i.val) :=
    Chapter06.theorem_6_4_2_b (A := fun i : {i // exceptional i} => spaces i.val)
  have product : RegularParacompact ((∀ i : {i // exceptional i}, spaces i.val) ×
      (∀ i : {i // ¬ exceptional i}, spaces i.val)) := by
    letI := metrizableSpaceMetric (∀ i : {i // exceptional i}, spaces i.val)
    exact p371_l35
  haveI := product.1
  exact ⟨split.isEmbedding.isInducing.regularSpace,split.paracompactSpace_iff.mpr product.2⟩
abbrev MetrizableFactorsWithCountablyManyNoncompactParacompact := @p371_l32

theorem p383_l20 [T2Space X] [CompactSpace Y] [T2Space Y]
    (paracompact : RegularParacompact X) : T4Space (X × Y) := by
  obtain ⟨regular, refinements⟩ := p371_l37 (Y := Y) paracompact
  infer_instance
abbrev HausdorffParacompactTimesCompactHausdorffNormal := @p383_l20

private theorem closedSecondProjection [CountablyCompactSpace X] [FirstCountableTopology Y] :
    IsClosedMap (Prod.snd : X × Y → Y) := by
  intro A closed
  apply isSeqClosed_iff_isClosed.mp
  intro u y inside converges
  have lift (n : ℕ) : ∃ x, (x,u n) ∈ A := by
    obtain ⟨⟨x,z⟩,hit,eq⟩ := inside n
    change z = u n at eq
    subst z
    exact ⟨x,hit⟩
  choose v member using lift
  obtain ⟨x,cluster⟩ := Chapter07.theorem_7_1_2_ii.mp (inferInstance : CountablyCompactSpace X) v
  have joint : MapClusterPt (x,y) atTop (fun n => (v n,u n)) := by
    apply mapClusterPt_iff_frequently.mpr
    intro N near
    obtain ⟨U,first,V,second,small⟩ := mem_nhds_prod_iff.mp near
    exact ((mapClusterPt_iff_frequently.mp cluster U first).and_eventually
      (converges.eventually (eventually_mem_set.mpr second))).mono fun _ both => small both
  exact ⟨(x,y),closed.mem_of_mapClusterPt joint (.of_forall member),rfl⟩

theorem p383_l24 [CountablyCompactSpace X] [T4Space X] [FirstCountableTopology Y]
    [T2Space Y] (para : RegularParacompact Y) : T4Space (X × Y) := by
  obtain ⟨regular,refinements⟩ := para
  refine @T4Space.mk _ _ inferInstance ⟨?_⟩
  intro A B left right apart
  -- A closed projection lets the two separating opens for a fibre
  -- continue to work on all fibres in a neighborhood of its index.
  have tube (F : Set (X × Y)) (closed : IsClosed F) (y : Y) (U : Set X)
      (opened : IsOpen U) (contains : ∀ x, (x,y) ∈ F → x ∈ U) :
      ∀ᶠ z in 𝓝 y, ∀ x, (x,z) ∈ F → x ∈ U := by
    have bad := closedSecondProjection _ (closed.inter (opened.isClosed_compl.preimage continuous_fst))
    have miss : y ∉ Prod.snd '' (F ∩ Prod.fst ⁻¹' Uᶜ) := by
      rintro ⟨⟨x,z⟩,⟨hit,outside⟩,eq⟩
      change z = y at eq
      subst z
      exact outside (contains x hit)
    filter_upwards [bad.isOpen_compl.mem_nhds miss] with z good
    exact fun x hit => Classical.byContradiction fun outside => good ⟨(x,z),⟨hit,outside⟩,rfl⟩
  have boxes (y : Y) : ∃ U : Set X, IsOpen U ∧ ∃ W ∈ 𝓝 y, IsClosed W ∧
      ∀ z ∈ W, (∀ x, (x,z) ∈ A → x ∈ U) ∧ (∀ x, (x,z) ∈ B → x ∉ closure U) := by
    let f := fun x : X => (x,y)
    have cont : Continuous f := continuous_id.prodMk continuous_const
    obtain ⟨U,V,openU,openV,inU,inV,away⟩ :=
      normal_separation (left.preimage cont) (right.preimage cont) (apart.preimage f)
    obtain ⟨W,near,sealed,inside⟩ := exists_mem_nhds_isClosed_subset
      ((tube A left y U openU (fun _ h => inU h)).and
       (tube B right y V openV (fun _ h => inV h)))
    refine ⟨U,openU,W,near,sealed,fun z hit => ⟨(inside hit).1,fun x h member => ?_⟩⟩
    exact disjoint_left.mp (away.closure_left openV) member ((inside hit).2 x h)
  choose U opened W near sealed controls using boxes
  obtain ⟨V,openV,full,finite,smaller⟩ := precise_refinement (fun y => interior (W y))
    (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun y =>
      ⟨y,mem_interior_iff_mem_nhds.mpr (near y)⟩)
  let G := ⋃ y, U y ×ˢ V y
  refine ⟨G,(closure G)ᶜ,isOpen_iUnion (fun y => (opened y).prod (openV y)),
    isClosed_closure.isOpen_compl,?_,?_,disjoint_left.mpr fun _ h miss => miss (subset_closure h)⟩
  · rintro ⟨x,z⟩ h
    obtain ⟨y,hit⟩ := iUnion_eq_univ_iff.mp full z
    exact mem_iUnion.mpr ⟨y,(controls y z (interior_subset (smaller y hit))).1 x h,hit⟩
  rintro ⟨x,z⟩ h member
  change (x,z) ∈ closure (⋃ y, U y ×ˢ V y) at member
  rw [(finite.prod_left U).closure_iUnion] at member
  obtain ⟨y,hit⟩ := mem_iUnion.mp member
  rw [closure_prod_eq] at hit
  exact (controls y z (closure_minimal ((smaller y).trans interior_subset)
    (sealed y) hit.2)).2 x h hit.1
abbrev CountablyCompactNormalTimesFirstCountableParacompactNormal := @p383_l24

theorem p383_l18 {M : Type*} [MetricSpace M] [CompactSpace Y] [T2Space Y] :
    T4Space (M × Y) := p383_l20 p338_l24
abbrev MetricTimesCompactHausdorffNormal := @p383_l18

private theorem lindelofFromCountableTests {Z : Type*} [t : TopologicalSpace Z]
    {tests : Set (Set Z)} (few : tests.Countable) (finer : generateFrom tests ≤ t) :
    LindelofSpace Z := by
  letI : TopologicalSpace Z := generateFrom tests
  haveI : SecondCountableTopology Z := problem_5_3_6.mpr ⟨tests,few,rfl⟩
  exact @problem_5_3_8_b Z (generateFrom tests) t finer inferInstance

-- The basic rectangles give a network, not necessarily a compact-open basis.
theorem p366_l64 {M N : Type*} [MetricSpace M] [MetricSpace N]
    [SeparableSpace M] [SeparableSpace N] : LindelofSpace C(M,N) := by
  haveI := (theorem_5_3_1 M).mp inferInstance
  haveI := (theorem_5_3_1 N).mp inferInstance
  let test := fun (A : Set M) (B : Set N) => {g : C(M,N) | MapsTo g A B}
  let tests := image2 test (countableBasis M) (countableBasis N)
  have few : tests.Countable :=
    (countable_countableBasis M).image2 (countable_countableBasis N) test
  apply lindelofFromCountableTests few
  rw [ContinuousMap.compactOpen_eq]
  apply le_generateFrom
  rintro _ ⟨K,compact,U,opened,rfl⟩
  letI : TopologicalSpace C(M,N) := generateFrom tests
  apply isOpen_iff_forall_mem_open.mpr
  intro f hit
  have maps : MapsTo f K U := hit
  let pairs := {p : Set M × Set N | p.1 ∈ countableBasis M ∧ p.2 ∈ countableBasis N ∧
    MapsTo f p.1 p.2 ∧ p.2 ⊆ U}
  have cover : K ⊆ ⋃ p : pairs, p.val.1 := by
    intro x member
    obtain ⟨B,basicB,inside,small⟩ :=
      (isBasis_countableBasis N).exists_subset_of_mem_open (maps member) opened
    obtain ⟨A,basicA,around,sends⟩ := (isBasis_countableBasis M).exists_subset_of_mem_open
      (show x ∈ f ⁻¹' B from inside) ((isOpen_of_mem_countableBasis basicB).preimage f.continuous)
    exact mem_iUnion.mpr ⟨⟨(A,B),basicA,basicB,sends,small⟩,around⟩
  obtain ⟨F,covers⟩ := (show IsCompact K from compact).elim_finite_subcover
    (fun p : pairs => p.val.1) (fun p => isOpen_of_mem_countableBasis p.property.1) cover
  refine ⟨⋂ p ∈ F, test p.val.1 p.val.2,?_,isOpen_biInter_finset ?_,?_⟩
  · intro g all x member
    obtain ⟨p,chosen,inside⟩ := mem_iUnion₂.mp (covers member)
    have sends : MapsTo g p.val.1 p.val.2 := mem_iInter₂.mp all p chosen
    exact p.property.2.2.2 (sends inside)
  · intro p _
    exact isOpen_generateFrom_of_mem (mem_image2_of_mem p.property.1 p.property.2.1)
  · exact mem_iInter₂.mpr fun p _ => p.property.2.2.1
abbrev CompactOpenSeparableMetricLindelof := @p366_l64

theorem p371_l55 {M N : Type*} [MetricSpace M] [MetricSpace N]
    [SeparableSpace M] [SeparableSpace N] : RegularParacompact C(M,N) := by
  haveI : LindelofSpace C(M,N) := p366_l64
  exact p338_l26
abbrev CompactOpenSeparableMetricParacompact := @p371_l55

theorem p377_l23 {M : Type*} [MetricSpace M] [CompactSpace M] [SecondCountableTopology Y] :
    SecondCountableTopology C(M,Y) := inferInstance
abbrev CountableCompactOpenBasisFromCompactMetricSource := @p377_l23

theorem p379_l24 {M : Type*} [MetricSpace M] [CompactSpace M] :
    SeparableSpace C(M,ℝ) := inferInstance
abbrev CompactMetricRealFunctionsSeparable := @p379_l24

theorem p384_l08 (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] [ContinuousSMul ℝ E]
    {S : Set E} (small : TotallyBounded S) : TotallyBounded (convexHull ℝ S) :=
  totallyBounded_convexHull E small
abbrev ConvexHullPreservesTotalBoundedness := @p384_l08

-- CC in the key on printed page 330 is convex closure.
theorem p384_l08_closed (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] [ContinuousSMul ℝ E]
    {S : Set E} (small : TotallyBounded S) : TotallyBounded (closedConvexHull ℝ S) := by
  rw [closedConvexHull_eq_closure_convexHull]
  exact (p384_l08 E small).closure
abbrev ConvexClosurePreservesTotalBoundedness := @p384_l08_closed

theorem p354_l63 (E : Type*) [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [LocallyConvexSpace ℝ E] [ContinuousSMul ℝ E]
    [QuasiCompleteSpace ℝ E] {S : Set E} (compact : IsCompact S) :
    IsCompact (closedConvexHull ℝ S) := by
  have small := p384_l08_closed E compact.totallyBounded
  have complete := QuasiCompleteSpace.quasiComplete
    (small.isVonNBounded ℝ) isClosed_closedConvexHull
  exact small.isCompact_of_isComplete complete
abbrev CompactConvexClosureInBoundedlyCompleteSpace := @p354_l63

theorem p360_l38 [T2Space X] [ExtremallyDisconnected X] [FrechetUrysohnSpace X] :
    DiscreteTopology X :=
  discreteTopology_iff_forall_isClosed.mpr fun S =>
    isSeqClosed_iff_isClosed.mp (problem_14_1_3 S)
abbrev FrechetExtremallyDisconnectedHausdorffIsDiscrete := @p360_l38

theorem p361_l47 [Countable X] [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] :
    Finite X :=
  finite_univ_iff.mp ((problem_14_1_107 _ isCompact_univ).resolve_right
    (fun uncountable => uncountable countable_univ))
abbrev CountableCompactExtremallyDisconnectedHausdorffFinite := @p361_l47

theorem p363_l67 {z : Beta ℕ} (outside : z ∉ range eta) : Hemicompact (AddedNaturalPoint z) := by
  haveI := (problem_8_3_103_count z).to_subtype
  exact p363_l40 (problem_8_3_103_b outside)
abbrev AddingOneRemainderPointToNaturalsGivesHemicompactSpace := @p363_l67

theorem p362_l43 {z : Beta ℕ} (outside : z ∉ range eta) :
    Countable (AddedNaturalPoint z) ∧ T4Space (AddedNaturalPoint z) ∧
      Pseudofinite (AddedNaturalPoint z) ∧ (∀ x : AddedNaturalPoint z, IsGδ {x}) ∧
      ¬ FirstCountableTopology (AddedNaturalPoint z) := by
  haveI := (problem_8_3_103_count z).to_subtype
  haveI := problem_8_3_102 outside
  exact ⟨inferInstance, inferInstance, problem_8_3_103_b outside,
    fun x => by simpa using (Set.to_countable ({x}ᶜ : Set (AddedNaturalPoint z))).isGδ_compl,
    fun countable => problem_8_3_103_a outside (countable.nhds_generated_countable _)⟩
abbrev PseudofiniteCountableNormalWithGDeltaPointsNotFirstCountable := @p362_l43

theorem p362_l45 {z : Beta ℕ} (outside : z ∉ range eta) :
    Countable (AddedNaturalPoint z) ∧ T4Space (AddedNaturalPoint z) ∧
      (∀ S : Set (AddedNaturalPoint z), IsGδ S) ∧ ¬ FirstCountableTopology (AddedNaturalPoint z) := by
  obtain ⟨small, normal, _, _, failure⟩ := p362_l43 outside
  exact ⟨small, normal, fun S => by simpa using (Set.to_countable Sᶜ).isGδ_compl, failure⟩
abbrev AllSubsetsGDeltaNeedNotGiveCountableLocalBases := @p362_l45

theorem p377_l50 {z : Beta ℕ} (outside : z ∉ range eta) :
    Countable (AddedNaturalPoint z) ∧ T4Space (AddedNaturalPoint z) ∧
      (∀ S : Set (AddedNaturalPoint z), SeparableSpace S ∧ LindelofSpace S) ∧
      ZeroDimensional (AddedNaturalPoint z) ∧ ExtremallyDisconnected (AddedNaturalPoint z) ∧
      ¬ SecondCountableTopology (AddedNaturalPoint z) := by
  obtain ⟨small, normal, _, failure⟩ := p362_l45 outside
  exact ⟨small, normal, fun _ => ⟨inferInstance, inferInstance⟩, problem_5_3_102,
    problem_14_1_4 (subset_insert z _), fun _ => failure inferInstance⟩
abbrev AddedNaturalPointHereditaryCountabilityWithoutCountableBasis := @p377_l50

theorem p359_l118 (x : RationalCopy) :
    ¬ IsCountablyCompact ({eta x}ᶜ : Set (Beta RationalCopy)) := by
  intro compact
  obtain ⟨sequence, outside, limit⟩ := problem_8_3_110 x
  have inside (n : ℕ) : sequence n ∈ ({eta x}ᶜ : Set (Beta RationalCopy)) :=
    fun equal => outside n ⟨x, Eq.symm equal⟩
  exact problem_5_4_109 compact inside limit rfl
abbrev DeletingAnOriginalRationalFromBetaLosesCountableCompactness := p359_l118

theorem p363_l53 [Countable X] [Infinite X] [T2Space X] [PreconnectedSpace X]
    [FirstCountableTopology X] : ¬ Hemicompact X := by
  intro hemi
  haveI := problem_8_1_129_local hemi example_5_4_4_a (.inl inferInstance)
  exact p092_l26 (X := X) inferInstance
abbrev CountableConnectedFirstCountableHausdorffNotHemicompact := @p363_l53

theorem p367_l80 [Countable X] [Infinite X] [T2Space X] [PreconnectedSpace X] :
    ¬ LocallyCompactSpace X := fun _ => p092_l26 (X := X) inferInstance
abbrev CountableConnectedHausdorffNotLocallyCompact := @p367_l80

theorem p371_l87 [Countable X] [Infinite X] [T2Space X] [PreconnectedSpace X] :
    ¬ RegularParacompact X := by
  rintro ⟨regular, _⟩
  exact p092_l26 (X := X) inferInstance
abbrev CountableConnectedHausdorffNotParacompact := @p371_l87

theorem p382_l31 [CountablyCompactSpace X] [FirstCountableTopology X] [T2Space X] :
    T3Space X := by
  refine @T3Space.mk X _ inferInstance (RegularSpace.of_exists_mem_nhds_isClosed_subset ?_)
  intro x U near
  obtain ⟨V, small, opened, hit⟩ := mem_nhds_iff.mp near
  obtain ⟨basis, shrinks, around, refines⟩ := problem_3_1_7 (inferInstance : FirstCountableAt x)
  by_contra failure
  have escapes (n : ℕ) : ∃ y ∈ closure (basis n), y ∉ V := by
    apply not_subset.mp
    intro contained
    exact failure ⟨_, mem_of_superset (around _ (mem_range_self n)) subset_closure,
      isClosed_closure, contained.trans small⟩
  choose sequence adherent outside using escapes
  obtain ⟨y, missing, cluster⟩ := opened.isClosed_compl.isCountablyCompact.seq_clusterPt
    sequence (Eventually.of_forall outside)
  obtain ⟨A, B, openA, openB, here, there, apart⟩ := t2_separation
    (show x ≠ y from fun equal => missing (equal ▸ hit))
  obtain ⟨_, ⟨n, rfl⟩, inside⟩ := refines A (openA.mem_nhds here)
  obtain ⟨m, inB, later⟩ := ((mapClusterPt_iff_frequently.mp cluster B
    (openB.mem_nhds there)).and_eventually (eventually_ge_atTop n)).exists
  obtain ⟨_, left, right⟩ := mem_closure_iff.mp (adherent m) B openB inB
  exact Set.disjoint_left.mp apart (inside (shrinks later right)) left
abbrev FirstCountableCountablyCompactHausdorffRegular := @p382_l31

end Wilansky.TopologyForAnalysis.Appendix
