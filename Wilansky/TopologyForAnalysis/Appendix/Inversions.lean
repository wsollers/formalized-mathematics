import Wilansky.TopologyForAnalysis.Appendix.ConvergentExamples
import Wilansky.TopologyForAnalysis.Appendix.CoverConsequences
import Wilansky.TopologyForAnalysis.Appendix.Products
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter10.ClosedUnions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter05

-- The table key's lowercase i. Only the complement has to move into U.
def InvertibleSpace (X : Type*) [TopologicalSpace X] :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ h : X ≃ₜ X, MapsTo h Uᶜ U

variable {X : Type*} [TopologicalSpace X] {U : Set X}

-- U and the inverse image of U already cover X. The same two maps work
-- for the entries that put the hypothesis on the closure instead.
private theorem twoCopies (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) {S : Set X} (inside : U ⊆ S) :
    ∃ e : Bool → X ≃ₜ X, (⋃ i, e i '' S) = univ := by
  obtain ⟨h,move⟩ := inv U opened inhabited
  refine ⟨fun i => if i then Homeomorph.refl X else h.symm, iUnion_eq_univ_iff.mpr ?_⟩
  intro x
  by_cases member : x ∈ U
  · exact ⟨true,x,inside member,rfl⟩
  · exact ⟨false,h x,inside (move member),h.symm_apply_apply x⟩

theorem p355_l19 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : IsCompact (closure U)) : CompactSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited subset_closure
  apply isCompact_univ_iff.mp
  rw [← cover]
  exact isCompact_iUnion fun i => theorem_5_4_4_a (e i).continuous small
abbrev InvertibleCompactFromCompactClosure := @p355_l19

theorem p355_l25 [LocallyCompactSpace X] [RegularSpace X] (inv : InvertibleSpace X) :
    CompactSpace X := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact isCompact_univ_iff.mp (Set.toFinite _).isCompact
  | inr inhabited =>
    obtain ⟨x⟩ := inhabited
    obtain ⟨K,near,_,compact⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 x)
    exact p355_l19 inv isOpen_interior ⟨x,mem_interior_iff_mem_nhds.mpr near⟩
      (compact.closure.of_isClosed_subset isClosed_closure (closure_mono interior_subset))
abbrev InvertibleLocallyCompactRegularIsCompact := @p355_l25

theorem p359_l27 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : IsCountablyCompact (closure U)) :
    CountablyCompactSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited subset_closure
  apply isCountablyCompact_univ_iff.mp
  rw [← cover]
  exact isCountablyCompact_iUnion fun i => theorem_5_4_4_b (e i).continuous small
abbrev InvertibleCountablyCompactFromClosure := @p359_l27

theorem p362_l25 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [FirstCountableTopology U] : FirstCountableTopology X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  haveI small (i : Bool) : FirstCountableTopology (e i '' U) :=
    ((e i).image U).symm.isEmbedding.firstCountableTopology
  exact p362_l37 (fun i => e i '' U) (fun i => (e i).isOpenMap _ opened) cover
abbrev InvertibleFirstCountableFromOpen := @p362_l25

theorem p366_l34 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : IsLindelof U) : LindelofSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  apply isLindelof_univ_iff.mp
  rw [← cover]
  exact isLindelof_iUnion fun i => theorem_5_4_4_c (e i).continuous small
abbrev InvertibleLindelofFromOpen := @p366_l34

private theorem chartAt (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (x : X) : ∃ f : U → X, IsOpenEmbedding f ∧ x ∈ range f := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  obtain ⟨i,u,member,equal⟩ := iUnion_eq_univ_iff.mp cover x
  exact ⟨e i ∘ Subtype.val, (e i).isOpenEmbedding.comp opened.isOpenEmbedding_subtypeVal,
    ⟨u,member⟩,equal⟩

theorem p367_l27 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [LocallyCompactSpace U] : LocallyCompactSpace X := by
  constructor
  intro x N near
  obtain ⟨f,chart,u,rfl⟩ := chartAt inv opened inhabited x
  obtain ⟨K,around,inside,compact⟩ := local_compact_nhds
    (chart.continuous.continuousAt (x := u) near)
  exact ⟨_,chart.isOpenMap.image_mem_nhds around,image_subset_iff.mpr inside,
    compact.image chart.continuous⟩
abbrev InvertibleLocallyCompactFromOpen := @p367_l27

theorem p368_l15 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [LocallyConnectedSpace U] : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x N near
  obtain ⟨f,chart,u,rfl⟩ := chartAt inv opened inhabited x
  obtain ⟨V,inside,openV,member,connected⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace U) u (f ⁻¹' N) (chart.continuous.continuousAt near)
  exact ⟨_,image_subset_iff.mpr inside,chart.isOpenMap _ openV,mem_image_of_mem _ member,
    connected.image f chart.continuous.continuousOn⟩
abbrev InvertibleLocallyConnectedFromOpen := @p368_l15

theorem p372_l22 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (bounded : Pseudocompact U) : Pseudocompact X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  exact p372_l50 (fun i => e i '' U) (fun i => (e i).isOpenMap _ opened) cover fun i =>
    problem_4_2_104 bounded ((e i).image U).continuous ((e i).image U).surjective
abbrev InvertiblePseudocompactFromOpen := @p372_l22

theorem p376_l29 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : IsSigmaCompact U) : SigmaCompactSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  apply isSigmaCompact_univ_iff.mp
  rw [← cover]
  exact isSigmaCompact_iUnion _ fun i => IsSigmaCompact.image (e i).continuous small
abbrev InvertibleSigmaCompactFromOpen := @p376_l29

theorem p377_l19 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [SecondCountableTopology U] : SecondCountableTopology X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  haveI small (i : Bool) : SecondCountableTopology (e i '' U) :=
    ((e i).image U).symm.isEmbedding.secondCountableTopology
  exact p377_l39 (fun i => e i '' U) (fun i => (e i).isOpenMap _ opened) cover
abbrev InvertibleSecondCountableFromOpen := @p377_l19

theorem p379_l29 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [SeparableSpace U] : SeparableSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  apply isSeparable_univ_iff.mp
  rw [← cover]
  exact IsSeparable.iUnion fun i => (IsSeparable.of_subtype U).image (e i).continuous
abbrev InvertibleSeparableFromOpen := @p379_l29

theorem p380_l24 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : IsSeqCompact (closure U)) : SeqCompactSpace X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited subset_closure
  exact p380_l32 (fun i => e i '' closure U) (fun i => (e i).isClosedMap _ isClosed_closure) cover
    fun i => (e i).isInducing.isSeqCompact_iff.mp small
abbrev InvertibleSequentiallyCompactFromClosure := @p380_l24

theorem p380_l56 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [T0Space U] : T0Space X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  haveI separated (i : Bool) : T0Space (e i '' U) := ((e i).image U).t0Space
  exact p380_l64 (fun i => e i '' U) (fun i => (e i).isOpenMap _ opened) cover
abbrev InvertibleKolmogorovFromOpen := @p380_l56

theorem p381_l09 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [T1Space U] : T1Space X := by
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  haveI separated (i : Bool) : T1Space (e i '' U) := ((e i).image U).t1Space
  exact p381_l31 (fun i => e i '' U) (fun i => (e i).isOpenMap _ opened) cover
abbrev InvertibleClosedPointsFromOpen := @p381_l09

-- If U misses the exterior of F, first invert that exterior, then U.
private theorem moveClosed (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) {F : Set X} (closed : IsClosed F) (proper : F ≠ univ) :
    ∃ h : X ≃ₜ X, MapsTo h F U := by
  by_cases meets : (U ∩ Fᶜ).Nonempty
  · obtain ⟨h,move⟩ := inv _ (opened.inter closed.isOpen_compl) meets
    exact ⟨h,fun _ member => (move (fun hit => hit.2 member)).1⟩
  obtain ⟨g,first⟩ := inv _ closed.isOpen_compl (nonempty_compl.mpr proper)
  obtain ⟨h,second⟩ := inv _ opened inhabited
  refine ⟨g.trans h,fun x member => second (show g x ∉ U from ?_)⟩
  exact fun hit => meets ⟨g x,hit,first (not_not.mpr member)⟩

-- A finite open cover alone does not transfer Hausdorffness or normality.
-- Instead put both sets in one chart, unless their closures already partition X.
private theorem separateInChart (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) {A B : Set X} (apart : Disjoint (closure A) (closure B))
    (separate : ∀ f : U → X, IsOpenEmbedding f → SeparatedNhds (f ⁻¹' A) (f ⁻¹' B)) :
    SeparatedNhds A B := by
  by_cases cover : closure A ∪ closure B = univ
  · refine ⟨(closure B)ᶜ,(closure A)ᶜ,isClosed_closure.isOpen_compl,
      isClosed_closure.isOpen_compl,fun _ a => disjoint_left.mp apart (subset_closure a),
      fun _ b => disjoint_left.mp apart.symm (subset_closure b),disjoint_left.mpr ?_⟩
    intro x notB notA
    exact (show x ∈ closure A ∪ closure B from cover.symm ▸ mem_univ x).elim notA notB
  obtain ⟨h,move⟩ := moveClosed inv opened inhabited (isClosed_closure.union isClosed_closure) cover
  let f : U → X := h.symm ∘ Subtype.val
  have chart : IsOpenEmbedding f := h.symm.isOpenEmbedding.comp opened.isOpenEmbedding_subtypeVal
  have covers : closure A ∪ closure B ⊆ range f :=
    fun x member => ⟨⟨h x,move member⟩,h.symm_apply_apply x⟩
  obtain ⟨V,W,openV,openW,left,right,disjoint⟩ := separate f chart
  refine ⟨f '' V,f '' W,chart.isOpenMap _ openV,chart.isOpenMap _ openW,?_,?_,?_⟩
  · intro x member
    obtain ⟨u,rfl⟩ := covers (Or.inl (subset_closure member))
    exact mem_image_of_mem _ (left member)
  · intro x member
    obtain ⟨u,rfl⟩ := covers (Or.inr (subset_closure member))
    exact mem_image_of_mem _ (right member)
  · apply disjoint_left.mpr
    rintro _ ⟨u,inside,rfl⟩ ⟨v,other,equal⟩
    exact disjoint_left.mp disjoint inside (chart.injective equal ▸ other)

theorem p370_l25 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [NormalSpace U] : NormalSpace X := by
  constructor
  intro A B closedA closedB apart
  apply separateInChart inv opened inhabited
  · rwa [closedA.closure_eq,closedB.closure_eq]
  · intro f chart
    exact normal_separation (closedA.preimage chart.continuous)
      (closedB.preimage chart.continuous) (apart.preimage f)
abbrev InvertibleNormalFromOpen := @p370_l25

theorem p375_l21 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [RegularSpace U] : RegularSpace X := by
  -- Both ends of a specialization lie in any open chart around its target.
  haveI symmetric : R0Space X := by
    refine ⟨⟨?_⟩⟩
    intro x y specializes
    obtain ⟨f,chart,b,rfl⟩ := chartAt inv opened inhabited y
    obtain ⟨a,rfl⟩ := specializes.mem_open chart.isOpen_range (mem_range_self b)
    exact chart.isInducing.specializes_iff.mpr (chart.isInducing.specializes_iff.mp specializes).symm
  constructor
  intro F x closed outside
  have apart : Disjoint ({x} : Set X) F := disjoint_singleton_left.mpr outside
  have separated : SeparatedNhds {x} F := by
    apply separateInChart inv opened inhabited
    · rw [closed.closure_eq]
      have inside := problem_4_1_13.mp symmetric _ closed.isOpen_compl x outside
      exact disjoint_left.mpr fun _ hit => inside hit
    · intro f chart
      exact SeparatedNhds.of_isCompact_isClosed
        ((finite_singleton x).preimage chart.injective.injOn).isCompact
        (closed.preimage chart.continuous) (apart.preimage f)
  simpa only [nhdsSet_singleton] using separated.disjoint_nhdsSet.symm
abbrev InvertibleRegularFromOpen := @p375_l21

theorem p381_l39 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [T2Space U] : T2Space X := by
  haveI := p381_l09 inv opened inhabited
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y different
  have apart : Disjoint ({x} : Set X) {y} := disjoint_singleton_left.mpr different
  have separated : SeparatedNhds {x} {y} := by
    apply separateInChart inv opened inhabited
    · rwa [isClosed_singleton.closure_eq,isClosed_singleton.closure_eq]
    · intro f chart
      exact SeparatedNhds.of_isCompact_isCompact
        ((finite_singleton x).preimage chart.injective.injOn).isCompact
        ((finite_singleton y).preimage chart.injective.injOn).isCompact (apart.preimage f)
  simpa only [nhdsSet_singleton] using separated.disjoint_nhdsSet
abbrev InvertibleHausdorffFromOpen := @p381_l39

theorem p382_l11 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [T3Space U] : T3Space X :=
  p068_l63.mpr ⟨p375_l21 inv opened inhabited,p381_l09 inv opened inhabited⟩
abbrev InvertibleTThreeFromOpen := @p382_l11

theorem p383_l10 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [T4Space U] : T4Space X :=
  p069_l04.mpr ⟨p370_l25 inv opened inhabited,p381_l09 inv opened inhabited⟩
abbrev InvertibleTFourFromOpen := @p383_l10

theorem p369_l26 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) [MetrizableSpace U] : MetrizableSpace X := by
  haveI := p375_l21 inv opened inhabited
  haveI := p380_l56 inv opened inhabited
  obtain ⟨x,member⟩ := inhabited
  obtain ⟨F,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds member)
  haveI : MetrizableSpace F := (IsEmbedding.inclusion inside).metrizableSpace
  obtain ⟨e,cover⟩ := twoCopies inv isOpen_interior
    ⟨x,mem_interior_iff_mem_nhds.mpr near⟩ (interior_subset : interior F ⊆ F)
  haveI : PseudoMetrizableSpace X := Chapter10.problem_10_3_202 (fun i => e i '' F)
    (fun i => (e i).isClosedMap _ closed) (iUnion_eq_univ_iff.mp cover)
    (fun i => ((e i).image F).symm.isInducing.pseudoMetrizableSpace)
  infer_instance
abbrev InvertibleMetrizableFromOpen := @p369_l26

-- Refine on the closure so local finiteness survives at boundary points.
-- Restrict to the open part only after obtaining the refinement.
private theorem refineInside {ι : Type*} (A : ι → Set X) (opened : ∀ i, IsOpen (A i))
    (cover : ⋃ i, A i = univ) (V : Set X) (openV : IsOpen V)
    [ParacompactSpace (closure V)] :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ V ⊆ ⋃ i, W i ∧ LocallyFinite W ∧
      ∀ i, W i ⊆ A i := by
  let j : closure V → X := Subtype.val
  let k := inclusion (subset_closure : V ⊆ closure V)
  obtain ⟨B,openB,covers,finite,refines⟩ := precise_refinement (fun i => j ⁻¹' A i)
    (fun i => (opened i).preimage continuous_subtype_val)
    (by rw [← preimage_iUnion,cover,preimage_univ])
  refine ⟨fun i => (Subtype.val : V → X) '' (k ⁻¹' B i),
    fun i => openV.isOpenMap_subtype_val _ ((openB i).preimage
      (IsEmbedding.inclusion (subset_closure : V ⊆ closure V)).continuous),?_,?_,?_⟩
  · intro x member
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp covers (k ⟨x,member⟩)
    exact mem_iUnion.mpr ⟨i,⟨x,member⟩,hit,rfl⟩
  · apply (Chapter10.problem_10_2_10 isClosed_closure finite).subset
    rintro i _ ⟨x,hit,rfl⟩
    exact ⟨k x,hit,rfl⟩
  · rintro i _ ⟨x,hit,rfl⟩
    exact refines i (show k x ∈ B i from hit)

theorem p371_l22 (inv : InvertibleSpace X) (opened : IsOpen U)
    (inhabited : U.Nonempty) (small : Chapter10.RegularParacompact (closure U)) :
    Chapter10.RegularParacompact X := by
  haveI : RegularSpace (closure U) := small.1
  haveI : RegularSpace U :=
    (IsEmbedding.inclusion (subset_closure : U ⊆ closure U)).isInducing.regularSpace
  refine ⟨p375_l21 inv opened inhabited,⟨?_⟩⟩
  intro ι A openA covers
  obtain ⟨e,cover⟩ := twoCopies inv opened inhabited (Subset.refl U)
  haveI para (i : Bool) : ParacompactSpace (closure (e i '' U)) := by
    rw [← (e i).image_closure]
    exact ((e i).image (closure U)).paracompactSpace_iff.mp small.2
  choose B openB contains finite refines using fun i =>
    refineInside A openA covers (e i '' U) ((e i).isOpenMap _ opened)
  refine ⟨ι,fun a => ⋃ i, B i a,fun a => isOpen_iUnion fun i => openB i a,
    iUnion_eq_univ_iff.mpr ?_,?_,fun a => ⟨a,iUnion_subset fun i => refines i a⟩⟩
  · intro x
    obtain ⟨i,member⟩ := iUnion_eq_univ_iff.mp cover x
    obtain ⟨a,hit⟩ := mem_iUnion.mp (contains i member)
    exact ⟨a,mem_iUnion.mpr ⟨i,hit⟩⟩
  · intro x
    choose N near few using fun i => finite i x
    refine ⟨⋂ i, N i,iInter_mem.mpr near,(finite_iUnion few).subset ?_⟩
    rintro a ⟨y,member,nearby⟩
    obtain ⟨i,hit⟩ := mem_iUnion.mp member
    exact mem_iUnion.mpr ⟨i,y,hit,mem_iInter.mp nearby i⟩
abbrev InvertibleParacompactFromClosure := @p371_l22

end Wilansky.TopologyForAnalysis.Appendix
