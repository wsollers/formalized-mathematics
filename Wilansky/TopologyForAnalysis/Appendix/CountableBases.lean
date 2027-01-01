import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.CountableDeletions
import Wilansky.TopologyForAnalysis.Chapter06.Continuity
import Wilansky.TopologyForAnalysis.Chapter06.GraphContinuity
import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Wilansky.TopologyForAnalysis.Chapter10.Refinements
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem p360_l48 :
    letI := Chapter04.ExcludedPointTopology false
    T0Space Bool ∧ ¬ DiscreteTopology Bool := by
  letI := Chapter04.ExcludedPointTopology false
  refine ⟨(t0Space_iff_exists_isOpen_xor_mem Bool).mpr ?_,
    fun _ => Chapter04.problem_4_1_8_c_corrected false inferInstance⟩
  intro x y different
  have opened : IsOpen ({true} : Set Bool) := by
    intro impossible
    cases (show false = true from impossible)
  exact ⟨{true},opened,by cases x <;> cases y <;> simp_all [xor_iff_not_iff]⟩
abbrev FiniteKolmogorovSpacesNeedNotBeDiscrete := p360_l48

theorem p366_l42 [SeparableSpace X] (para : Chapter10.RegularParacompact X) :
    LindelofSpace X := by
  haveI := para.2
  obtain ⟨D,countable,dense⟩ := exists_countable_dense X
  apply isLindelof_univ_iff.mp
  apply isLindelof_of_countable_subcover
  intro ι U opened cover
  obtain ⟨V,openV,full,finite,refines⟩ := precise_refinement U opened (univ_subset_iff.mp cover)
  refine ⟨⋃ x ∈ D, {i | x ∈ V i},countable.biUnion (fun x _ =>
    (finite.point_finite x).countable),?_⟩
  intro x _
  obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp full x
  obtain ⟨y,inV,inD⟩ := dense_iff_inter_open.mp dense _ (openV i) ⟨x,hit⟩
  exact mem_iUnion₂.mpr ⟨i,mem_iUnion₂.mpr ⟨y,inD,inV⟩,refines i hit⟩
abbrev SeparableParacompactSpacesLindelof := @p366_l42

theorem p371_l16 {ι : Type*} (spaces : ι → Type*) [∀ i, TopologicalSpace (spaces i)]
    [Nonempty (∀ i, spaces i)] (para : Chapter10.RegularParacompact (∀ i, spaces i))
    (i : ι) : Chapter10.RegularParacompact (spaces i) := by
  classical
  obtain ⟨base⟩ := ‹Nonempty (∀ i, spaces i)›
  haveI := para.1
  haveI := para.2
  have chart := Chapter06.example_6_6_3 base i
  refine ⟨chart.isInducing.regularSpace,⟨?_⟩⟩
  intro α U opened full
  let projection : (∀ j, spaces j) → spaces i := Function.eval i
  have covers : ⋃ a, projection ⁻¹' U a = univ := by rw [← preimage_iUnion,full,preimage_univ]
  obtain ⟨V,openV,cover,finite,smaller⟩ := precise_refinement (fun a => projection ⁻¹' U a)
    (fun a => (opened a).preimage (continuous_apply i)) covers
  refine ⟨α,fun a => Chapter06.Axis base i ⁻¹' V a,fun a => (openV a).preimage chart.continuous,
    ?_,finite.preimage_continuous chart.continuous,?_⟩
  · rw [← preimage_iUnion,cover,preimage_univ]
  · intro a
    refine ⟨a,fun x hit => ?_⟩
    have inside : projection (Chapter06.Axis base i x) ∈ U a := smaller a hit
    exact (Chapter06.p130_l57 base i x) ▸ inside
abbrev NonemptyParacompactProductHasParacompactFactors := @p371_l16

theorem p377_l15 [SecondCountableTopology X] {f : X → Y} (proper : IsProperMap f)
    (onto : Function.Surjective f) : SecondCountableTopology Y := by
  obtain ⟨B,small,_,basis⟩ := exists_countable_basis X
  let downstairs := fun T : Set (Set X) => (f '' (⋃₀ T)ᶜ)ᶜ
  have countable := (countable_setOf_finite_subset small).image downstairs
  refine IsTopologicalBasis.secondCountableTopology ?_ countable
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨T,⟨_,listed⟩,rfl⟩
    have opened : IsOpen (⋃₀ T) := isOpen_sUnion fun _ member => basis.isOpen (listed member)
    exact (proper.isClosedMap _ opened.isClosed_compl).isOpen_compl
  intro y W hit opened
  let candidates := {U ∈ B | U ⊆ f ⁻¹' W}
  have covers : f ⁻¹' {y} ⊆ ⋃ U ∈ candidates, U := by
    intro x member
    have inside : f x ∈ W := (show f x = y from member).symm ▸ hit
    obtain ⟨U,listed,contains,smaller⟩ :=
      basis.mem_nhds_iff.mp ((opened.preimage proper.continuous).mem_nhds inside)
    exact mem_iUnion₂.mpr ⟨U,⟨listed,smaller⟩,contains⟩
  have fiber : IsCompact (f ⁻¹' {y}) := proper.isCompact_preimage isCompact_singleton
  obtain ⟨T,chosen,finite,cover⟩ := fiber.elim_finite_subcover_image
    (b := candidates) (c := id) (fun _ member => basis.isOpen member.1) covers
  refine ⟨downstairs T,⟨T,⟨finite,fun _ member => (chosen member).1⟩,rfl⟩,?_,?_⟩
  · rintro ⟨x,outside,equal⟩
    obtain ⟨U,member,inside⟩ := mem_iUnion₂.mp (cover (show x ∈ f ⁻¹' {y} from equal))
    exact outside (mem_sUnion.mpr ⟨U,member,inside⟩)
  · intro z inside
    obtain ⟨x,rfl⟩ := onto z
    have included : x ∈ ⋃₀ T := Classical.byContradiction fun absent => inside ⟨x,absent,rfl⟩
    obtain ⟨U,member,contains⟩ := mem_sUnion.mp included
    exact (chosen member).2 contains
abbrev PerfectImagesPreserveCountableBases := @p377_l15

private theorem compactMetricBasis (S : Type*) [TopologicalSpace S] [CompactSpace S]
    [MetrizableSpace S] : SecondCountableTopology S := by
  letI := metrizableSpaceMetric S
  infer_instance

theorem p369_l20 [CompactSpace X] [MetrizableSpace X] [T2Space Y] {f : X → Y}
    (continuous : Continuous f) (onto : Function.Surjective f) : MetrizableSpace Y := by
  haveI := compactMetricBasis X
  haveI := p377_l15 continuous.isProperMap onto
  haveI : CompactSpace Y := isCompact_univ_iff.mp (onto.range_eq ▸ isCompact_range continuous)
  exact Chapter10.p206_l42
abbrev HausdorffContinuousImagesOfCompactMetricSpacesMetrizable := @p369_l20

theorem p369_l39 [CompactSpace X] [T2Space X]
    (charts : ∀ x : X, ∃ U ∈ 𝓝 x, MetrizableSpace U) : MetrizableSpace X := by
  have refineChart (x : X) : ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ SecondCountableTopology V := by
    obtain ⟨U,around,metric⟩ := charts x
    obtain ⟨K,near,closed,small⟩ := exists_mem_nhds_isClosed_subset around
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp closed.isCompact
    haveI : MetrizableSpace K := (IsEmbedding.inclusion small).metrizableSpace
    haveI := compactMetricBasis K
    exact ⟨interior K,mem_interior_iff_mem_nhds.mpr near,isOpen_interior,
      (IsEmbedding.inclusion (interior_subset (s := K))).isInducing.secondCountableTopology⟩
  choose V hit opened countable using refineChart
  obtain ⟨part,cover⟩ := isCompact_univ.elim_finite_subcover V opened
    (fun x _ => mem_iUnion.mpr ⟨x,hit x⟩)
  haveI : ∀ x : part, SecondCountableTopology (V x) := fun x => countable x
  haveI : SecondCountableTopology X := by
    apply p377_l39 (fun x : part => V x) (fun x => opened x)
    apply iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨x,member,inside⟩ := mem_iUnion₂.mp (cover (mem_univ y))
    exact ⟨⟨x,member⟩,inside⟩
  exact Chapter10.p206_l42
abbrev CompactHausdorffMetrizableFromLocalCharts := @p369_l39

theorem p369_l62 [SecondCountableTopology X] [T2Space X]
    (localBase : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K ∈ 𝓝 x, K ⊆ U ∧ IsCountablyCompact K) :
    MetrizableSpace X := by
  haveI := p382_l23 localBase
  exact Chapter10.p206_l42
abbrev SecondCountableLocallyCountablyCompactHausdorffMetrization := @p369_l62

private theorem lindelofFromCharts {ι : Type*} [Countable ι] (A : ι → Type*)
    [∀ i, TopologicalSpace (A i)] [∀ i, SecondCountableTopology (A i)]
    (chart : ∀ i, A i → X) (regular : ∀ i, Continuous (chart i))
    (cover : ∀ x, ∃ i, x ∈ range (chart i)) : HereditarilyLindelofSpace X := by
  constructor
  intro S _
  have split : S = ⋃ i, chart i '' (chart i ⁻¹' S) := by
    refine Subset.antisymm ?_ (iUnion_subset fun i => image_preimage_subset _ _)
    intro x member
    obtain ⟨i,y,rfl⟩ := cover x
    exact mem_iUnion.mpr ⟨i,y,member,rfl⟩
  rw [split]
  exact isLindelof_iUnion fun i => Chapter05.theorem_5_4_4_c (regular i)
    (HereditarilyLindelofSpace.isLindelof _)

theorem p369_l35 {ι : Type*} [Countable ι] [T2Space X] (pieces : ι → Set X)
    (cover : ⋃ i, pieces i = univ) [∀ i, SecondCountableTopology (pieces i)]
    (locality : ∀ x : X, ∃ K ∈ 𝓝 x, IsCountablyCompact K) : MetrizableSpace X := by
  haveI : HereditarilyLindelofSpace X := by
    apply lindelofFromCharts (fun i => ↥(pieces i)) (fun _ => Subtype.val)
      (fun _ => continuous_subtype_val)
    intro x
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
    exact ⟨i,⟨x,hit⟩,rfl⟩
  choose K around small using locality
  have compact (x : X) : CompactSpace (K x) := by
    haveI := isCountablyCompact_iff_countablyCompactSpace.mp (small x)
    haveI := isLindelof_iff_lindelofSpace.mp (HereditarilyLindelofSpace.isLindelof (K x))
    exact Chapter05.theorem_5_4_1
  haveI : WeaklyLocallyCompactSpace X :=
    ⟨fun x => ⟨K x,isCompact_iff_compactSpace.mpr (compact x),around x⟩⟩
  -- The pieces need not be open. Their pairwise products control the diagonal instead.
  haveI : HereditarilyLindelofSpace (X × X) := by
    apply lindelofFromCharts (fun ij : ι × ι => ↥(pieces ij.1) × ↥(pieces ij.2))
      (fun _ p => (p.1.val,p.2.val)) (fun _ =>
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    rintro ⟨x,y⟩
    obtain ⟨i,left⟩ := iUnion_eq_univ_iff.mp cover x
    obtain ⟨j,right⟩ := iUnion_eq_univ_iff.mp cover y
    exact ⟨(i,j),(⟨x,left⟩,⟨y,right⟩),rfl⟩
  have pin : IsGδ (diagonal X) :=
    (Chapter05.problem_5_3_107 (X := X × X)).2 _ isClosed_diagonal
  have basis (x : X) : SecondCountableTopology (interior (K x)) := by
    haveI := compact x
    haveI : SecondCountableTopology (K x) := by
      apply Chapter06.problem_6_7_209
      let pair : ↥(K x) × ↥(K x) → X × X := fun p => (p.1.val,p.2.val)
      have pull : diagonal (↥(K x)) = pair ⁻¹' diagonal X := by
        apply Set.ext
        intro p
        change p.1 = p.2 ↔ p.1.val = p.2.val
        exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
      rw [pull]
      exact pin.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact (IsEmbedding.inclusion (interior_subset (s := K x))).isInducing.secondCountableTopology
  obtain ⟨J,few,covers⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set X)).elim_countable_subcover
    (fun x => interior (K x)) (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (around x)⟩)
  letI := few.to_subtype
  haveI : ∀ j : J, SecondCountableTopology (interior (K j)) := fun j => basis j
  haveI : SecondCountableTopology X := by
    apply secondCountableTopology_of_countable_cover (U := fun j : J => interior (K j))
      (fun _ => isOpen_interior)
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨j,selected,hit⟩ := mem_iUnion₂.mp (covers (mem_univ x))
    exact ⟨⟨j,selected⟩,hit⟩
  exact Chapter10.p206_l42
abbrev LocalCountableCompactnessMetrizesCountableUnionsOfCountablyBasedPieces := @p369_l35

-- The pieces are separable because of Errata Wilansky-101.
theorem p369_l33 {ι : Type*} [Countable ι] [CompactSpace X] [T2Space X]
    (pieces : ι → Set X) (cover : ⋃ i, pieces i = univ)
    [∀ i, SeparableSpace (pieces i)] [∀ i, MetrizableSpace (pieces i)] : MetrizableSpace X := by
  haveI : ∀ i, SecondCountableTopology (pieces i) := fun i =>
    ((Chapter10.p207_l11 (X := ↥(pieces i))).mpr ⟨inferInstance,inferInstance⟩).1
  exact p369_l35 pieces cover fun _ => ⟨univ,univ_mem,isCompact_univ.isCountablyCompact⟩
abbrev CompactHausdorffCountableUnionOfSeparableMetricSubspacesMetrizable := @p369_l33

-- `[T2Space X]` added because of Errata Wilansky-102.
theorem p369_l54_corrected {ι : Type*} [Countable ι] [LocallyCompactSpace X] [T2Space X]
    (pieces : ι → Set X) (cover : ⋃ i, pieces i = univ) (compact : ∀ i, IsCompact (pieces i))
    [∀ i, MetrizableSpace (pieces i)] : MetrizableSpace X := by
  haveI : ∀ i, SecondCountableTopology (pieces i) := by
    intro i
    haveI := isCompact_iff_compactSpace.mp (compact i)
    exact compactMetricBasis _
  apply p369_l35 pieces cover
  intro x
  obtain ⟨K,small,near⟩ := exists_compact_mem_nhds x
  exact ⟨K,near,small.isCountablyCompact⟩
abbrev HausdorffLocalMetrizationFromCompactMetricPieces := @p369_l54_corrected

end Wilansky.TopologyForAnalysis.Appendix
