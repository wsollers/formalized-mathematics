import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.CountableDeletions
import Wilansky.TopologyForAnalysis.Chapter06.Continuity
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
    have inside : x ∈ f ⁻¹' W := (show f x = y from member).symm ▸ hit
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

end Wilansky.TopologyForAnalysis.Appendix
