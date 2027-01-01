import Wilansky.TopologyForAnalysis.Appendix.ConnectedCharts
import Wilansky.TopologyForAnalysis.Appendix.CountableCovers
import Wilansky.TopologyForAnalysis.Appendix.Images
import Wilansky.TopologyForAnalysis.Chapter10.ClosedUnions
import Wilansky.TopologyForAnalysis.Chapter14.FineCompleteness
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Metric Chapter02 Chapter10
variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem perfectImagesLocallyFinite {f : X → Y} (proper : IsProperMap f)
    {F : ι → Set X} (finite : LocallyFinite F) : LocallyFinite (fun i => f '' F i) := by
  intro y
  let K := f ⁻¹' {y}
  let missed := {i | ¬ (closure (F i) ∩ K).Nonempty}
  let bad := ⋃ i : missed, closure (F i.val)
  have closed : IsClosed bad :=
    (finite.closure.comp_injective (Subtype.val_injective (p := (· ∈ missed)))).isClosed_iUnion
      (fun _ => isClosed_closure)
  have outside : y ∈ (f '' bad)ᶜ := by
    rintro ⟨x,member,same⟩
    obtain ⟨i,hit⟩ := mem_iUnion.mp member
    exact i.property ⟨x,hit,same⟩
  have compact : IsCompact K := p355_l13 proper isCompact_singleton
  refine ⟨_,(proper.isClosedMap _ closed).isOpen_compl.mem_nhds outside,
    (finite.closure.finite_nonempty_inter_compact compact).subset ?_⟩
  rintro i ⟨_,⟨x,member,rfl⟩,near⟩
  by_contra h
  exact near ⟨x,mem_iUnion.mpr ⟨⟨i,h⟩,subset_closure member⟩,rfl⟩

theorem p369_l22 [MetrizableSpace X] {f : X → Y} (proper : IsProperMap f)
    (onto : Function.Surjective f) : MetrizableSpace Y := by
  letI := metrizableSpaceMetric X
  haveI := p382_l07 proper onto
  choose F closed covers finite small using fun n =>
    problem_10_2_125 (X := X) ⟨inferInstance,inferInstance⟩
      (fun x => ball x (reciprocal n)) (fun _ => isOpen_ball)
      (iUnion_eq_univ_iff.mpr fun x => ⟨x,mem_ball_self (reciprocalPositive n)⟩)
  let cells := fun n => range fun z => f '' F n z
  have localized (n) : LocallyFinite (Subtype.val : cells n → Set Y) :=
    (perfectImagesLocallyFinite proper (finite n)).on_range
  have sealed (n) (U : cells n) : IsClosed U.val := by
    obtain ⟨z,same⟩ := U.property
    rw [← same]
    exact proper.isClosedMap _ (closed n z)
  suffices PseudoMetrizableSpace Y by infer_instance
  refine pseudoMetricOfShrinkingClosedCovers cells localized sealed ?_ ?_ ?_
  · intro n y
    obtain ⟨x,rfl⟩ := onto y
    obtain ⟨z,member⟩ := iUnion_eq_univ_iff.mp (covers n) x
    exact ⟨⟨_,mem_range_self z⟩,x,member,rfl⟩
  · intro n
    -- Enlarge the saturated cells upstairs, then keep only whole fibers.
    obtain ⟨V,opened,few,contains⟩ := enlargeLocallyFiniteClosed
      ((localized n).preimage_continuous proper.continuous)
      (fun U => (sealed n U).preimage proper.continuous)
    refine ⟨fun U => (f '' (V U)ᶜ)ᶜ,fun U =>
      (proper.isClosedMap _ (opened U).isClosed_compl).isOpen_compl,
      (perfectImagesLocallyFinite proper few).subset ?_,?_⟩
    · intro U y inside
      obtain ⟨x,rfl⟩ := onto y
      exact ⟨x,Classical.byContradiction fun h => inside ⟨x,h,rfl⟩,rfl⟩
    · rintro U _ hit ⟨x,outside,rfl⟩
      exact outside (contains U hit)
  · intro y N hit openN
    have compact : IsCompact (f ⁻¹' {y}) := p355_l13 proper isCompact_singleton
    obtain ⟨ε,positive,tube⟩ := Chapter05.problem_5_4_112 compact
      (openN.preimage proper.continuous) (preimage_mono (singleton_subset_iff.mpr hit))
    obtain ⟨n,tiny⟩ := smallReciprocal (half_pos positive)
    refine ⟨n,?_⟩
    rintro ⟨_,z,rfl⟩ ⟨x,member,same⟩ _ ⟨w,inside,rfl⟩
    obtain ⟨center,within⟩ := small n z
    change w ∈ f ⁻¹' N
    apply tube
    refine mem_iUnion₂.mpr ⟨x,same,mem_ball.mpr ?_⟩
    apply (dist_triangle_right w x center).trans_lt
    exact (add_lt_add ((mem_ball.mp (within inside)).trans tiny)
      ((mem_ball.mp (within member)).trans tiny)).trans_eq (add_halves ε)
abbrev PerfectImagesOfMetricSpacesMetrizable := @p369_l22

private theorem compactNonisolatedFiber [MetrizableSpace X] [T1Space Y] {f : X → Y}
    (continuous : Continuous f) (closed : IsClosedMap f) (opened : IsOpenMap f)
    (x : X) (limit : ¬ IsOpen ({f x} : Set Y)) : IsCompact (f ⁻¹' {f x}) := by
  classical
  letI := metrizableSpaceMetric X
  apply isCompact_of_finite_subcover
  intro α U openU covers
  obtain ⟨V,openV,full,finite,small⟩ :=
    precise_refinement_set (isClosed_singleton.preimage continuous) U openU covers
  let active := {i | f x ∈ f '' V i}
  suffices few : active.Finite by
    refine ⟨few.toFinset,fun w member => ?_⟩
    obtain ⟨i,hit⟩ := mem_iUnion.mp (full member)
    exact mem_iUnion₂.mpr ⟨i,few.mem_toFinset.mpr ⟨w,hit,member⟩,small i hit⟩
  by_contra many
  let select := Set.Infinite.natEmbedding active many
  let index := fun n => (select n).val
  have distinct : Function.Injective index := fun _ _ h => select.injective (Subtype.ext h)
  -- A point from each selected open set can miss the fiber while its image approaches f x.
  have pick (n : ℕ) : ∃ z ∈ V (index n), f z ≠ f x ∧ f z ∈ f '' ball x (reciprocal n) := by
    have neighborhood := (opened _ (openV (index n))).inter
      (opened (ball x (reciprocal n)) isOpen_ball)
    have hit : f x ∈ f '' V (index n) ∩ f '' ball x (reciprocal n) :=
      ⟨(select n).property,x,mem_ball_self (reciprocalPositive n),rfl⟩
    by_contra none
    apply limit
    have same : f '' V (index n) ∩ f '' ball x (reciprocal n) = {f x} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hit)
      rintro _ ⟨⟨z,member,rfl⟩,near⟩
      exact Classical.byContradiction fun different => none ⟨z,member,different,near⟩
    exact same ▸ neighborhood
  choose z member different near using pick
  have sparse : LocallyFinite (fun n => ({z n} : Set X)) :=
    (finite.comp_injective distinct).subset fun n => singleton_subset_iff.mpr (member n)
  have closedImage := closed _ (sparse.isClosed_iUnion fun _ => isClosed_singleton)
  have outside : f x ∈ (f '' (⋃ n, {z n}))ᶜ := by
    rintro ⟨w,hit,same⟩
    obtain ⟨n,belongs⟩ := mem_iUnion.mp hit
    exact different n ((congrArg f (mem_singleton_iff.mp belongs)).symm.trans same)
  obtain ⟨ε,positive,inside⟩ := Metric.isOpen_iff.mp
    (closedImage.isOpen_compl.preimage continuous) x outside
  obtain ⟨n,tiny⟩ := smallReciprocal positive
  obtain ⟨w,hit,same⟩ := near n
  exact inside (ball_subset_ball tiny.le hit) ⟨z n,mem_iUnion.mpr ⟨n,rfl⟩,same.symm⟩

theorem p369_l18 [MetrizableSpace X] {f : X → Y} (continuous : Continuous f)
    (closed : IsClosedMap f) (opened : IsOpenMap f) (onto : Function.Surjective f) :
    MetrizableSpace Y := by
  letI := metrizableSpaceMetric X
  haveI := p383_l07 continuous closed onto
  choose rep sectionEq using onto
  -- Keep one point over each isolated value and the entire fiber elsewhere.
  let S := {x | IsOpen ({f x} : Set Y) → x = rep (f x)}
  have retained (y : Y) : rep y ∈ S := fun _ => by rw [sectionEq]
  have sealed : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_forall_mem_open.mpr
    intro x missing
    have isolated : IsOpen ({f x} : Set Y) :=
      Classical.byContradiction fun h => missing (fun o => (h o).elim)
    refine ⟨f ⁻¹' {f x} ∩ {rep (f x)}ᶜ,?_,(isolated.preimage continuous).inter
      isClosed_singleton.isOpen_compl,rfl,fun eq => missing (fun _ => eq)⟩
    intro z h belongs
    have same : f z = f x := h.1
    exact h.2 ((belongs (same.symm ▸ isolated)).trans (congrArg rep same))
  let g : S → Y := fun z => f z.val
  have surj : Function.Surjective g := fun y => ⟨⟨rep y,retained y⟩,sectionEq y⟩
  refine p369_l22 (f := g) ?_ surj
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨continuous.comp continuous_subtype_val,closed.comp sealed.isClosedMap_subtype_val,?_⟩
  intro y
  by_cases isolated : IsOpen ({y} : Set Y)
  · have unique (z : S) (hit : z ∈ g ⁻¹' {y}) : z.val = rep y := by
      have same : f z.val = y := hit
      exact (z.property (same.symm ▸ isolated)).trans (congrArg rep same)
    exact Set.Subsingleton.isCompact fun z hz w hw => Subtype.ext ((unique z hz).trans (unique w hw).symm)
  · rw [← sectionEq y] at isolated ⊢
    exact sealed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (compactNonisolatedFiber continuous closed opened (rep y) isolated)
abbrev ClosedOpenContinuousImagesOfMetricSpacesMetrizable := @p369_l18

theorem p369_l37 (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) (sparse : LocallyFinite pieces)
    (metric : ∀ i, MetrizableSpace (pieces i)) : MetrizableSpace X := by
  haveI := metric
  haveI : T1Space X := by
    constructor
    intro x
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp cover x
    simpa only [image_singleton] using
      (closed i).isClosedMap_subtype_val {(⟨x,hit⟩ : pieces i)} isClosed_singleton
  haveI := pseudoMetricOfLocallyFiniteClosedCover pieces closed (iUnion_eq_univ_iff.mp cover)
    sparse (fun _ => inferInstance)
  infer_instance
abbrev LocallyFiniteClosedMetricCoverMetrizes := @p369_l37

theorem p369_l42 (para : RegularParacompact X)
    (charts : ∀ x : X, ∃ U ∈ 𝓝 x, MetrizableSpace U) : MetrizableSpace X := by
  choose U near metric using charts
  obtain ⟨F,closed,cover,sparse,small⟩ := problem_10_2_125 para (fun x => interior (U x))
    (fun _ => isOpen_interior) (iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,mem_interior_iff_mem_nhds.mpr (near x)⟩)
  apply p369_l37 F closed cover sparse
  intro y
  obtain ⟨x,inside⟩ := small y
  haveI := metric x
  exact (IsEmbedding.inclusion (inside.trans interior_subset)).metrizableSpace
abbrev ParacompactLocallyMetrizableIsMetrizable := @p369_l42

theorem p369_l45 [T1Space X] (para : RegularParacompact X) (covers : ℕ → Set (Set X))
    (opened : ∀ n, ∀ U ∈ covers n, IsOpen U) (full : ∀ n, ⋃₀ covers n = univ)
    (develops : ∀ x : X, ∀ N ∈ 𝓝 x, ∃ n, ∀ U ∈ covers n, x ∈ U → U ⊆ N) :
    MetrizableSpace X := by
  haveI := para.2
  have cover (n : ℕ) : ⋃ U : covers n, U.val = univ := by
    rw [← sUnion_eq_iUnion,full]
  choose V openV coversV finite smaller using fun n =>
    precise_refinement (fun U : covers n => U.val) (fun U => opened n _ U.property) (cover n)
  -- Each refined star lies in its original star, so the levels together form a basis.
  haveI : PseudoMetrizableSpace X := by
    refine theorem_10_3_1.mpr ⟨para.1,⋃ n, range (V n),
      isTopologicalBasis_of_isOpen_of_nhds ?_ ?_,fun n => range (V n),rfl,
      fun n => (finite n).on_range⟩
    · intro W member
      obtain ⟨n,U,rfl⟩ := mem_iUnion.mp member
      exact openV n U
    · intro x N hit openN
      obtain ⟨n,small⟩ := develops x N (openN.mem_nhds hit)
      obtain ⟨U,inside⟩ := iUnion_eq_univ_iff.mp (coversV n) x
      exact ⟨_,mem_iUnion.mpr ⟨n,mem_range_self U⟩,inside,
        (smaller n U).trans (small _ U.property (smaller n U inside))⟩
  infer_instance
abbrev ParacompactMooreSpaceMetrizable := @p369_l45

theorem p369_l47 [MetrizableSpace X] [T1Space Y] (para : RegularParacompact Y)
    (charts : ∀ x : X, ∃ U ∈ 𝓝 x, SeparableSpace U)
    {f : X → Y} (regular : Continuous f) (opened : IsOpenMap f)
    (onto : Function.Surjective f) : MetrizableSpace Y := by
  haveI := para.1
  apply p369_l42 para
  intro y
  obtain ⟨x,rfl⟩ := onto y
  obtain ⟨U,near,separable⟩ := charts x
  haveI : SecondCountableTopology U := (p207_l11.mpr ⟨separable,inferInstance⟩).1
  haveI := (IsEmbedding.inclusion (interior_subset (s := U))).isInducing.secondCountableTopology
  let g : ↥(interior U) → Y := fun z => f z.val
  have continuousG : Continuous g := regular.comp continuous_subtype_val
  have openG : IsOpenMap g := opened.comp isOpen_interior.isOpenMap_subtype_val
  haveI : SecondCountableTopology (range g) := p377_l13 continuousG.rangeFactorization
    (openG.codRestrict (s := range g) (fun z => mem_range_self z)) rangeFactorization_surjective
  have hit : f x ∈ range g := ⟨⟨x,mem_interior_iff_mem_nhds.mpr near⟩,rfl⟩
  exact ⟨range g,openG.isOpen_range.mem_nhds hit,p206_l42⟩
abbrev ParacompactClosedPointOpenImageOfLocallySeparableMetric := @p369_l47

theorem p371_l53 (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ⋃ i, pieces i = univ) (sparse : LocallyFinite pieces)
    (para : ∀ i, RegularParacompact (pieces i)) : RegularParacompact X :=
  paracompactOfLocallyFiniteClosedCover pieces closed (iUnion_eq_univ_iff.mp cover) sparse para
abbrev LocallyFiniteClosedParacompactCover := @p371_l53

section UniformCovers
open Chapter05 Chapter11 Chapter14
open scoped Uniformity
universe u

-- One gauge suffices for a given cover. Take its metric quotient before
-- using a hypothesis about metrizable images rather than semimetric ones.
private theorem metricCover {Z : Type u} [v : UniformSpace Z] {C : Set (Set Z)}
    (uniform : UniformCover C) :
    ∃ (M : Type u) (_ : MetricSpace M) (f : Z → M) (W : Z → Set M),
      Continuous f ∧ Function.Surjective f ∧ (∀ x, IsOpen (W x)) ∧
      (⋃ x, W x) = univ ∧ ∀ x, ∃ A ∈ C, f ⁻¹' W x ⊆ A := by
  obtain ⟨V,entourage,refines⟩ := uniform
  obtain ⟨d,weaker,member⟩ := lemma_11_5_2 entourage
  let gauge : Gauge v := ⟨d,weaker⟩
  let project : Z → GaugeCopy gauge := fun x => x
  have cont : Continuous project :=
    (continuous_apply gauge).comp theorem_11_5_3.uniformContinuous.continuous
  let f := SeparationQuotient.mk ∘ project
  have onto : Function.Surjective f :=
    SeparationQuotient.surjective_mk.comp (show Function.Surjective project from fun x => ⟨x,rfl⟩)
  obtain ⟨ε,positive,small⟩ := (@example_11_1_1 Z d).mem_iff.mp member
  refine ⟨SeparationQuotient (GaugeCopy gauge),inferInstance,f,fun x => ball (f x) ε,
    SeparationQuotient.continuous_mk.comp cont,onto,fun _ => isOpen_ball,
    iUnion_eq_univ_iff.mpr ?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨x,mem_ball_self positive⟩
  · intro x
    obtain ⟨A,belongs,inside⟩ := refines x
    refine ⟨A,belongs,fun y hit => inside (small ?_)⟩
    have near : dist (project y) (project x) < ε :=
      (SeparationQuotient.dist_mk (project y) (project x)).symm.trans_lt (mem_ball.mp hit)
    exact (dist_comm (project x) (project y)).trans_lt near

theorem p366_l46 {Z : Type u} [TopologicalSpace Z] (para : RegularParacompact Z)
    (images : ∀ (M : Type u) [MetricSpace M] (f : Z → M),
      Continuous f → Function.Surjective f → SeparableSpace M) : LindelofSpace Z := by
  apply isLindelof_univ_iff.mp
  apply isLindelof_of_countable_subcover
  intro I U opened cover
  obtain ⟨M,metric,f,W,cont,onto,openW,full,refines⟩ :=
    metricCover (v := LargestUniformity para) (corollary_14_4_2 para (C := range U)
      (by rintro _ ⟨i,rfl⟩; exact opened i) (by rw [sUnion_range,univ_subset_iff.mp cover]))
  haveI : SecondCountableTopology M := (theorem_5_3_1 M).mp (images M f cont onto)
  obtain ⟨J,few,covers⟩ := theorem_5_3_2 W openW (univ_subset_iff.mpr full)
  have parent (x : Z) : ∃ i, f ⁻¹' W x ⊆ U i := by
    obtain ⟨_,⟨i,rfl⟩,inside⟩ := refines x
    exact ⟨i,inside⟩
  choose i inside using parent
  refine ⟨i '' J,few.image i,fun z _ => ?_⟩
  obtain ⟨x,selected,hit⟩ := mem_iUnion₂.mp (covers (mem_univ (f z)))
  exact mem_iUnion₂.mpr ⟨i x,mem_image_of_mem i selected,inside x hit⟩
abbrev SeparableMetricImagesOfParacompactGiveLindelof := @p366_l46

private theorem compactCharts {Z : Type*} [UniformSpace Z]
    (uniform : UniformCover {K : Set Z | IsCompact K}) :
    ∃ V : Z → Set Z, (∀ x, IsOpen (V x)) ∧ (⋃ x, V x) = univ ∧
      LocallyFinite V ∧ ∀ x, IsCompact (closure (V x)) := by
  obtain ⟨M,metric,f,W,cont,_,openW,full,refines⟩ := metricCover uniform
  obtain ⟨V,opened,cover,finite,inside⟩ := precise_refinement W openW full
  refine ⟨fun x => f ⁻¹' V x,fun x => (opened x).preimage cont,
    by rw [← preimage_iUnion,cover,preimage_univ],finite.preimage_continuous cont,?_⟩
  intro x
  obtain ⟨K,compact,small⟩ := refines x
  exact (show IsCompact K from compact).closure_of_subset ((preimage_mono (inside x)).trans small)

theorem p371_l49 {Z : Type*} [UniformSpace Z]
    (uniform : UniformCover {K : Set Z | IsCompact K}) : RegularParacompact Z := by
  obtain ⟨V,_,cover,finite,compact⟩ := compactCharts uniform
  have full : ⋃ x, closure (V x) = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨x,hit⟩ := iUnion_eq_univ_iff.mp cover z
    exact ⟨x,subset_closure hit⟩
  refine p371_l53 (fun x => closure (V x)) (fun _ => isClosed_closure) full finite.closure ?_
  intro x
  haveI := isCompact_iff_compactSpace.mp (compact x)
  exact problem_10_2_122
abbrev UniformlyLocallyCompactParacompact := @p371_l49

theorem p376_l58 {Z : Type*} [UniformSpace Z] [PreconnectedSpace Z]
    (uniform : UniformCover {K : Set Z | IsCompact K}) : SigmaCompactSpace Z := by
  obtain ⟨V,opened,cover,finite,compact⟩ := compactCharts uniform
  have near (x : Z) : {y | (V x ∩ V y).Nonempty}.Countable := by
    apply (finite.finite_nonempty_inter_compact (compact x)).countable.mono
    rintro y ⟨z,first,second⟩
    exact ⟨z,second,subset_closure first⟩
  obtain ⟨J,few,full⟩ := countableChartSubcover V opened cover near
  haveI : Countable J := few.to_subtype
  apply SigmaCompactSpace.of_countable (range fun i : J => closure (V i)) (countable_range _)
  · rintro _ ⟨i,rfl⟩
    exact compact i
  · rw [sUnion_range]
    apply iUnion_eq_univ_iff.mpr
    intro z
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp full z
    exact ⟨i,subset_closure hit⟩
abbrev ConnectedUniformlyLocallyCompactSigmaCompact := @p376_l58

theorem p371_l62_counterexample :
    letI := Chapter04.ExcludedPointTopology false
    UniformityLaws (DiagonalFilter Bool) ∧
      (∀ C : Set (Set Bool), (∀ A ∈ C, IsOpen A) → ⋃₀ C = univ → EvenCover C) ∧
      ¬ RegularParacompact Bool := by
  letI := Chapter04.ExcludedPointTopology false
  obtain ⟨laws,_,_,notRegular⟩ := problem_11_1_109_a
  refine ⟨laws,?_,fun para => notRegular para.1⟩
  intro C opened cover
  obtain ⟨A,member,hit⟩ := mem_sUnion.mp (show false ∈ ⋃₀ C by rw [cover]; trivial)
  have full : A = univ := opened A member hit
  exact ⟨univ,univ_mem,fun _ => ⟨A,member,by rw [full]; exact subset_univ _⟩⟩
abbrev EvenCoversDoNotEnsureDiagonalCompatibility := p371_l62_counterexample

-- The topology comes from the uniformity because of Errata Wilansky-105.
theorem p371_l62_corrected {Z : Type*} [UniformSpace Z] (diagonal : 𝓤 Z = DiagonalFilter Z)
    (even : ∀ C : Set (Set Z), (∀ A ∈ C, IsOpen A) → ⋃₀ C = univ → EvenCover C) :
    RegularParacompact Z :=
  p338_l32 fun C opened cover => (p336_l38 diagonal C).mpr (even C opened cover)
abbrev CompatibleDiagonalUniformityAndEvenCoversGiveParacompactness := @p371_l62_corrected
end UniformCovers

private theorem shrinkInParacompact [RegularSpace X] [ParacompactSpace X]
    {F U : Set X} (closed : IsClosed F) (opened : IsOpen U) (inside : F ⊆ U) :
    ∃ K : Set X, IsClosed K ∧ F ⊆ interior K ∧ K ⊆ U := by
  choose A near sealed small using fun x : F =>
    exists_mem_nhds_isClosed_subset (opened.mem_nhds (inside x.property))
  obtain ⟨V,openV,full,finite,refines⟩ := precise_refinement_set closed
    (fun x => interior (A x)) (fun _ => isOpen_interior) (fun x hit =>
      mem_iUnion.mpr ⟨⟨x,hit⟩,mem_interior_iff_mem_nhds.mpr (near ⟨x,hit⟩)⟩)
  refine ⟨closure (⋃ x, V x),isClosed_closure,
    full.trans (interior_maximal subset_closure (isOpen_iUnion openV)),?_⟩
  rw [finite.closure_iUnion]
  exact iUnion_subset fun x => (closure_minimal ((refines x).trans interior_subset)
    (sealed x)).trans (small x)

theorem p371_l20 (para : RegularParacompact X) (F : ℕ → Set X) (closed : ∀ n, IsClosed (F n)) :
    RegularParacompact ↥(⋃ n, F n) := by
  classical
  obtain ⟨regular,refinements⟩ := para
  let S := ⋃ n, F n
  refine ⟨inferInstance,⟨?_⟩⟩
  intro α U opened covers
  choose W ambient trace using fun i => isOpen_induced_iff.mp (opened i)
  have full (n) : F n ⊆ ⋃ i, W i := by
    intro x hit
    obtain ⟨i,member⟩ := iUnion_eq_univ_iff.mp covers (⟨x,mem_iUnion.mpr ⟨n,hit⟩⟩ : S)
    rw [← trace] at member
    exact mem_iUnion.mpr ⟨i,member⟩
  choose V openV coversV finite small using fun n =>
    precise_refinement_set (closed n) W ambient (full n)
  choose K sealed near inside using fun n =>
    shrinkInParacompact (closed n) (isOpen_iUnion (openV n)) (coversV n)
  -- The first closed neighborhood containing a point covers it; its interior stops later levels.
  let T := fun p : ℕ × α => V p.1 p.2 \ ⋃ m < p.1, K m
  have openT (p : ℕ × α) : IsOpen (T p) :=
    (openV _ _).sdiff ((finite_Iio p.1).isClosed_biUnion fun m _ => sealed m)
  refine ⟨ℕ × α,fun p => (Subtype.val : S → X) ⁻¹' T p,
    fun p => (openT p).preimage continuous_subtype_val,iUnion_eq_univ_iff.mpr ?_,?_,?_⟩
  · intro x
    obtain ⟨n,hit⟩ := mem_iUnion.mp x.property
    have existsLevel : ∃ m, x.val ∈ K m := ⟨n,interior_subset (near n hit)⟩
    obtain ⟨i,member⟩ := mem_iUnion.mp (inside _ (Nat.find_spec existsLevel))
    refine ⟨(Nat.find existsLevel,i),member,?_⟩
    intro earlier
    obtain ⟨m,less,belongs⟩ := mem_iUnion₂.mp earlier
    exact Nat.find_min existsLevel less belongs
  · intro x
    obtain ⟨n,hit⟩ := mem_iUnion.mp x.property
    choose N around few using fun m => finite m x.val
    have hood : K n ∩ (⋂ m ∈ Iic n, N m) ∈ 𝓝 x.val :=
      inter_mem (mem_interior_iff_mem_nhds.mp (near n hit))
        ((biInter_mem (finite_Iic n)).mpr fun m _ => around m)
    refine ⟨_,continuous_subtype_val.continuousAt (x := x) hood,
      ((finite_Iic n).biUnion fun m _ => (few m).image (Prod.mk m)).subset ?_⟩
    rintro ⟨m,i⟩ ⟨y,⟨member,away⟩,inK,inN⟩
    have early : m ≤ n := le_of_not_gt fun later => away (mem_iUnion₂.mpr ⟨n,later,inK⟩)
    exact mem_iUnion₂.mpr ⟨m,early,i,⟨y.val,member,mem_iInter₂.mp inN m early⟩,rfl⟩
  · intro p
    refine ⟨p.2,?_⟩
    rw [← trace]
    exact preimage_mono (sdiff_subset.trans (small p.1 p.2))
abbrev ParacompactFSigmaSubspaces := @p371_l20

theorem p371_l58_counterexample :
    letI := Chapter04.ExcludedPointTopology false
    IsProperMap (fun _ : Bool => ()) ∧ Function.Surjective (fun _ : Bool => ()) ∧
      RegularParacompact Unit ∧ ¬ RegularParacompact Bool := by
  letI := Chapter04.ExcludedPointTopology false
  exact ⟨continuous_const.isProperMap,fun _ => ⟨false,rfl⟩,problem_10_2_122,
    fun para => Chapter04.problem_4_1_8_c_corrected false para.1⟩
abbrev PerfectPreimagesMayFailRegularity := p371_l58_counterexample

-- Each chart needs only finitely many members of the original cover.
-- Group the pieces by those original indices after refining downstairs.
private theorem refineAlong [ParacompactSpace Y] {f : X → Y} (cont : Continuous f)
    (U : ι → Set X) (opened : ∀ i, IsOpen (U i)) (W : Y → Set Y)
    (openW : ∀ y, IsOpen (W y)) (full : ⋃ y, W y = univ) (indices : Y → Finset ι)
    (localCover : ∀ y, f ⁻¹' W y ⊆ ⋃ i ∈ indices y, U i) :
    ∃ R : ι → Set X, (∀ i, IsOpen (R i)) ∧ (⋃ i, R i) = univ ∧
      LocallyFinite R ∧ ∀ i, R i ⊆ U i := by
  obtain ⟨V,openV,coversV,finite,small⟩ := precise_refinement W openW full
  let R := fun i => U i ∩ f ⁻¹' (⋃ y ∈ {y | i ∈ indices y}, V y)
  refine ⟨R,fun i => (opened i).inter
    ((isOpen_biUnion fun y _ => openV y).preimage cont),
    iUnion_eq_univ_iff.mpr ?_,?_,fun _ => inter_subset_left⟩
  · intro x
    obtain ⟨y,hit⟩ := iUnion_eq_univ_iff.mp coversV (f x)
    obtain ⟨i,chosen,belongs⟩ := mem_iUnion₂.mp (localCover y (show x ∈ f ⁻¹' W y from small y hit))
    exact ⟨i,belongs,mem_iUnion₂.mpr ⟨y,chosen,hit⟩⟩
  · intro x
    obtain ⟨N,around,few⟩ := finite (f x)
    refine ⟨_,cont.continuousAt (x := x) around,
      (few.biUnion fun y _ => (indices y).finite_toSet).subset ?_⟩
    rintro i ⟨z,⟨_,member⟩,near⟩
    obtain ⟨y,chosen,hit⟩ := mem_iUnion₂.mp member
    exact mem_iUnion₂.mpr ⟨y,⟨f z,hit,near⟩,chosen⟩

-- `[RegularSpace X]` added because of Errata Wilansky-104.
theorem p371_l58_corrected [RegularSpace X] {f : X → Y} (proper : IsProperMap f)
    (para : RegularParacompact Y) : RegularParacompact X := by
  classical
  haveI := para.2
  refine ⟨inferInstance,⟨?_⟩⟩
  intro α U opened covers
  choose indices inside using fun y : Y =>
    (p355_l13 proper (isCompact_singleton (x := y))).elim_finite_subcover U opened
      (by rw [covers]; exact subset_univ _)
  let W := fun y => (f '' (⋃ i ∈ indices y, U i)ᶜ)ᶜ
  have openW (y) : IsOpen (W y) := (proper.isClosedMap _
    (isOpen_biUnion fun i _ => opened i).isClosed_compl).isOpen_compl
  have full : ⋃ y, W y = univ := by
    refine iUnion_eq_univ_iff.mpr fun y => ⟨y,?_⟩
    rintro ⟨x,missing,same⟩
    exact missing (inside y same)
  obtain ⟨R,openR,cover,finite,small⟩ := refineAlong proper.continuous U opened W openW full
    indices (fun _ x hit => Classical.byContradiction fun h => hit ⟨x,h,rfl⟩)
  exact ⟨α,R,openR,cover,finite,fun i => ⟨i,small i⟩⟩
abbrev RegularPerfectPreimagesParacompact := @p371_l58_corrected

theorem p371_l18 [CompactSpace Y] [T2Space Y] {e : X → Y}
    (embedding : IsEmbedding e) (_dense : DenseRange e) [T4Space (X × Y)] :
    RegularParacompact X := by
  classical
  refine ⟨embedding.isInducing.regularSpace,⟨?_⟩⟩
  intro α U opened covers
  choose V openV trace using fun i => embedding.isInducing.isOpen_iff.mp (opened i)
  let missing := (⋃ i, V i)ᶜ
  let graph := {p : X × Y | e p.1 = p.2}
  have closed : IsClosed graph := isClosed_eq (embedding.continuous.comp continuous_fst) continuous_snd
  have outside : IsClosed (Prod.snd ⁻¹' missing : Set (X × Y)) :=
    (isOpen_iUnion openV).isClosed_compl.preimage continuous_snd
  have apart : Disjoint (Prod.snd ⁻¹' missing) graph := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ miss (same : e x = y)
    obtain ⟨i,hit⟩ := iUnion_eq_univ_iff.mp covers x
    rw [← trace i] at hit
    subst y
    exact miss (mem_iUnion.mpr ⟨i,hit⟩)
  obtain ⟨f,zero,one,_⟩ := Chapter04.theorem_4_2_11 outside closed apart
  -- A uniform ball of radius 1/2 around a section sees only graph
  -- points lying in that section's compact upper half-level set.
  let M := range f.curry
  let g : X → M := fun x => ⟨f.curry x,mem_range_self x⟩
  have cont : Continuous g := f.curry.continuous.subtype_mk _
  let K := fun v : M => {y : Y | (1 : ℝ)/2 ≤ v.val y}
  have compact (v : M) : IsCompact (K v) :=
    (isClosed_le continuous_const v.val.continuous).isCompact
  have inside (v : M) : K v ⊆ ⋃ i, V i := by
    rintro y h
    by_contra miss
    obtain ⟨x,eq⟩ := v.property
    change (1 : ℝ)/2 ≤ v.val y at h
    have vanishes : f (x,y) = 0 := zero (show (x,y) ∈ Prod.snd ⁻¹' missing from miss)
    rw [← eq,ContinuousMap.curry_apply,vanishes] at h
    norm_num at h
  choose indices coverK using fun v => (compact v).elim_finite_subcover V openV (inside v)
  let W := fun v : M => ball v (1/2)
  have full : ⋃ v, W v = univ := iUnion_eq_univ_iff.mpr fun v =>
    ⟨v,mem_ball_self (by norm_num : (0 : ℝ) < 1/2)⟩
  have localCover (v : M) : g ⁻¹' W v ⊆ ⋃ i ∈ indices v, U i := by
    intro x hit
    have close : dist (f.curry x) v.val < 1/2 := mem_ball.mp (show g x ∈ ball v (1/2) from hit)
    have estimate := (ContinuousMap.dist_apply_le_dist (e x)).trans_lt close
    have unit : f (x,e x) = 1 := one (show (x,e x) ∈ graph from rfl)
    rw [ContinuousMap.curry_apply,unit,Real.dist_eq,abs_lt] at estimate
    have member : e x ∈ K v := by
      change (1 : ℝ)/2 ≤ v.val (e x)
      linarith [estimate.2]
    obtain ⟨i,chosen,belongs⟩ := mem_iUnion₂.mp (coverK v member)
    exact mem_iUnion₂.mpr ⟨i,chosen,by rw [← trace i]; exact belongs⟩
  haveI : ParacompactSpace M := Chapter14.p338_l24.2
  obtain ⟨R,openR,cover,finite,small⟩ :=
    refineAlong cont U opened W (fun _ => isOpen_ball) full indices localCover
  exact ⟨α,R,openR,cover,finite,fun i => ⟨i,small i⟩⟩
abbrev NormalProductWithCompactificationGivesParacompactness := @p371_l18

theorem normalBetaProduct [T35Space X] [T4Space (X × Chapter08.Beta X)] :
    RegularParacompact X :=
  p371_l18 (e := Chapter08.eta (X := X)) Chapter08.etaEmbedding Chapter08.etaDense

end Wilansky.TopologyForAnalysis.Appendix
