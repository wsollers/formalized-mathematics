import Wilansky.TopologyForAnalysis.Chapter09.Completion
import Wilansky.TopologyForAnalysis.Chapter08.LineModels
import Wilansky.TopologyForAnalysis.Chapter05.GeometricTests
import Wilansky.TopologyForAnalysis.Chapter06.Powers
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace Chapter08 UniformSpace
universe u

def problem_9_2_104_def {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    (f : X → Y) := CompleteSpace Y ∧ IsEmbedding f ∧ DenseRange f
abbrev HCompletion := @problem_9_2_104_def

theorem problem_9_2_104 {X Y : Type*} [source : PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (model : HCompletion f) :
    ∃ d : PseudoMetricSpace X, d.toUniformSpace.toTopologicalSpace = source.toUniformSpace.toTopologicalSpace ∧
      (letI := d; Completes f) :=
  ⟨model.2.1.isInducing.comapPseudoMetricSpace, rfl, model.1,
    ⟨model.2.1.injective, fun _ _ => rfl⟩, model.2.2⟩
abbrev HCompletionByChangingDistance := @problem_9_2_104

private theorem metricModel {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {f : X → Y} (model : HCompletion f) :
    ∃ d : MetricSpace X, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      ‹TopologicalSpace X› ∧ (letI := d.toPseudoMetricSpace; MetricCompletion f) :=
  ⟨model.2.1.comapMetricSpace f, rfl, model.1, ⟨model.2.1.injective, fun _ _ => rfl⟩,
    model.2.2⟩

theorem example_9_2_2_interval : MetricCompletion segmentIn :=
  ⟨inferInstance, ⟨example_8_4_1_interval.1.2.1.injective, fun _ _ => rfl⟩,
    example_8_4_1_interval.1.2.2⟩
abbrev ClosedSegmentCompletesInterior := example_9_2_2_interval

private def rayIn : ℝ → Ici (0:ℝ) :=
  inclusion Ioi_subset_Ici_self ∘ Real.expOrderIso.toHomeomorph

private theorem rayModel : HCompletion rayIn := by
  refine ⟨isClosed_Ici.isComplete.completeSpace_coe,
    (IsEmbedding.inclusion _).comp Real.expOrderIso.toHomeomorph.isEmbedding, ?_⟩
  exact ((denseRange_inclusion_iff _).mpr (closure_Ioi (0:ℝ)).ge).comp
    Real.expOrderIso.surjective.denseRange (continuous_inclusion _)

private theorem notCompactRay : ¬ CompactSpace (Ici (0:ℝ)) :=
  fun compact => not_bddAbove_Ici 0 (isCompact_iff_compactSpace.mpr compact).bddAbove

private theorem circleModel :
    HCompletion (⇑example_8_1_3_interval ∘ ((↑) : interiorSegment → OnePoint interiorSegment)) := by
  haveI : NoncompactSpace interiorSegment :=
    not_compactSpace_iff.mp fun compact => zero_lt_one.not_ge (isCompact_Ioo_iff.mp
      (isCompact_iff_compactSpace.mpr compact))
  exact ⟨inferInstance, example_8_1_3_interval.isEmbedding.comp
    OnePoint.isOpenEmbedding_coe.isEmbedding, example_8_1_3_interval.surjective.denseRange.comp
      OnePoint.denseRange_coe example_8_1_3_interval.continuous⟩

theorem example_9_2_2_circle :
    ∃ d : MetricSpace (↥interiorSegment), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧ (letI := d.toPseudoMetricSpace
        ∃ f : interiorSegment → RoundSphere 1, MetricCompletion f) := by
  obtain ⟨d, unchanged, complete⟩ := metricModel circleModel
  exact ⟨d, unchanged, _, complete⟩
abbrev CompatibleDistanceWithCircularCompletion := example_9_2_2_circle

theorem example_9_2_2_ray :
    ∃ d : MetricSpace (↥interiorSegment), d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced Subtype.val inferInstance ∧ (letI := d.toPseudoMetricSpace
        ∃ f : interiorSegment → Ici (0:ℝ), MetricCompletion f) := by
  obtain ⟨d, unchanged, complete⟩ := metricModel
    (show HCompletion (rayIn ∘ openSegmentLine) from
      ⟨rayModel.1, rayModel.2.1.comp openSegmentLine.isEmbedding,
        rayModel.2.2.comp openSegmentLine.surjective.denseRange rayModel.2.1.continuous⟩)
  exact ⟨d, unchanged, _, complete⟩
abbrev CompatibleDistanceWithRayCompletion := example_9_2_2_ray

theorem example_9_2_2_distinct :
    ¬ Nonempty (unitInterval ≃ₜ RoundSphere 1) ∧
    ¬ Nonempty (unitInterval ≃ₜ ↥(Ici (0:ℝ))) ∧
    ¬ Nonempty (RoundSphere 1 ≃ₜ ↥(Ici (0:ℝ))) := by
  refine ⟨Chapter05.problem_5_2_4_c, ?_, ?_⟩ <;>
    rintro ⟨change⟩ <;> exact notCompactRay
      (change.surjective.compactSpace change.continuous)
abbrev ThreeNonhomeomorphicCompletionTargets := example_9_2_2_distinct

theorem example_9_2_2_self : IsCompletelyMetrizableSpace (↥interiorSegment) :=
  openSegmentLine.isClosedEmbedding.IsCompletelyMetrizableSpace
abbrev OpenSegmentAdmitsCompleteDistance := example_9_2_2_self

theorem problem_9_2_105 :
    HCompletion rayIn ∧ (range rayIn)ᶜ = {⟨0, mem_Ici.mpr le_rfl⟩} ∧
    HCompletion (circleIn ∘ openSegmentLine.symm) ∧
    (range (circleIn ∘ openSegmentLine.symm))ᶜ = {Chapter06.wrap 0} ∧
    ¬ Nonempty (Circle ≃ₜ ↥(Ici (0:ℝ))) := by
  refine ⟨rayModel, ?_, ⟨inferInstance, example_8_4_3_one.1.1.2⟩,
    example_8_4_3_one.2, fun ⟨change⟩ => notCompactRay
      (change.surjective.compactSpace change.continuous)⟩
  ext point
  rw [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]
  change point ∉ range rayIn ↔ point.val = 0
  constructor
  · intro absent
    exact le_antisymm (le_of_not_gt fun positive => absent
      ⟨Real.expOrderIso.symm ⟨point.val, positive⟩, Subtype.ext
        (congrArg (Subtype.val : Ioi (0:ℝ) → ℝ)
          (Real.expOrderIso.apply_symm_apply ⟨point.val, positive⟩))⟩) point.property
  · rintro zero ⟨x, rfl⟩
    exact (Real.exp_pos x).ne' zero
abbrev OnePointHCompletionsNeedNotAgree := problem_9_2_105

variable {M : Type u} [MetricSpace M]

theorem problem_9_2_106_a : SeparableSpace M ↔ ∃ S : Set M, S.Countable ∧ Dense S :=
  ⟨fun _ => exists_countable_dense M, fun witness => ⟨witness⟩⟩
abbrev MetricSeparabilityByCountableDenseSet := @problem_9_2_106_a

def boundedModel (M : Type*) [TopologicalSpace M] :=
  ∃ d : MetricSpace M, d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    ‹TopologicalSpace M› ∧ (letI := d.toPseudoMetricSpace.toUniformSpace; TotallyBounded (univ : Set M))

private theorem boundedPullback {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    [CompactSpace Y] {f : X → Y} (embedding : IsEmbedding f) : boundedModel X := by
  letI := embedding.comapMetricSpace f
  have preserves : Isometry f := fun _ _ => rfl
  exact ⟨embedding.comapMetricSpace f, rfl, (totallyBounded_image_iff
    preserves.isUniformInducing).mp (isCompact_univ.totallyBounded.subset (subset_univ _))⟩

theorem problem_9_2_106_b : boundedModel M ↔ SeparableSpace M := by
  constructor
  · rintro ⟨d, same, covers⟩
    rw [← same]
    letI := d
    letI := d.toPseudoMetricSpace.toUniformSpace
    exact isSeparable_univ_iff.mp covers.isSeparable
  · intro separable
    obtain ⟨f, embedding⟩ := Chapter06.problem_6_6_203 (X := M)
    letI := metrizableSpaceMetric (ℕ → unitInterval)
    exact boundedPullback embedding
abbrev SeparableExactlyPrecompactRemetrizable := @problem_9_2_106_b

theorem problem_9_2_106_c :
    (∃ Y : Type u, ∃ _ : PseudoMetricSpace Y, CompactSpace Y ∧ ∃ e : M → Y, HCompletion e) ↔
      SeparableSpace M := by
  constructor
  · rintro ⟨Y, distance, compact, e, model⟩
    haveI : SeparableSpace Y := isSeparable_univ_iff.mp isCompact_univ.totallyBounded.isSeparable
    haveI := model.2.1.secondCountableTopology
    infer_instance
  · intro separable
    obtain ⟨d, same, covers⟩ := problem_9_2_106_b.mpr separable
    letI := d
    refine ⟨Completion M, inferInstance, (problem_9_2_2 canonicalCompletion).mpr covers,
      (↑), inferInstance, ?_, Completion.denseRange_coe⟩
    rw [← same]
    exact Completion.coe_isometry.isEmbedding
abbrev SeparableExactlyCompactHCompletable := @problem_9_2_106_c

theorem problem_9_2_106_d :
    (∃ Y : Type u, ∃ _ : TopologicalSpace Y, MetrizableSpace Y ∧
      ∃ e : M → Y, Compactification e) ↔ SeparableSpace M := by
  constructor
  · rintro ⟨Y, topology, metrizable, e, compact, embedding, dense⟩
    letI := metrizableSpaceMetric Y
    exact problem_9_2_106_c.mp ⟨Y, inferInstance, compact, e, inferInstance, embedding, dense⟩
  · intro separable
    obtain ⟨d, same, covers⟩ := problem_9_2_106_b.mpr separable
    letI := d
    refine ⟨Completion M, inferInstance, inferInstance, (↑),
      (problem_9_2_2 canonicalCompletion).mpr covers, ?_, Completion.denseRange_coe⟩
    rw [← same]
    exact Completion.coe_isometry.isEmbedding
abbrev SeparableExactlyMetrizablyCompactifiable := @problem_9_2_106_d

abbrev problem_9_2_204_def := @Chapter08.Dominates
abbrev HCompletionDominates := @problem_9_2_204_def

theorem problem_9_2_204_segment_circle :
    Dominates (segmentIn ∘ openSegmentLine.symm) (circleIn ∘ openSegmentLine.symm) ∧
    ¬ Dominates (circleIn ∘ openSegmentLine.symm) (segmentIn ∘ openSegmentLine.symm) := by
  obtain ⟨map, onto, agrees⟩ := example_8_4_1.1
  refine ⟨⟨map, onto, congrArg (fun f => f ∘ openSegmentLine.symm) agrees⟩, ?_⟩
  rintro ⟨reverse, surjective, equation⟩
  apply example_8_4_1.2
  refine ⟨reverse, surjective, funext fun t => ?_⟩
  simpa using congrFun equation (openSegmentLine t)
abbrev SegmentAboveCircleOverLine := problem_9_2_204_segment_circle

private abbrev Half := ↥(Ico (0:ℝ) 1)
private def halfIn : ℝ → Half := inclusion Ioo_subset_Ico_self ∘ openSegmentLine.symm

private theorem halfDense : DenseRange halfIn :=
  ((denseRange_inclusion_iff _).mpr ((Ico_subset_Icc_self).trans
    (closure_Ioo (zero_ne_one : (0:ℝ) ≠ 1)).ge)).comp
      openSegmentLine.symm.surjective.denseRange (continuous_inclusion _)

private theorem halfNoncompact : ¬ CompactSpace Half := fun compact =>
  zero_lt_one.not_ge (isCompact_Ico_iff.mp (isCompact_iff_compactSpace.mpr compact))

theorem problem_9_2_204_half :
    IsCompletelyMetrizableSpace Half ∧ IsEmbedding halfIn ∧ DenseRange halfIn ∧
    Dominates halfIn (circleIn ∘ openSegmentLine.symm) ∧
    ¬ Dominates (circleIn ∘ openSegmentLine.symm) halfIn := by
  haveI : TopologicallyComplete Half := problem_9_1_204
    (by rw [← Ici_inter_Iio]; exact isClosed_Ici.isGδ.inter isOpen_Iio.isGδ)
  exact ⟨IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace,
    (IsEmbedding.inclusion _).comp openSegmentLine.symm.isEmbedding, halfDense,
    ⟨⟨Chapter06.wrapHalf, Chapter06.wrapContinuous.comp (continuous_inclusion Ico_subset_Icc_self)⟩,
      Chapter06.wrapHalfBijective.2, rfl⟩, fun ⟨map, onto, _⟩ =>
        halfNoncompact (onto.compactSpace map.continuous)⟩
abbrev HalfOpenSegmentStrictlyAboveCircle := problem_9_2_204_half

theorem problem_9_2_204_segment_half :
    ¬ Dominates (segmentIn ∘ openSegmentLine.symm) halfIn ∧
    ¬ Dominates halfIn (segmentIn ∘ openSegmentLine.symm) := by
  refine ⟨fun ⟨map, onto, _⟩ => halfNoncompact (onto.compactSpace map.continuous), ?_⟩
  rintro ⟨map, onto, agrees⟩
  have unique : ⇑map = inclusion (show Ico (0:ℝ) 1 ⊆ Icc 0 1 from Ico_subset_Icc_self) :=
    halfDense.equalizer map.continuous (continuous_inclusion Ico_subset_Icc_self) agrees
  obtain ⟨point, hit⟩ := onto 1
  rw [unique] at hit
  exact point.property.2.ne (congrArg Subtype.val hit)
abbrev ClosedAndHalfOpenSegmentsIncomparable := problem_9_2_204_segment_half

private theorem identityComparison {Y : Type*} [TopologicalSpace Y] [T2Space Y] {e : ℝ → Y}
    (embedding : IsEmbedding e) (dense : DenseRange e) (proper : ¬ Function.Surjective e) :
    ¬ Dominates (id : ℝ → ℝ) e ∧ ¬ Dominates e (id : ℝ → ℝ) := by
  constructor
  · rintro ⟨map, onto, agrees⟩
    exact proper (agrees ▸ (show Function.Surjective (⇑map ∘ id) from onto))
  · rintro ⟨map, _, agrees⟩
    have fixed : e ∘ map = id := dense.equalizer (embedding.continuous.comp map.continuous)
      continuous_id (by rw [Function.comp_assoc, agrees]; rfl)
    exact proper fun y => ⟨map y, congrFun fixed y⟩

theorem problem_9_2_204_identity :
    HCompletion (id : ℝ → ℝ) ∧
    (¬ Dominates (id : ℝ → ℝ) halfIn ∧ ¬ Dominates halfIn (id : ℝ → ℝ)) ∧
    (¬ Dominates (id : ℝ → ℝ) (segmentIn ∘ openSegmentLine.symm) ∧
      ¬ Dominates (segmentIn ∘ openSegmentLine.symm) (id : ℝ → ℝ)) ∧
    (¬ Dominates (id : ℝ → ℝ) (circleIn ∘ openSegmentLine.symm) ∧
      ¬ Dominates (circleIn ∘ openSegmentLine.symm) (id : ℝ → ℝ)) := by
  refine ⟨⟨inferInstance, .id, denseRange_id⟩,
    identityComparison problem_9_2_204_half.2.1 halfDense ?_,
    identityComparison example_8_4_3_two.1.1.2.1 example_8_4_3_two.1.1.2.2 ?_,
    identityComparison example_8_4_3_one.1.1.2.1 example_8_4_3_one.1.1.2.2 ?_⟩
  · intro onto
    obtain ⟨x, hit⟩ := onto ⟨0, le_rfl, zero_lt_one⟩
    exact (openSegmentLine.symm x).property.1.ne' (congrArg Subtype.val hit)
  · intro onto
    have missing : (0 : unitInterval) ∈ (range (segmentIn ∘ openSegmentLine.symm))ᶜ := by
      rw [example_8_4_3_two.2]; exact Or.inl rfl
    exact missing (onto 0)
  · intro onto
    have missing := example_8_4_3_one.2
    simp [onto.range_eq] at missing
abbrev IdentityIncomparableWithProperModels := problem_9_2_204_identity

end Wilansky.TopologyForAnalysis.Chapter09
