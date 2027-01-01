import Wilansky.TopologyForAnalysis.Chapter09.Absolute
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology UniformSpace Chapter02
universe u

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

def p194_l19 (embed : X → Y) :=
  CompleteSpace Y ∧ IsometryInto embed ∧ DenseRange embed
abbrev Completes := @p194_l19

def p194_l21 {M : Type*} [MetricSpace M] (embed : X → M) := Completes embed
abbrev MetricCompletion := @p194_l21

theorem p194_l22 {M : Type*} [MetricSpace M] {embed : X → M}
    (completion : MetricCompletion embed) : ∀ x y : X, dist x y = 0 → x = y := by
  intro x y zero
  exact completion.2.1.1 (dist_eq_zero.mp ((completion.2.1.2.dist_eq x y).trans zero))
abbrev MetricCompletionRequiresSeparation := @p194_l22

variable {M N P : Type*} [MetricSpace M] [MetricSpace N] [MetricSpace P]

theorem canonicalCompletion : MetricCompletion ((↑) : M → Completion M) :=
  ⟨inferInstance, ⟨Completion.coe_isometry.injective, Completion.coe_isometry⟩,
    Completion.denseRange_coe⟩

theorem comparison {f : M → N} (completion : MetricCompletion f) :
    ∃ change : Completion M ≃ᵢ N, ∀ x : M, change x = f x := by
  haveI := completion.1
  have preserves := completion.2.1.2
  have extended := preserves.completion_extension
  have agrees (x : M) : Completion.extension f x = f x :=
    Completion.extension_coe preserves.uniformContinuous x
  have onto : Function.Surjective (Completion.extension f) := by
    intro y
    apply extended.isClosedEmbedding.isClosed_range.closure_subset
    apply closure_mono _ (completion.2.2 y)
    rintro _ ⟨x, rfl⟩
    exact ⟨x, agrees x⟩
  exact ⟨{ toEquiv := Equiv.ofBijective _ ⟨extended.injective, onto⟩,
           isometry_toFun := extended }, agrees⟩

theorem theorem_9_2_1 {f : M → N} {g : M → P}
    (first : MetricCompletion f) (second : MetricCompletion g) :
    ∃ change : N ≃ᵢ P, ⇑change ∘ f = g := by
  obtain ⟨left, agreesLeft⟩ := comparison first
  obtain ⟨right, agreesRight⟩ := comparison second
  refine ⟨left.symm.trans right, funext fun x => ?_⟩
  change right (left.symm (f x)) = g x
  rw [← agreesLeft, left.symm_apply_apply, agreesRight]
abbrev MetricCompletionsIsometricOverSource := @theorem_9_2_1

theorem p194_l46 {f : M → N} {g : M → P} (first : MetricCompletion f)
    {left right : N ≃ᵢ P} (agreesLeft : ⇑left ∘ f = g) (agreesRight : ⇑right ∘ f = g) :
    left = right := by
  ext y
  exact congrFun (first.2.2.equalizer left.continuous right.continuous
    (agreesLeft.trans agreesRight.symm)) y
abbrev MetricComparisonUnique := @p194_l46

abbrev axisMetric := PseudoMetricSpace.induced (Prod.fst : ℝ × ℝ → ℝ) inferInstance

theorem example_9_2_1_axis :
    letI := axisMetric
    letI := axisMetric.toUniformSpace.toTopologicalSpace
    Completes (fun x : ℝ => (x, (0:ℝ))) ∧ ¬ T2Space (ℝ × ℝ) := by
  letI := axisMetric
  letI := axisMetric.toPseudoEMetricSpace
  letI := axisMetric.toUniformSpace
  letI := axisMetric.toUniformSpace.toTopologicalSpace
  have projection : Isometry (Prod.fst : ℝ × ℝ → ℝ) := fun _ _ => rfl
  have complete := projection.isUniformInducing.completeSpace_congr
    (show Function.Surjective (Prod.fst : ℝ × ℝ → ℝ) from fun x => ⟨(x,0), rfl⟩)
  refine ⟨⟨complete.mpr inferInstance, ⟨fun _ _ equal => congrArg Prod.fst equal, fun _ _ => rfl⟩,
    Metric.denseRange_iff.mpr ?_⟩, ?_⟩
  · intro point ε positive
    exact ⟨point.1, by change dist point.1 point.1 < ε; rwa [dist_self]⟩
  · intro separated
    have same : Inseparable ((0,0) : ℝ × ℝ) (0,1) :=
      Metric.inseparable_iff.mpr (dist_self (0 : ℝ))
    exact zero_ne_one (congrArg Prod.snd same.eq)
abbrev FirstCoordinatePlaneCompletesLine := example_9_2_1_axis

theorem example_9_2_1_identity [CompleteSpace X] : Completes (id : X → X) :=
  ⟨inferInstance, ⟨Function.injective_id, fun _ _ => rfl⟩, denseRange_id⟩
abbrev IdentityCompletesCompleteSpace := @example_9_2_1_identity

theorem example_9_2_1_distinct :
    letI := axisMetric.toUniformSpace.toTopologicalSpace
    letI := axisMetric.toPseudoEMetricSpace
    ¬ Nonempty (ℝ × ℝ ≃ₜ ℝ) ∧ ¬ Nonempty (ℝ × ℝ ≃ᵢ ℝ) := by
  letI := axisMetric.toUniformSpace.toTopologicalSpace
  letI := axisMetric.toPseudoEMetricSpace
  have impossible (change : ℝ × ℝ ≃ₜ ℝ) := example_9_2_1_axis.2 change.isEmbedding.t2Space
  exact ⟨fun ⟨change⟩ => impossible change, fun ⟨change⟩ => impossible change.toHomeomorph⟩
abbrev SemimetricCompletionsNeedNotBeHomeomorphic := example_9_2_1_distinct

theorem example_9_2_3_closure [CompleteSpace N] {f : M → N} (preserves : Isometry f) :
    MetricCompletion (fun x => (⟨f x, subset_closure (mem_range_self x)⟩ :
      closure (range f))) := by
  refine ⟨isClosed_closure.isComplete.completeSpace_coe,
    ⟨fun _ _ equal => preserves.injective (congrArg Subtype.val equal), fun _ _ => preserves _ _⟩,
    Metric.denseRange_iff.mpr ?_⟩
  intro point ε positive
  obtain ⟨_, ⟨x, rfl⟩, near⟩ := Metric.mem_closure_iff.mp point.property ε positive
  exact ⟨x, near⟩
abbrev ClosureInCompleteMetricIsCompletion := @example_9_2_3_closure

theorem example_9_2_3 (M : Type u) [MetricSpace M] :
    ∃ N : Type u, ∃ _ : MetricSpace N, ∃ f : M → N, MetricCompletion f :=
  ⟨Completion M, inferInstance, (↑), canonicalCompletion⟩
abbrev MetricCompletionExists := example_9_2_3

theorem problem_9_2_2 {f : X → Y} (completion : Completes f) :
    CompactSpace Y ↔ TotallyBounded (univ : Set X) := by
  rw [theorem_9_1_4, and_iff_left completion.1,
    ← totallyBounded_image_iff completion.2.1.2.isUniformInducing, image_univ]
  exact ⟨fun covers => covers.subset (subset_univ _),
    fun covers => completion.2.2.closure_range ▸ covers.closure⟩
abbrev CompactCompletionCriterion := @problem_9_2_2

-- In the closure of the common graph, a point of either original copy
-- determines its opposite coordinate uniquely.
-- Some compatible metric is complete because of Errata Wilansky-054.
theorem problem_9_1_208_corrected :
    TopologicalSpace.IsCompletelyMetrizableSpace M ↔ Chapter08.CechComplete M := by
  constructor
  · intro complete
    exact @problem_9_1_208_forward M (TopologicalSpace.completelyMetrizableMetric M)
      (TopologicalSpace.complete_completelyMetrizableMetric M)
  rintro ⟨K, top, compact, separated, e, embedded, delta⟩
  let includePoint : M → Completion M := (↑)
  have faithful : IsEmbedding includePoint := Completion.coe_isometry.isEmbedding
  let graph (x : M) := (includePoint x, e x)
  let closedGraph := closure (range graph)
  have agrees {y : Completion M} {z : K} (adherent : (y,z) ∈ closedGraph) (x : M) :
      includePoint x = y ↔ e x = z := by
    let F := comap graph (𝓝 (y,z))
    haveI : F.NeBot := by
      apply forall_mem_nonempty_iff_neBot.mp
      rintro _ ⟨U, near, inside⟩
      obtain ⟨_, member, point, rfl⟩ := mem_closure_iff_nhds.mp adherent U near
      exact ⟨point, inside member⟩
    have limit : Tendsto graph F (𝓝 (y,z)) := map_comap_le
    have first : Tendsto includePoint F (𝓝 y) := limit.fst_nhds
    have second : Tendsto e F (𝓝 z) := limit.snd_nhds
    constructor
    · rintro rfl
      have near : F ≤ 𝓝 x := by
        rw [faithful.isInducing.nhds_eq_comap]
        exact map_le_iff_le_comap.mp first
      exact tendsto_nhds_unique ((embedded.continuous.tendsto x).mono_left near) second
    · rintro rfl
      have near : F ≤ 𝓝 x := by
        rw [embedded.isInducing.nhds_eq_comap]
        exact map_le_iff_le_comap.mp second
      exact tendsto_nhds_unique ((faithful.continuous.tendsto x).mono_left near) first
  have projects : range includePoint ⊆ Prod.fst '' closedGraph := by
    rintro _ ⟨x, rfl⟩
    exact ⟨graph x, subset_closure (mem_range_self x), rfl⟩
  obtain ⟨U, opened, identity⟩ := delta.eq_iInter_nat
  let bad (n : ℕ) := Prod.fst '' (closedGraph ∩ Prod.snd ⁻¹' (U n)ᶜ)
  have closed (n : ℕ) : IsClosed (bad n) := isClosedMap_fst_of_compactSpace _
    (isClosed_closure.inter ((opened n).isClosed_compl.preimage continuous_snd))
  have description : range includePoint = ⋂ n, (bad n)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      apply mem_iInter.mpr
      rintro n ⟨⟨y,z⟩, ⟨member, outside⟩, same⟩
      have original : z ∈ range e := ⟨x, (agrees member x).mp same.symm⟩
      rw [identity] at original
      exact outside (mem_iInter.mp original n)
    · intro valid
      have covered := closure_minimal projects
        (isClosedMap_fst_of_compactSpace _ isClosed_closure) (Completion.denseRange_coe y)
      obtain ⟨⟨a,z⟩, member, same⟩ := covered
      have original : z ∈ range e := by
        rw [identity]
        exact mem_iInter.mpr fun n => not_not.mp fun outside =>
          mem_iInter.mp valid n ⟨(a,z), ⟨member, outside⟩, same⟩
      obtain ⟨x, hit⟩ := original
      exact ⟨x, ((agrees member x).mpr hit).trans same⟩
  haveI : TopologicallyComplete (↥(range includePoint)) :=
    problem_9_1_204 (by rw [description]; exact IsGδ.iInter_of_isOpen fun n => (closed n).isOpen_compl)
  haveI : TopologicallyComplete M :=
    faithful.toHomeomorph.isClosedEmbedding.IsCompletelyPseudoMetrizableSpace
  exact TopologicalSpace.IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace
abbrev CompatibleCompleteMetricExactlyCechComplete := @problem_9_1_208_corrected

theorem problem_9_2_101_local (locality : LocallyComplete M) :
    TopologicalSpace.IsCompletelyMetrizableSpace M := by
  have opened := problem_9_1_116
    (show Dense (range ((↑) : M → Completion M)) from Completion.denseRange_coe)
    (localIsometricImage Completion.coe_isometry Completion.coe_isometry.injective locality)
  haveI := problem_9_1_203 opened
  haveI : TopologicallyComplete M :=
    Completion.coe_isometry.isometryEquivOnRange.toHomeomorph.isClosedEmbedding.IsCompletelyPseudoMetrizableSpace
  exact TopologicalSpace.IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace
abbrev LocallyCompleteMetricRemetrization := @problem_9_2_101_local

theorem problem_9_2_101_compact [LocallyCompactSpace M] :
    TopologicalSpace.IsCompletelyMetrizableSpace M :=
  problem_9_2_101_local problem_9_1_117
abbrev LocallyCompactMetricRemetrization := @problem_9_2_101_compact

theorem problem_9_2_102_open {f : X → Y} (completion : Completes f)
    (opened : IsOpen (range f)) : LocallyComplete X := by
  obtain ⟨complete, ⟨one, preserves⟩, _⟩ := completion
  have localRange := problem_9_1_115_open problem_9_1_115_complete opened
  let change : X ≃ᵢ range f :=
    { toEquiv := Equiv.ofInjective f one
      isometry_toFun := fun _ _ => preserves _ _ }
  intro x U near
  obtain ⟨V, around, smaller, completeV⟩ := localRange (change x) _
    (change.toHomeomorph.isOpenMap.image_mem_nhds near)
  have nearImage : change.symm '' V ∈ 𝓝 (change.symm (change x)) :=
    change.symm.toHomeomorph.isOpenMap.image_mem_nhds around
  rw [change.symm_apply_apply] at nearImage
  refine ⟨_, nearImage, ?_,
    (isComplete_image_iff change.symm.isometry.isUniformInducing).mpr completeV⟩
  rintro _ ⟨v, member, rfl⟩
  obtain ⟨u, belongs, rfl⟩ := smaller member
  simpa using belongs
abbrev OpenInSemimetricCompletionImpliesLocallyComplete := @problem_9_2_102_open

-- `f` is a completion by a metric space because of Errata Wilansky-056.
theorem problem_9_2_102_metric {f : M → N} (completion : MetricCompletion f) :
    LocallyComplete M ↔ IsOpen (range f) :=
  ⟨fun locality => problem_9_1_116 completion.2.2
    (localIsometricImage completion.2.1.2 completion.2.1.1 locality),
    problem_9_2_102_open completion⟩
abbrev LocallyCompleteExactlyOpenInMetricCompletion := @problem_9_2_102_metric

theorem problem_9_2_102_counterexample :
    letI := axisMetric
    letI := axisMetric.toUniformSpace.toTopologicalSpace
    LocallyComplete ℝ ∧ Completes (fun x : ℝ => (x, (0:ℝ))) ∧
      ¬ IsOpen (range (fun x : ℝ => (x, (0:ℝ)))) := by
  letI := axisMetric
  letI := axisMetric.toUniformSpace.toTopologicalSpace
  refine ⟨problem_9_1_115_complete, example_9_2_1_axis.1, fun opened => ?_⟩
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened _ (mem_range_self 0)
  obtain ⟨_, equal⟩ := inside (show ((0,1) : ℝ × ℝ) ∈ Metric.ball (0,0) r from
    Metric.mem_ball.mpr ((dist_self (0:ℝ)).trans_lt positive))
  exact zero_ne_one (congrArg Prod.snd equal)
abbrev LocalCompletenessDoesNotForceSaturation := problem_9_2_102_counterexample

end Wilansky.TopologyForAnalysis.Chapter09
