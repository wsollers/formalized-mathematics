import Bruckner.ElementaryRealAnalysis.Chapter11.CompactContinuity
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExercises
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §13.6.1. The sequential definition, local and global tests, and the
general continuity exercises. For the product exercises we specify the
sum metric's topology explicitly instead of using the default maximum metric. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set Topology

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem p849_l41 (e : X ≃ₜ Y) : Continuous e ∧ Continuous e.symm :=
  ⟨e.continuous, e.symm.continuous⟩

abbrev HomeomorphismAndInverseAreContinuous := @p849_l41

theorem p849_l42 {T : X → Y} (h : Isometry T) :
    Continuous T ∧ ∀ x y, dist (T x) (T y) = dist x y :=
  ⟨h.continuous, h.dist_eq⟩

abbrev IsometryIsContinuousAndPreservesDistances := @p849_l42

theorem definition_13_26 (T : X → Y) (x : X) :
    ContinuousAt T x ↔
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (T ∘ u) atTop (𝓝 (T x)) :=
  tendsto_nhds_iff_seq_tendsto

abbrev MetricContinuityAtBySequences := @definition_13_26

theorem definition_13_26_global (T : X → Y) :
    Continuous T ↔ ∀ x, ContinuousAt T x := continuous_iff_continuousAt

abbrev MetricContinuityEverywhere := @definition_13_26_global

theorem theorem_13_27_i (T : X → Y) (x : X) :
    ContinuousAt T x ↔ ∀ V ∈ 𝓝 (T x), ∃ U ∈ 𝓝 x, T '' U ⊆ V := by
  constructor
  · intro h V hV
    exact ⟨T ⁻¹' V, h.preimage_mem_nhds hV, image_preimage_subset T V⟩
  · intro h
    apply tendsto_def.mpr
    intro V hV
    obtain ⟨U, hU, hUV⟩ := h V hV
    exact mem_of_superset hU (image_subset_iff.mp hUV)

abbrev MetricContinuityByNeighborhoodImages := @theorem_13_27_i

theorem theorem_13_27_ii (T : X → Y) (x : X) :
    ContinuousAt T x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃z⦄, dist z x < δ → dist (T z) (T x) < ε :=
  Metric.continuousAt_iff

abbrev MetricContinuityByPositiveRadii := @theorem_13_27_ii

theorem p850_l24 :
    ∃ f : ℝ → ℝ, Continuous f ∧ ∃ U, IsOpen U ∧ ¬ IsOpen (f '' U) := by
  refine ⟨fun _ => 0, continuous_const, univ, isOpen_univ, ?_⟩
  rw [image_univ, range_const]
  exact not_isOpen_singleton _

abbrev ContinuousMapsNeedNotTakeOpenSetsToOpenSets := p850_l24

theorem theorem_13_28 (T : X → Y) :
    Continuous T ↔ ∀ V, IsOpen V → IsOpen (T ⁻¹' V) := continuous_def

abbrev MetricContinuityByOpenPreimages := @theorem_13_28

theorem exercise_13_6_1_a [DiscreteTopology X] (f : X → ℝ) : Continuous f :=
  continuous_of_discreteTopology

abbrev EveryRealFunctionOnADiscreteSpaceIsContinuous := @exercise_13_6_1_a

theorem exercise_13_6_1_b [DiscreteTopology X] (f : ℝ → X) :
    Continuous f ↔ ∀ x y, f x = f y := by
  rw [← IsLocallyConstant.iff_continuous]
  exact ⟨fun h => h.apply_eq_of_preconnectedSpace, IsLocallyConstant.of_constant f⟩

abbrev RealLineToDiscreteSpaceIffConstant := @exercise_13_6_1_b

theorem note_312 [DiscreteTopology X] :
    (∀ f : X → ℝ, Continuous f) ∧ ∀ g : ℝ → X, Continuous g ↔ ∀ x y, g x = g y :=
  ⟨exercise_13_6_1_a, exercise_13_6_1_b⟩

abbrev DiscreteSourceVersusDiscreteTarget := @note_312

theorem exercise_13_6_2 (T : X → Y) (x : X) :
    (ContinuousAt T x ↔ ∀ V ∈ 𝓝 (T x), ∃ U ∈ 𝓝 x, T '' U ⊆ V) ∧
    (ContinuousAt T x ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃z⦄, dist z x < δ → dist (T z) (T x) < ε) :=
  ⟨theorem_13_27_i T x, theorem_13_27_ii T x⟩

abbrev BothLocalContinuityTests := @exercise_13_6_2

theorem exercise_13_6_3 (T : X → Y) :
    (∀ x, ContinuousAt T x) ↔ ∀ V, IsOpen V → IsOpen (T ⁻¹' V) :=
  (definition_13_26_global T).symm.trans (theorem_13_28 T)

abbrev EverywhereContinuousAtByOpenPreimages := @exercise_13_6_3

theorem exercise_13_6_4 (T : X → Y) :
    Continuous T ↔ ∀ E, IsClosed E → IsClosed (T ⁻¹' E) := continuous_iff_isClosed

abbrev MetricContinuityByClosedPreimages := @exercise_13_6_4

theorem exercise_13_6_5 (A : Set ℝ) (f : ℝ → ℝ) :
    (∀ x y : A, dist x y = |x.val - y.val|) ∧
      (ContinuousOn f A ↔ Continuous (fun x : A => f x)) :=
  ⟨fun x y => Real.dist_eq x.val y.val, continuousOn_iff_continuous_restrict⟩

abbrev RelativeRealContinuityEqualsSubspaceContinuity := exercise_13_6_5

theorem continuousOfMetricBound13 {A : Type*} {d : A → A → ℝ} (hd : MetricLaws d)
    (f : A → Y) (h : ∀ p q, dist (f p) (f q) ≤ d p q) :
    @Continuous A Y (metricOfLaws hd).toUniformSpace.toTopologicalSpace inferInstance f := by
  letI : MetricSpace A := metricOfLaws hd
  exact (LipschitzWith.mk_one (f := f) h).continuous

theorem exercise_13_6_9 (X : Type*) [MetricSpace X] :
    let m := metricOfLaws (exercise_13_2_9_a (X := X) (Y := X))
    @Continuous (X × X) ℝ m.toUniformSpace.toTopologicalSpace inferInstance
      (fun p => dist p.1 p.2) :=
  continuousOfMetricBound13 exercise_13_2_9_a (fun p : X × X => dist p.1 p.2)
    (fun p q => dist_dist_dist_le p.1 p.2 q.1 q.2)

abbrev JointContinuityOfDistanceForSumProduct := exercise_13_6_9

theorem exercise_13_6_10 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    let m := metricOfLaws (exercise_13_2_9_a (X := X) (Y := Y))
    @Continuous (X × Y) X m.toUniformSpace.toTopologicalSpace inferInstance Prod.fst ∧
      @Continuous (X × Y) Y m.toUniformSpace.toTopologicalSpace inferInstance Prod.snd := by
  refine ⟨continuousOfMetricBound13 exercise_13_2_9_a Prod.fst ?_,
    continuousOfMetricBound13 exercise_13_2_9_a Prod.snd ?_⟩
  · exact fun p q => le_add_of_nonneg_right (dist_nonneg (x := p.2) (y := q.2))
  · exact fun p q => le_add_of_nonneg_left (dist_nonneg (x := p.1) (y := q.1))

abbrev ContinuousProjectionsForSumProduct := exercise_13_6_10

theorem exercise_13_6_13 {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) ∧ Continuous (fun x => f x - g x) ∧
      Continuous (fun x => f x * g x) ∧
      ContinuousOn (fun x => f x / g x) {x | g x ≠ 0} ∧
      ((∀ x, g x ≠ 0) → Continuous (fun x => f x / g x)) :=
  ⟨hf.add hg, hf.sub hg, hf.mul hg, fun _ hx =>
    hf.continuousWithinAt.div hg.continuousWithinAt hx, hf.div hg⟩

abbrev ArithmeticOfContinuousRealMetricMaps := @exercise_13_6_13

theorem exercise_13_6_13_zero :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ g 0 = 0 ∧
      ¬ ContinuousAt (fun x => f x / g x) 0 := by
  refine ⟨id, id, continuous_id, continuous_id, rfl, ?_⟩
  intro h
  have ht : Tendsto (fun x : ℝ => x / x) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
      fun x hx => (div_self (show x ≠ 0 from hx)).symm)
  have he := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) ht
  change (0 : ℝ) / 0 = 1 at he
  norm_num at he

abbrev DivisionAtAZeroCanBreakContinuity := exercise_13_6_13_zero

theorem exercise_13_6_14 {f : Y → Z} {g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous (f ∘ g) := hf.comp hg

abbrev CompositionOfContinuousMetricMaps := @exercise_13_6_14

theorem exercise_13_6_14_on {f : Y → Z} {g : X → Y} {A : Set X} {B : Set Y}
    (hf : ContinuousOn f B) (hg : ContinuousOn g A) (h : MapsTo g A B) :
    ContinuousOn (f ∘ g) A := hf.comp hg h

abbrev CompositionWithCompatibleRestrictedDomains := @exercise_13_6_14_on

theorem exercise_13_6_18_a (f : Rn 2 → ℝ) :
    UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y⦄,
      ‖x - y‖ < δ → |f x - f y| < ε := by
  simp only [Metric.uniformContinuous_iff, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs]

abbrev UniformContinuityOnTheEuclideanPlane := exercise_13_6_18_a

variable {K : Set (Rn 2)} {f : Rn 2 → ℝ}

theorem note_318 (hc : IsClosed K) (hb : Bornology.IsBounded K) : IsCompact K :=
  (theorem_11_44 K).mpr ⟨hc, hb⟩

abbrev ClosedBoundedPlaneSetIsCompact := @note_318

theorem exercise_13_6_18_b (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hf : ContinuousOn f K) : UniformContinuousOn f K :=
  (note_318 hc hb).uniformContinuousOn_of_continuous hf

abbrev UniformContinuityOnClosedBoundedPlaneSets := @exercise_13_6_18_b

theorem exercise_13_6_18_c (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (hf : ContinuousOn f K) : Bornology.IsBounded (f '' K) :=
  (p703_l22 (note_318 hc hb) hf).2.2

abbrev BoundedImageOfClosedBoundedPlaneSet := @exercise_13_6_18_c

theorem exercise_13_6_18_d_counterexample :
    ∃ K : Set (Rn 2), ∃ f : Rn 2 → ℝ, IsClosed K ∧ Bornology.IsBounded K ∧
      ContinuousOn f K ∧ ¬ ∃ x ∈ K, IsMaxOn f K x :=
  ⟨∅, fun _ => 0, isClosed_empty, isCompact_empty.isBounded,
    continuous_const.continuousOn, fun ⟨_, hx, _⟩ => hx⟩

abbrev EmptyPlaneSetHasNoMaximumPoint := exercise_13_6_18_d_counterexample

theorem exercise_13_6_18_d_corrected (hne : K.Nonempty) (hc : IsClosed K)
    (hb : Bornology.IsBounded K) (hf : ContinuousOn f K) : ∃ x ∈ K, IsMaxOn f K x :=
  (note_318 hc hb).exists_isMaxOn hne hf

abbrev MaximumOnNonemptyClosedBoundedPlaneSets := @exercise_13_6_18_d_corrected

theorem exercise_13_6_19_def (F : ℕ → X → ℝ) (g : X → ℝ) :
    TendstoUniformly F g atTop ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, |F n x - g x| < ε := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, Real.dist_eq, abs_sub_comm]

abbrev UniformRealSequenceConvergenceOnAMetricSpace := @exercise_13_6_19_def

theorem exercise_13_6_19 {F : ℕ → X → ℝ} {g : X → ℝ}
    (hc : ∀ n, Continuous (F n)) (hu : TendstoUniformly F g atTop) : Continuous g :=
  hu.continuous (Eventually.of_forall hc).frequently

abbrev UniformLimitOfContinuousRealMetricMaps := @exercise_13_6_19

end Bruckner.ElementaryRealAnalysis.Chapter13
