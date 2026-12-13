import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Bruckner.ElementaryRealAnalysis.Chapter13.Complete
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Topology.Homeomorph.Defs

/-! §13.15, Problems 12–13 and Note 385. The printed reciprocal controls
the missing endpoint 0 but not 1. We keep that metric separate from the
correction, which adds the analogous term for the other endpoint. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set TopologicalSpace
open scoped Topology

abbrev p948_l54 : Type := ↥(Ioo (0 : ℝ) 1)
abbrev ReciprocalInterval := p948_l54

-- The graph distance induces the original topology, not necessarily its uniformity.
private abbrev remGraphMetric {X : Type*} [MetricSpace X] (f : X → ℝ) (hf : Continuous f) :
    MetricSpace X := by
  refine MetricSpace.ofDistTopology (fun x y : X => dist x y + dist (f x) (f y))
    ?_ ?_ ?_ ?_ ?_
  · intro x
    simp
  · intro x y
    rw [dist_comm x y, dist_comm (f x) (f y)]
  · intro x y z
    exact (add_le_add (dist_triangle x y z) (dist_triangle (f x) (f y) (f z))).trans_eq
      (add_add_add_comm _ _ _ _)
  · intro s
    constructor
    · intro hs x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs x hx
      refine ⟨ε, hε, fun y hy => hball (Metric.mem_ball.mpr ?_)⟩
      rw [dist_comm]
      exact (le_add_of_nonneg_right dist_nonneg).trans_lt hy
    · intro hs
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      obtain ⟨ε, hε, hsub⟩ := hs x hx
      have hc : Continuous (fun y => dist x y + dist (f x) (f y)) :=
        (continuous_const.dist continuous_id).add (continuous_const.dist hf)
      have hm : ∀ᶠ y in 𝓝 x, dist x y + dist (f x) (f y) < ε :=
        (hc.tendsto x).eventually_lt_const (by simpa using hε)
      exact mem_of_superset hm (fun {y} hy => hsub y hy)
  · intro x y h
    exact dist_eq_zero.mp (le_antisymm
      ((le_add_of_nonneg_right dist_nonneg).trans_eq h) dist_nonneg)

private theorem remGraphCauchy {X : Type*} [MetricSpace X] (f : X → ℝ) (hf : Continuous f)
    (u : ℕ → X) :
    CauchySeq (uniformSpace := (remGraphMetric f hf).toUniformSpace) u ↔
      CauchySeq u ∧ CauchySeq (fun n => f (u n)) := by
  refine (@p872_l16 X (remGraphMetric f hf) u).trans ?_
  rw [p872_l16 u, p872_l16 (fun n => f (u n))]
  change Tendsto (fun i : ℕ × ℕ => dist (u i.1) (u i.2) + dist (f (u i.1)) (f (u i.2)))
    atTop (𝓝 0) ↔ _
  constructor
  · intro h
    exact ⟨squeeze_zero (fun _ => dist_nonneg) (fun _ => le_add_of_nonneg_right dist_nonneg) h,
      squeeze_zero (fun _ => dist_nonneg) (fun _ => le_add_of_nonneg_left dist_nonneg) h⟩
  · rintro ⟨h, k⟩
    have hsum := h.add k
    rw [add_zero] at hsum
    exact hsum

private theorem remLeftContinuous : Continuous (fun x : ReciprocalInterval => 1 / (x : ℝ)) :=
  Continuous.div₀ continuous_const continuous_subtype_val (fun x => x.property.1.ne')

abbrev exercise_13_15_12 : MetricSpace ReciprocalInterval :=
  remGraphMetric (fun x : ReciprocalInterval => 1 / (x : ℝ)) remLeftContinuous

abbrev ReciprocalIntervalMetric := exercise_13_15_12

theorem exercise_13_15_12_formula (x y : ReciprocalInterval) :
    dist x y = |(x : ℝ) - (y : ℝ)| ∧
    @dist _ ReciprocalIntervalMetric.toDist x y =
      |(x : ℝ) - (y : ℝ)| + |1 / (x : ℝ) - 1 / (y : ℝ)| :=
  ⟨Real.dist_eq x.val y.val, congrArg₂ (· + ·) (Real.dist_eq x.val y.val)
    (Real.dist_eq (1 / x.val) (1 / y.val))⟩

abbrev OrdinaryAndReciprocalIntervalDistances := exercise_13_15_12_formula

theorem exercise_13_15_12_a :
    MetricLaws (fun x y : ReciprocalInterval =>
      |(x : ℝ) - (y : ℝ)| + |1 / (x : ℝ) - 1 / (y : ℝ)|) :=
  (definition_13_1_iff _).mpr
    ⟨ReciprocalIntervalMetric, fun x y => (exercise_13_15_12_formula x y).2⟩

abbrev ReciprocalDistanceSatisfiesMetricLaws := exercise_13_15_12_a

theorem exercise_13_15_12_b (u : ℕ → ReciprocalInterval) (x : ReciprocalInterval) :
    @definition_13_15 _ ReciprocalIntervalMetric u x ↔ Tendsto u atTop (𝓝 x) :=
  Iff.rfl

abbrev ReciprocalMetricPreservesAndReflectsLimits := exercise_13_15_12_b

theorem exercise_13_15_12_c (S : Set ReciprocalInterval) :
    @IsOpen _ ReciprocalIntervalMetric.toUniformSpace.toTopologicalSpace S ↔ IsOpen S :=
  Iff.rfl

abbrev ReciprocalMetricHasTheSameOpenSets := exercise_13_15_12_c

theorem exercise_13_15_12_d :
    @IsHomeomorph ReciprocalInterval ReciprocalInterval inferInstance
      ReciprocalIntervalMetric.toUniformSpace.toTopologicalSpace id :=
  IsHomeomorph.id

abbrev IdentityIsAReciprocalIntervalHomeomorphism := exercise_13_15_12_d

private theorem remLeftCauchy (u : ℕ → ReciprocalInterval) :
    CauchySeq (uniformSpace := ReciprocalIntervalMetric.toUniformSpace) u ↔
      CauchySeq u ∧ CauchySeq (fun n => 1 / (u n : ℝ)) :=
  remGraphCauchy _ remLeftContinuous u

private theorem remRealLimit {u : ℕ → ReciprocalInterval} (hu : CauchySeq u) :
    ∃ a : ℝ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := u)).mp hu))

private theorem remPositiveLimit {v : ℕ → ℝ} {a : ℝ} (hv : ∀ n, 0 < v n)
    (ha : Tendsto v atTop (𝓝 a)) (hc : CauchySeq (fun n => 1 / v n)) : 0 < a := by
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hc
  have hm : a * b = 1 := by
    apply tendsto_nhds_unique (ha.mul hb)
    change Tendsto (fun n => v n * (1 / v n)) atTop (𝓝 1)
    rw [show (fun n => v n * (1 / v n)) = fun _ => (1 : ℝ) from
      funext fun n => mul_one_div_cancel (hv n).ne']
    exact tendsto_const_nhds
  refine lt_of_le_of_ne (ge_of_tendsto ha (Eventually.of_forall fun n => (hv n).le)) ?_
  intro he
  rw [← he, zero_mul] at hm
  exact zero_ne_one hm

private theorem remCauchyAtOne {u : ℕ → ReciprocalInterval} (hu : CauchySeq u)
    (h : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 1)) :
    CauchySeq (uniformSpace := ReciprocalIntervalMetric.toUniformSpace) u :=
  (remLeftCauchy u).mpr ⟨hu, ((tendsto_const_nhds (x := (1 : ℝ))).div h one_ne_zero).cauchySeq⟩

-- Term n is 1 − 1/(n+2), starting at 1/2.
def approachOne13 (n : ℕ) : ReciprocalInterval :=
  ⟨1 - (openFractions13 n : ℝ), sub_pos.mpr (openFractions13 n).property.2,
    sub_lt_self _ (openFractions13 n).property.1⟩

abbrev ApproachOneByReflectedUnitFractions := approachOne13

theorem note_385_counterexample :
    CauchySeq approachOne13 ∧ (¬ ∃ x, Tendsto approachOne13 atTop (𝓝 x)) ∧
      CauchySeq (uniformSpace := ReciprocalIntervalMetric.toUniformSpace) approachOne13 := by
  have h₀ : Tendsto (fun n => (openFractions13 n : ℝ)) atTop (𝓝 0) :=
    unitFraction13_tendsto.comp (tendsto_add_atTop_nat 1)
  have h₁ : Tendsto (fun n => (approachOne13 n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h₀
    rw [sub_zero] at h
    exact h
  have hc : CauchySeq approachOne13 :=
    Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := fun n => (approachOne13 n : ℝ))).mp h₁.cauchySeq)
  exact ⟨hc, fun h => (lt_irrefl (1 : ℝ)) ((p834_l10 h₁).mp h).2, remCauchyAtOne hc h₁⟩

abbrev ApproachToOneIsCauchyInBothMetrics := note_385_counterexample

theorem exercise_13_15_12_e_counterexample :
    ¬ @CompleteSpace ReciprocalInterval ReciprocalIntervalMetric.toUniformSpace := by
  intro h
  exact note_385_counterexample.2.1
    ((@definition_13_60_iff _ ReciprocalIntervalMetric).mp h _ note_385_counterexample.2.2)

abbrev PrintedReciprocalMetricIsIncomplete := exercise_13_15_12_e_counterexample

theorem exercise_13_15_12_f (u : ℕ → ReciprocalInterval) (hu : CauchySeq u)
    (hn : ¬ ∃ x, Tendsto u atTop (𝓝 x)) :
    (¬ ∃ x, @definition_13_15 _ ReciprocalIntervalMetric u x) ∧
      (CauchySeq (uniformSpace := ReciprocalIntervalMetric.toUniformSpace) u ↔
        Tendsto (fun n => (u n : ℝ)) atTop (𝓝 1)) := by
  refine ⟨fun ⟨x, hx⟩ => hn ⟨x, (exercise_13_15_12_b u x).mp hx⟩, ?_, remCauchyAtOne hu⟩
  intro he
  obtain ⟨a, ha⟩ := remRealLimit hu
  have h₀ := remPositiveLimit (fun n => (u n).property.1) ha ((remLeftCauchy u).mp he).2
  have h₁ : a ≤ 1 := le_of_tendsto ha (Eventually.of_forall fun n => (u n).property.2.le)
  rcases h₁.eq_or_lt with rfl | hlt
  · exact ha
  · exact False.elim (hn ⟨⟨a, h₀, hlt⟩, tendsto_subtype_rng.mpr ha⟩)

abbrev NonconvergentCauchyStaysCauchyExactlyAtOne := exercise_13_15_12_f

private theorem remRightContinuous :
    Continuous (fun x : ReciprocalInterval => 1 / (1 - (x : ℝ))) :=
  Continuous.div₀ continuous_const (continuous_const.sub continuous_subtype_val)
    (fun x => (sub_pos.mpr x.property.2).ne')

abbrev twoEndpointMetric13 : MetricSpace ReciprocalInterval :=
  @remGraphMetric _ ReciprocalIntervalMetric
    (fun x => 1 / (1 - (x : ℝ))) remRightContinuous

abbrev TwoEndpointIntervalMetric := twoEndpointMetric13

theorem exercise_13_15_12_e_corrected :
    (∀ x y : ReciprocalInterval, @dist _ twoEndpointMetric13.toDist x y =
      |(x : ℝ) - (y : ℝ)| + |1 / (x : ℝ) - 1 / (y : ℝ)| +
        |1 / (1 - (x : ℝ)) - 1 / (1 - (y : ℝ))|) ∧
    @CompleteSpace ReciprocalInterval twoEndpointMetric13.toUniformSpace := by
  refine ⟨fun x y => congrArg₂ (· + ·) (exercise_13_15_12_formula x y).2
    (Real.dist_eq (1 / (1 - x.val)) (1 / (1 - y.val))), ?_⟩
  apply (@definition_13_60_iff _ twoEndpointMetric13).mpr
  intro u hu
  change ∃ x : ReciprocalInterval, Tendsto u atTop (𝓝 x)
  obtain ⟨he, hr⟩ := (@remGraphCauchy _ ReciprocalIntervalMetric _ remRightContinuous u).mp hu
  obtain ⟨hd, hl⟩ := (remLeftCauchy u).mp he
  obtain ⟨a, ha⟩ := remRealLimit hd
  have h₀ := remPositiveLimit (fun n => (u n).property.1) ha hl
  have h₁ : Tendsto (fun n => 1 - (u n : ℝ)) atTop (𝓝 (1 - a)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub ha
  have hpos := remPositiveLimit (fun n => sub_pos.mpr (u n).property.2) h₁ hr
  exact ⟨⟨a, h₀, sub_pos.mp hpos⟩, tendsto_subtype_rng.mpr ha⟩

abbrev BothEndpointReciprocalsGiveACompleteMetric := exercise_13_15_12_e_corrected

theorem note_385_corrected (u : ℕ → ReciprocalInterval) (_hu : CauchySeq u)
    (hn : ¬ ∃ x, Tendsto u atTop (𝓝 x)) :
    ¬ CauchySeq (uniformSpace := twoEndpointMetric13.toUniformSpace) u :=
  fun h => hn ((@definition_13_60_iff _ twoEndpointMetric13).mp
    exercise_13_15_12_e_corrected.2 u h)

abbrev BothEndpointMetricExcludesNonconvergentCauchySequences := note_385_corrected

abbrev p949_l17 (X : Type*) [MetricSpace X] := IsCompletelyMetrizableSpace X
abbrev TopologicallyCompleteMetricSpace := p949_l17

theorem p949_l17_iff (X : Type*) [d : MetricSpace X] :
    TopologicallyCompleteMetricSpace X ↔ ∃ m : MetricSpace X,
      @IsHomeomorph X X d.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id ∧
      @CompleteSpace X m.toUniformSpace := by
  constructor
  · intro h
    obtain ⟨m, ht, hc⟩ := h.complete
    refine ⟨m, ?_, hc⟩
    rw [ht]
    exact @IsHomeomorph.id X d.toUniformSpace.toTopologicalSpace
  · rintro ⟨m, hi, hc⟩
    refine @IsCompletelyMetrizableSpace.mk X d.toUniformSpace.toTopologicalSpace ⟨m, (@TopologicalSpace.ext_iff X m.toUniformSpace.toTopologicalSpace d.toUniformSpace.toTopologicalSpace).mpr ?_, hc⟩
    intro s
    refine ⟨fun hs => @Continuous.isOpen_preimage X X d.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id (@IsHomeomorph.continuous X X d.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id hi) s hs, fun hs => ?_⟩
    have ho := @IsHomeomorph.isOpenMap X X d.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace id hi s hs
    rwa [image_id] at ho

abbrev CompleteMetrizabilityByIdentityHomeomorphism := p949_l17_iff

theorem p949_l15_corrected :
    ¬ CompleteSpace ReciprocalInterval ∧ IsCompletelyMetrizableSpace ReciprocalInterval ∧
      @IsHomeomorph ReciprocalInterval ReciprocalInterval inferInstance
        twoEndpointMetric13.toUniformSpace.toTopologicalSpace id := by
  refine ⟨?_, ⟨⟨twoEndpointMetric13, rfl, exercise_13_15_12_e_corrected.2⟩⟩, IsHomeomorph.id⟩
  intro h
  exact note_385_counterexample.2.1
    ((definition_13_60_iff _).mp h _ note_385_counterexample.1)

abbrev OpenIntervalIsIncompleteButCompletelyMetrizable := p949_l15_corrected

theorem exercise_13_15_13_a (X : Type*) [MetricSpace X] [IsCompletelyMetrizableSpace X] :
    BaireSpace X ∧ ∀ s : ℕ → Set X, (∀ n, IsNowhereDense (s n)) → Dense (⋃ n, s n)ᶜ :=
  ⟨BaireSpace.of_completelyPseudoMetrizable,
    fun _ hs => dense_of_mem_residual (isMeagre_iUnion fun n => (hs n).isMeagre)⟩

abbrev TopologicallyCompleteSpacesSatisfyBaire := exercise_13_15_13_a

theorem exercise_13_15_12_g :
    ¬ CompleteSpace ReciprocalInterval ∧ BaireSpace ReciprocalInterval ∧
      ∀ s : ℕ → Set ReciprocalInterval, (∀ n, IsNowhereDense (s n)) → Dense (⋃ n, s n)ᶜ := by
  letI : IsCompletelyMetrizableSpace ReciprocalInterval := p949_l15_corrected.2.1
  exact ⟨p949_l15_corrected.1, exercise_13_15_13_a ReciprocalInterval⟩

abbrev IncompleteOpenIntervalStillSatisfiesBaire := exercise_13_15_12_g

theorem exercise_13_15_13_b : ¬ IsCompletelyMetrizableSpace ℚ := by
  intro h
  letI : IsCompletelyMetrizableSpace ℚ := h
  letI : BaireSpace ℚ := (exercise_13_15_13_a ℚ).1
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty example_13_111.2.2.2.1

abbrev RationalsAreNotTopologicallyComplete := exercise_13_15_13_b

end Bruckner.ElementaryRealAnalysis.Chapter13
