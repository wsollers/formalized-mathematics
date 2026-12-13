import Bruckner.ElementaryRealAnalysis.Chapter08.FTCExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetricsIntegral
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Examples 13.22–23, 13.30–31 and Exercises 13.6.6, 17. `IccExtend`
is only a way of applying the Chapter 8 integral to functions on a subtype.
The oriented tagged integral includes the primitive's initial value. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter08 Filter MeasureTheory Set Topology

variable {a b : ℝ}

theorem p848_l22 (hab : a ≤ b) (f : ContinuousIntervalMaps a b) (x : Icc a b) :
    OrientedRiemannIntegral (IccExtend hab f) a x.val (∫ t in a..x.val, IccExtend hab f t) := by
  have hc : Continuous (IccExtend hab f) := continuous_IccExtend_iff.mpr f.continuous
  exact (FTCExercises.orientedValue (a := a) (b := x.val)
    (fun h => p533_l42 h hc.continuousOn) (fun h => p533_l42 h hc.continuousOn)).2

abbrev ContinuousIntervalOperatorTaggedValue := @p848_l22

def example_13_22 (hab : a ≤ b) (f : ContinuousIntervalMaps a b) : ℝ :=
  ∫ t in a..b, IccExtend hab f t

abbrev DefiniteIntegralFunctional := @example_13_22

theorem example_13_22_value (hab : a ≤ b) (f : ContinuousIntervalMaps a b) :
    OrientedRiemannIntegral (IccExtend hab f) a b (example_13_22 hab f) :=
  p848_l22 hab f ⟨b, hab, le_rfl⟩

abbrev DefiniteIntegralFunctionalAsTaggedSums := @example_13_22_value

def example_13_23 (hab : a ≤ b) (f : ContinuousIntervalMaps a b) : ContinuousIntervalMaps a b :=
  ⟨fun x => ∫ t in a..x.val, IccExtend hab f t, by
    have hc : Continuous (IccExtend hab f) := continuous_IccExtend_iff.mpr f.continuous
    exact (intervalIntegral.continuous_primitive
      (μ := volume) (fun x y => hc.intervalIntegrable x y) a).comp continuous_subtype_val⟩

abbrev IndefiniteIntegralOperator := @example_13_23

theorem example_13_23_value (hab : a ≤ b) (f : ContinuousIntervalMaps a b) (x : Icc a b) :
    OrientedRiemannIntegral (IccExtend hab f) a x.val (example_13_23 hab f x) :=
  p848_l22 hab f x

abbrev IndefiniteIntegralOperatorAsTaggedSums := @example_13_23_value

private theorem extendDist (hab : a ≤ b) (f g : ContinuousIntervalMaps a b)
    (x : ℝ) (hx : x ∈ Icc a b) : |IccExtend hab f x - IccExtend hab g x| ≤ dist f g := by
  rw [IccExtend_of_mem hab _ hx, IccExtend_of_mem hab _ hx, ← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist _

theorem p851_l33 (hab : a ≤ b) {u : ℕ → ContinuousIntervalMaps a b}
    {f : ContinuousIntervalMaps a b} (hu : Tendsto u atTop (𝓝 f)) :
    Chapter09.UniformLimitOn (fun n => IccExtend hab (u n)) (IccExtend hab f) (Icc a b) := by
  apply (Chapter09.definition_9_9_iff _ _ _).mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hu ε hε)
  exact ⟨N, fun n hn x hx => (extendDist hab (u n) f x hx).trans_lt (hN n hn)⟩

abbrev SupConvergenceImpliesUniformConvergenceOnTheInterval := @p851_l33

theorem example_13_30 (hab : a ≤ b) : Continuous (example_13_22 hab) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  apply (definition_13_26 _ f).mpr
  intro u hu
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Function.comp_def, example_13_22, tendsto_const_nhds]
  · exact (Chapter09.theorem_9_26 h
      (fun n => (continuous_IccExtend_iff.mpr (u n).continuous).continuousOn)
      (p851_l33 hab hu)).2

abbrev IntegrationIsContinuousForTheSupMetric := @example_13_30

theorem exercise_13_6_6 (hab : a ≤ b) (f g : ContinuousIntervalMaps a b) :
    let S := example_13_23 hab
    let e := fun t => IccExtend hab f t - IccExtend hab g t
    let A := fun x : Icc a b => |∫ t in a..x.val, e t|
    let B := fun x : Icc a b => ∫ t in a..x.val, |e t|
    let J := ∫ t in a..b, |e t|
    IsGreatest (range fun x => |f x - g x|) (dist f g) ∧
      IsGreatest (range fun x => |S f x - S g x|) (dist (S f) (S g)) ∧
      (∀ x, |S f x - S g x| = A x) ∧
      IsGreatest (range A) (dist (S f) (S g)) ∧
      (∀ x, A x ≤ B x) ∧ IsGreatest (range B) J ∧
      dist (S f) (S g) ≤ J ∧ J ≤ (b - a) * dist f g := by
  intro S e A B J
  have hf : Continuous (IccExtend hab f) := continuous_IccExtend_iff.mpr f.continuous
  have hg : Continuous (IccExtend hab g) := continuous_IccExtend_iff.mpr g.continuous
  have hi : IntervalIntegrable (fun t => |e t|) volume a b :=
    (hf.sub hg).abs.intervalIntegrable _ _
  have hm := (example_13_10 hab).2 (S f) (S g)
  have he (x : Icc a b) : |S f x - S g x| = A x := by
    exact congrArg abs (intervalIntegral.integral_sub
      (hf.intervalIntegrable a x.val (μ := volume)) (hg.intervalIntegrable a x.val)).symm
  have ha : IsGreatest (range A) (dist (S f) (S g)) := by
    rw [← funext he]
    exact hm
  have hle (x : Icc a b) : A x ≤ B x :=
    intervalIntegral.abs_integral_le_integral_abs x.property.1
  have hb : IsGreatest (range B) J := by
    refine ⟨⟨⟨b, hab, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact intervalIntegral.integral_mono_interval le_rfl x.property.1 x.property.2
      (Eventually.of_forall fun _ => abs_nonneg _) hi
  refine ⟨(example_13_10 hab).2 f g, hm, he, ha, hle, hb, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := ha.1
    exact hx.ge.trans ((hle x).trans (hb.2 (mem_range_self x)))
  · have hi' : IntervalIntegrable (fun _ => dist f g) volume a b :=
      continuous_const.intervalIntegrable _ _
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab hi hi' (extendDist hab f g)

abbrev AllStepsOfThePrimitiveSupremumEstimate := @exercise_13_6_6

theorem p852_l17 (hab : a ≤ b) (f g : ContinuousIntervalMaps a b) :
    dist (example_13_23 hab f) (example_13_23 hab g) ≤ (b - a) * dist f g := by
  obtain ⟨_, _, _, _, _, _, h, h'⟩ := exercise_13_6_6 hab f g
  exact h.trans h'

abbrev IndefiniteIntegralDistanceBound := @p852_l17

theorem example_13_31 (hab : a ≤ b) : Continuous (example_13_23 hab) :=
  (LipschitzWith.of_dist_le' (p852_l17 hab)).continuous

abbrev IndefiniteIntegrationIsSupContinuous := @example_13_31

theorem p852_l46 (hab : a ≤ b) {u : ℕ → ContinuousIntervalMaps a b}
    {f : ContinuousIntervalMaps a b} (hu : Tendsto u atTop (𝓝 f)) :
    Tendsto (fun n => dist (example_13_23 hab (u n)) (example_13_23 hab f)) atTop (𝓝 0) ∧
      Tendsto (example_13_23 hab ∘ u) atTop (𝓝 (example_13_23 hab f)) := by
  have h := ((example_13_31 hab).tendsto f).comp hu
  exact ⟨tendsto_iff_dist_tendsto_zero.mp h, h⟩

abbrev UniformLimitsCommuteWithIndefiniteIntegration := @p852_l46

theorem exercise_13_6_17 :
    let m := metricOfLaws (example_13_14 (show (0 : ℝ) < 1 from zero_lt_one))
    @Continuous (ContinuousIntervalMaps 0 1) ℝ m.toUniformSpace.toTopologicalSpace
      inferInstance (example_13_22 zero_le_one) := by
  refine continuousOfMetricBound13 (example_13_14 zero_lt_one) (example_13_22 zero_le_one) ?_
  intro f g
  have hf : Continuous (IccExtend zero_le_one f) := continuous_IccExtend_iff.mpr f.continuous
  have hg : Continuous (IccExtend zero_le_one g) := continuous_IccExtend_iff.mpr g.continuous
  rw [Real.dist_eq, example_13_22, example_13_22,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact intervalIntegral.abs_integral_le_integral_abs zero_le_one

abbrev IntegrationIsContinuousForTheIntegralMetric := exercise_13_6_17

theorem p853_l07 :
    ∃ K : ContinuousIntervalMaps 0 1 → ContinuousIntervalMaps 0 1,
      ¬ Continuous (example_13_22 zero_le_one ∘ K) := by
  obtain ⟨f, g, _, _, _, hn⟩ := exercise_13_6_13_zero
  let c : ℝ → ContinuousIntervalMaps 0 1 := ContinuousMap.const _
  let K := fun u : ContinuousIntervalMaps 0 1 =>
    c (f (u ⟨0, le_rfl, zero_le_one⟩) / g (u ⟨0, le_rfl, zero_le_one⟩))
  have hc : Continuous c := by
    refine (LipschitzWith.mk_one (f := c) ?_).continuous
    exact fun _ _ => (ContinuousMap.dist_le dist_nonneg).mpr fun _ => le_rfl
  have he : (example_13_22 zero_le_one ∘ K) ∘ c = fun x => f x / g x := by
    funext x
    change (∫ _ in (0 : ℝ)..1, f x / g x) = f x / g x
    simp [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨K, fun h => hn ?_⟩
  rw [← he]
  exact (h.comp hc).continuousAt

abbrev ContinuousIntegrandsAloneDoNotEnsureAContinuousOperator := p853_l07

end Bruckner.ElementaryRealAnalysis.Chapter13
