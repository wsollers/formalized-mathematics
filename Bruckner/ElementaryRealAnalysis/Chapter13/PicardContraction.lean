import Bruckner.ElementaryRealAnalysis.Chapter13.Complete
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Bruckner.ElementaryRealAnalysis.Chapter13.PicardRectangle
import Mathlib.Tactic.Ring

/-! The book's C₁ contains all the continuous graphs in the strip with the
prescribed initial value, not just the Lipschitz curves in `ODE.FunSpace`.
The time interval is allowed to be asymmetric up to the last estimate. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Metric
open Chapter08 (OrientedRiemannIntegral)
open scoped NNReal

variable {a b x₀ y₀ : ℝ} {c : Icc a b} {r K M δ : ℝ≥0} {f : ℝ → ℝ → ℝ}

def p902_l23 (c : Icc a b) (y₀ : ℝ) (r : ℝ≥0) : Set (ContinuousIntervalMaps a b) :=
  {φ | φ c = y₀ ∧ ∀ x, |φ x - y₀| ≤ r}

abbrev PicardStrip := @p902_l23

theorem p902_l26 (c : Icc a b) (y₀ : ℝ) (r : ℝ≥0) :
    (PicardStrip c y₀ r).Nonempty ∧ IsClosed (PicardStrip c y₀ r) ∧
      CompleteSpace ↥(PicardStrip c y₀ r) := by
  have hc : IsClosed (PicardStrip c y₀ r) := by
    rw [PicardStrip, p902_l23, setOf_and, setOf_forall]
    exact (isClosed_eq (continuous_eval_const c) continuous_const).inter
      (isClosed_iInter fun x => isClosed_le
        ((continuous_eval_const x).sub continuous_const).abs continuous_const)
  refine ⟨⟨ContinuousMap.const _ y₀, rfl, fun x => ?_⟩, hc, (theorem_13_64 _).mpr hc⟩
  change |y₀ - y₀| ≤ r
  simpa only [sub_self, abs_zero] using r.coe_nonneg

abbrev PicardStripNonemptyClosedAndComplete := @p902_l26

namespace Picard

abbrev curve (u : ↥(PicardStrip c y₀ r)) : ℝ → ℝ :=
  IccExtend (c.property.1.trans c.property.2) u.val

abbrev ConstantExtensionOfStripCurve := @curve

theorem curve_continuous (u : ↥(PicardStrip c y₀ r)) : Continuous (curve u) :=
  continuous_IccExtend_iff.mpr u.val.continuous

abbrev ContinuousStripExtension := @curve_continuous

theorem curve_mem (u : ↥(PicardStrip c y₀ r)) (t : ℝ) (ht : t ∈ Icc a b) :
    curve u t ∈ closedBall y₀ r := by
  rw [mem_closedBall, Real.dist_eq, curve, IccExtend_of_mem _ _ ht]
  exact u.property.2 _

abbrev StripCurveStaysInStateBall := @curve_mem

abbrev fieldAlong (f : ℝ → ℝ → ℝ) (u : ↥(PicardStrip c y₀ r)) (t : ℝ) : ℝ :=
  f t (curve u t)

abbrev FieldAlongStripCurve := @fieldAlong

theorem trace_continuous (h : IsPicardLindelof f c y₀ r 0 K M)
    (u : ↥(PicardStrip c y₀ r)) : ContinuousOn (fieldAlong f u) (Icc a b) :=
  ODE.continuousOn_comp (f := f) (α := curve u) h.continuousOn_uncurry (curve_continuous u).continuousOn
    (fun _ ht => curve_mem u _ ht)

abbrev ContinuousStripIntegrand := @trace_continuous

theorem time_bound (x c : Icc a b) : |(x : ℝ) - c| ≤ max (b - c) (c - a) :=
  abs_sub_le_max_sub x.property.1 x.property.2 _

abbrev MaximumTimeIncrement := @time_bound

theorem absolute_estimate {g : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn g (uIcc a b))
    (h : ∀ t ∈ uIcc a b, |g t| ≤ L) :
    OrientedRiemannIntegral (fun t => |g t|) a b (∫ t in a..b, |g t|) ∧
      |∫ t in a..b, g t| ≤ |(∫ t in a..b, |g t|)| ∧
      |(∫ t in a..b, |g t|)| ≤ L * |b - a| := by
  refine ⟨(oriented hc.abs).mpr rfl, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_abs_integral_norm
        (f := g) (a := a) (b := b) (μ := MeasureTheory.volume))
  · rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Real.norm_eq_abs, abs_abs]
    exact h t (Ioc_subset_Icc_self ht)

abbrev TwoSidedIntegralMajorant := @absolute_estimate

end Picard

open Picard

theorem p902_l27 (h : IsPicardLindelof f c y₀ r 0 K M) (u : ↥(PicardStrip c y₀ r)) :
    ContinuousOn (PicardOperator f c y₀ (curve u)) (Icc a b) ∧
      PicardOperator f c y₀ (curve u) c = y₀ ∧
      ∀ x : Icc a b, OrientedRiemannIntegral (fieldAlong f u) c x
        (PicardOperator f c y₀ (curve u) x - y₀) := by
  refine ⟨fun t ht => ?_, ODE.picard_apply₀, fun x => ?_⟩
  · exact (ODE.hasDerivWithinAt_picard_Icc c.property h.continuousOn_uncurry
      (curve_continuous u).continuousOn (curve_mem u) y₀ ht).continuousWithinAt
  · apply (oriented ((trace_continuous h u).mono (uIcc_subset_Icc c.property x.property))).mpr
    exact add_sub_cancel_left _ _

abbrev PicardOperatorIsContinuousInTimeAndAnchored := @p902_l27

theorem p902_l29_corrected (h : IsPicardLindelof f c y₀ r 0 K M)
    (u : ↥(PicardStrip c y₀ r)) (x : Icc a b) :
    |PicardOperator f c y₀ (curve u) x - y₀| = |∫ t in (c : ℝ)..x, fieldAlong f u t| ∧
    |∫ t in (c : ℝ)..x, fieldAlong f u t| ≤ |(∫ t in (c : ℝ)..x, |fieldAlong f u t|)| ∧
    |(∫ t in (c : ℝ)..x, |fieldAlong f u t|)| ≤ (K : ℝ) * |(x : ℝ) - c| ∧
    (K : ℝ) * |(x : ℝ) - c| ≤ r := by
  have hs := uIcc_subset_Icc c.property x.property
  have he := absolute_estimate ((trace_continuous h u).mono hs) (L := K) (by
    intro t ht
    rw [← Real.norm_eq_abs]
    exact h.norm_le t (hs ht) _ (curve_mem u _ (hs ht)))
  refine ⟨congrArg abs (add_sub_cancel_left _ _), he.2.1, he.2.2,
    (mul_le_mul_of_nonneg_left (time_bound x c) K.coe_nonneg).trans ?_⟩
  simpa only [NNReal.coe_zero, sub_zero] using h.mul_max_le

abbrev PicardDisplacementBoundForBothOrientations := @p902_l29_corrected

def p902_l47 (h : IsPicardLindelof f c y₀ r 0 K M) :
    ↥(PicardStrip c y₀ r) → ↥(PicardStrip c y₀ r) := by
  intro u
  refine ⟨⟨fun x => PicardOperator f c y₀ (curve u) x, (p902_l27 h u).1.restrict⟩,
    (p902_l27 h u).2.1, fun x => ?_⟩
  obtain ⟨he, h₁, h₂, h₃⟩ := p902_l29_corrected h u x
  exact he.le.trans (h₁.trans (h₂.trans h₃))

abbrev PicardSelfMap := @p902_l47

theorem p903_l06_corrected (h : IsPicardLindelof f c y₀ r 0 K M)
    (u v : ↥(PicardStrip c y₀ r)) (x : Icc a b) :
    IsGreatest (range fun z => |u.val z - v.val z|) (dist u v) ∧
    |(PicardSelfMap h u).val x - (PicardSelfMap h v).val x| ≤
      |(∫ t in (c : ℝ)..x, |fieldAlong f u t - fieldAlong f v t|)| ∧
    |(∫ t in (c : ℝ)..x, |fieldAlong f u t - fieldAlong f v t|)| ≤
      (M : ℝ) * max (b - c) (c - a) * dist u v := by
  have hs := uIcc_subset_Icc c.property x.property
  have hu := (trace_continuous h u).mono hs
  have hv := (trace_continuous h v).mono hs
  have he := absolute_estimate (hu.sub hv) (L := (M : ℝ) * dist u v) (by
    intro t ht
    have h' := h.lipschitzOnWith t (hs ht)
    change |f t (curve u t) - f t (curve v t)| ≤ (M : ℝ) * dist u v
    rw [← Real.dist_eq]
    refine (h'.dist_le_mul _ (curve_mem u t (hs ht)) _ (curve_mem v t (hs ht))).trans
      (mul_le_mul_of_nonneg_left ?_ M.coe_nonneg)
    unfold curve
    rw [IccExtend_of_mem _ _ (hs ht), IccExtend_of_mem _ _ (hs ht)]
    exact ContinuousMap.dist_apply_le_dist (⟨t, hs ht⟩ : Icc a b))
  refine ⟨(example_13_10 (c.property.1.trans c.property.2)).2 u.val v.val, ?_,
    he.2.2.trans ?_⟩
  · change |(y₀ + ∫ t in (c : ℝ)..x, fieldAlong f u t) -
        (y₀ + ∫ t in (c : ℝ)..x, fieldAlong f v t)| ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      hu.intervalIntegrable hv.intervalIntegrable]
    exact he.2.1
  · calc
      _ ≤ (M : ℝ) * dist u v * max (b - c) (c - a) :=
        mul_le_mul_of_nonneg_left (time_bound x c) (mul_nonneg M.coe_nonneg dist_nonneg)
      _ = _ := by ring

abbrev PicardPointwiseDifferenceForBothOrientations := @p903_l06_corrected

theorem p903_l16 (h : IsPicardLindelof f (center x₀ δ) y₀ (K * δ) 0 K M)
    (u v : ↥(PicardStrip (center x₀ δ) y₀ (K * δ))) :
    dist (PicardSelfMap h u) (PicardSelfMap h v) ≤ (M : ℝ) * δ * dist u v := by
  change dist (PicardSelfMap h u).val (PicardSelfMap h v).val ≤ _
  apply (ContinuousMap.dist_le
    (mul_nonneg (mul_nonneg M.coe_nonneg δ.coe_nonneg) dist_nonneg)).mpr
  intro x
  obtain ⟨_, h₁, h₂⟩ := p903_l06_corrected h u v x
  rw [Real.dist_eq]
  simpa [Picard.center] using h₁.trans h₂

abbrev PicardMaximumMetricEstimate := @p903_l16

/- The existential differential-form API alone forgets the range bound.
Use the fixed point underlying Picard–Lindelöf, before that information
is forgotten, and embed it into the book's larger space. -/
private theorem lindelof_in_strip (h : IsPicardLindelof f c y₀ r 0 K M) :
    ∃ u, Function.IsFixedPt (PicardSelfMap h) u := by
  have h₀ : y₀ ∈ closedBall y₀ ((0 : ℝ≥0) : ℝ) := mem_closedBall_self le_rfl
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next h h₀
  have ha : α.toContinuousMap ∈ PicardStrip c y₀ r := by
    refine ⟨α.apply_of_zero, fun t => ?_⟩
    have ht := α.mem_closedBall (t := t) h.mul_max_le
    rw [mem_closedBall, Real.dist_eq] at ht
    exact ht
  refine ⟨⟨α.toContinuousMap, ha⟩, ?_⟩
  unfold Function.IsFixedPt
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact ((ODE.FunSpace.isFixedPt_next_iff h h₀).mp hα t).symm

theorem p903_l17 (h : IsPicardLindelof f (center x₀ δ) y₀ (K * δ) 0 K M)
    (hm : M * δ < 1) :
    ContractingWith (M * δ) (PicardSelfMap h) ∧
      ∃! u, Function.IsFixedPt (PicardSelfMap h) u := by
  have hc : ContractingWith (M * δ) (PicardSelfMap h) :=
    ⟨hm, LipschitzWith.of_dist_le_mul (p903_l16 h)⟩
  obtain ⟨u, hu⟩ := lindelof_in_strip h
  exact ⟨hc, u, hu, fun _ hv => hc.fixedPoint_unique' hv hu⟩

abbrev PicardContractionAndUniqueFixedPoint := @p903_l17

/-! The two printed middle terms are signed integrals of absolute values.
Take f(t,y) = y, initial value 0 at time 0, M = K = 1, δ = 1/2.
Both t ↦ t and t ↦ 0 belong to C₁, but the proposed majorant at the
left endpoint is strictly negative in both displays. -/

namespace Picard

abbrev origin : Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨0, by norm_num⟩

abbrev HalfIntervalOrigin := origin

theorem reversed_negative :
    OrientedRiemannIntegral (fun t => |t|) 0 (-(1 / 2))
      (∫ t in (0 : ℝ)..(-(1 / 2)), |t|) ∧
      (∫ t in (0 : ℝ)..(-(1 / 2)), |t|) < 0 := by
  have hc : Continuous (fun t : ℝ => |t|) := continuous_id.abs
  refine ⟨(oriented hc.continuousOn).mpr rfl, ?_⟩
  rw [intervalIntegral.integral_symm (-(1 / 2)) 0, neg_lt_zero]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun _ ht => abs_pos.mpr ht.2.ne) (by norm_num)

abbrev NegativeBackwardIntegralOfAbsoluteTime := reversed_negative

end Picard

theorem p902_l29_counterexample :
    IsPicardLindelof (fun _ y : ℝ => y) origin 0 (1 / 2) 0 1 1 ∧
    (1 : ℝ≥0) * (1 / 2) < 1 ∧
    (⟨fun t => t.val, continuous_subtype_val⟩ : ContinuousIntervalMaps (-(1 / 2)) (1 / 2)) ∈
      PicardStrip origin 0 (1 / 2) ∧
    (∫ t in (0 : ℝ)..(-(1 / 2)), |t|) <
      |PicardOperator (fun _ y => y) 0 0 id (-(1 / 2)) - 0| := by
  refine ⟨⟨?_, fun _ _ => continuousOn_const, ?_, ?_⟩, by norm_num, ⟨rfl, ?_⟩,
    reversed_negative.2.trans_le (abs_nonneg _)⟩
  · intro t ht
    exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ => by simp
  · intro t ht y hy
    rw [mem_closedBall, Real.dist_eq, sub_zero] at hy
    rw [Real.norm_eq_abs]
    exact hy.trans (by norm_num)
  · norm_num [origin]
  · intro t
    change |t.val - 0| ≤ ((1 / 2 : ℝ≥0) : ℝ)
    rw [sub_zero, abs_le]
    simpa using t.property

abbrev SignedAbsoluteIntegralFailsToBoundPicardDisplacement := p902_l29_counterexample

theorem p903_l06_counterexample :
    IsPicardLindelof (fun _ y : ℝ => y) origin 0 (1 / 2) 0 1 1 ∧
    (1 : ℝ≥0) * (1 / 2) < 1 ∧
    (⟨fun t => t.val, continuous_subtype_val⟩ : ContinuousIntervalMaps (-(1 / 2)) (1 / 2)) ∈
      PicardStrip origin 0 (1 / 2) ∧
    ContinuousMap.const _ (0 : ℝ) ∈ PicardStrip origin 0 (1 / 2) ∧
    (∫ t in (0 : ℝ)..(-(1 / 2)), |t - 0|) <
      |PicardOperator (fun _ y => y) 0 0 id (-(1 / 2)) -
        PicardOperator (fun _ y => y) 0 0 (fun _ => 0) (-(1 / 2))| := by
  obtain ⟨h, hm, hu, _⟩ := p902_l29_counterexample
  refine ⟨h, hm, hu, ⟨rfl, fun _ => ?_⟩, lt_of_lt_of_le ?_ (abs_nonneg _)⟩
  · change |(0 : ℝ) - 0| ≤ ((1 / 2 : ℝ≥0) : ℝ)
    norm_num
  · simpa only [sub_zero] using reversed_negative.2

abbrev SignedAbsoluteIntegralFailsToBoundPicardDifferences := p903_l06_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter13
