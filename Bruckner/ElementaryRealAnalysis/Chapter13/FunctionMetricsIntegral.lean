import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.ProjIcc

/-! Example 13.14 and Exercises 13.3.4–5. Extension by endpoint values
lets Chapter 8's tagged integrals act on functions whose domain is exactly
the closed interval. The integral metric requires a nondegenerate interval. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter08 Set MeasureTheory

variable {a b : ℝ}

private def area (a b : ℝ) (f g : ℝ → ℝ) := ∫ t in a..b, |f t - g t|

private theorem areaRiemann {f g : ℝ → ℝ}
    (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b) :
    HasRiemannIntegral (fun t => |f t - g t|) a b (area a b f g) := by
  have h : RiemannIntegrable (fun t => f t - g t) a b := by
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using (theorem_8_23 hf hg 1 (-1)).1
  exact (riemannIntegral_iff (corollary_8_21 h)).mpr rfl

private theorem areaTriangle {f g h : ℝ → ℝ}
    (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b)
    (hh : RiemannIntegrable h a b) : area a b f g ≤ area a b f h + area a b h g := by
  have hfg := areaRiemann hf hg
  have hfh := (theorem_8_17_value (areaRiemann hf hh)).1
  have hhg := (theorem_8_17_value (areaRiemann hh hg)).1
  unfold area
  rw [← intervalIntegral.integral_add hfh hhg]
  exact intervalIntegral.integral_mono_on hfg.1.le (theorem_8_17_value hfg).1
    (hfh.add hhg) (fun t _ => abs_sub_le (f t) (h t) (g t))

private theorem areaComm (a b : ℝ) (f g : ℝ → ℝ) : area a b f g = area a b g f :=
  intervalIntegral.integral_congr fun t _ => abs_sub_comm (f t) (g t)

private theorem areaSelf (a b : ℝ) (f : ℝ → ℝ) : area a b f f = 0 := by
  simp [area]

def p830_l08 (hab : a < b) (f g : ContinuousIntervalMaps a b) : ℝ :=
  area a b (IccExtend hab.le f) (IccExtend hab.le g)

abbrev ContinuousAreaDistance := @p830_l08

private theorem extendedContinuous (hab : a < b) (f : ContinuousIntervalMaps a b) :
    Continuous (IccExtend hab.le f) := continuous_IccExtend_iff.mpr f.continuous

private theorem extendedRiemann (hab : a < b) (f : ContinuousIntervalMaps a b) :
    RiemannIntegrable (IccExtend hab.le f) a b :=
  p533_l42 hab (extendedContinuous hab f).continuousOn

theorem p830_l08_riemann (hab : a < b) (f g : ContinuousIntervalMaps a b) :
    HasRiemannIntegral (fun t => |IccExtend hab.le f t - IccExtend hab.le g t|)
      a b (ContinuousAreaDistance hab f g) :=
  areaRiemann (extendedRiemann hab f) (extendedRiemann hab g)

abbrev AreaBetweenContinuousGraphsByTaggedSums := @p830_l08_riemann

theorem example_13_14 (hab : a < b) : MetricLaws (ContinuousAreaDistance hab) := by
  refine ⟨fun _ _ => intervalIntegral.integral_nonneg hab.le (fun _ _ => abs_nonneg _),
    ?_, fun f g => areaComm _ _ _ _, fun f g h =>
      areaTriangle (extendedRiemann hab f) (extendedRiemann hab g) (extendedRiemann hab h)⟩
  intro f g
  constructor
  · intro hz
    apply ContinuousMap.ext
    intro t
    by_contra hne
    have hp : 0 < ContinuousAreaDistance hab f g := by
      refine intervalIntegral.integral_pos hab
        ((extendedContinuous hab f).sub (extendedContinuous hab g)).abs.continuousOn
        (fun _ _ => abs_nonneg _) ⟨t.val, t.property, ?_⟩
      rw [IccExtend_of_mem hab.le _ t.property, IccExtend_of_mem hab.le _ t.property]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    exact hp.ne' hz
  · rintro rfl
    exact areaSelf _ _ _

abbrev IntegratedVerticalDistanceIsAMetric := @example_13_14

theorem p830_l12_degenerate (a : ℝ) :
    ∃ f g : ContinuousIntervalMaps a a, f ≠ g ∧
      OrientedRiemannIntegral
        (fun t => |IccExtend le_rfl f t - IccExtend le_rfl g t|) a a 0 := by
  let f : ContinuousIntervalMaps a a := ⟨fun _ => 0, continuous_const⟩
  let g : ContinuousIntervalMaps a a := ⟨fun _ => 1, continuous_const⟩
  refine ⟨f, g, ?_, by simp [OrientedRiemannIntegral, p492_l15]⟩
  intro he
  exact zero_ne_one (show (0 : ℝ) = 1 from
    congrArg (fun u : ContinuousIntervalMaps a a => u ⟨a, le_rfl, le_rfl⟩) he)

abbrev ZeroLengthIntervalsWouldLoseSeparation := p830_l12_degenerate

private theorem areaOfFormula (hab : a < b) (f g : ContinuousIntervalMaps a b)
    (u : ℝ → ℝ) (hu : ∀ t : Icc a b, |f t - g t| = u t) :
    ContinuousAreaDistance hab f g = ∫ t in a..b, u t := by
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab.le] at ht
  dsimp only
  rw [IccExtend_of_mem hab.le _ ht, IccExtend_of_mem hab.le _ ht]
  exact hu ⟨t, ht⟩

private theorem maximumOfFormula (hab : a < b) (f g : ContinuousIntervalMaps a b)
    (z : Icc a b) (M : ℝ) (hz : |f z - g z| = M)
    (hu : ∀ t, |f t - g t| ≤ M) : dist f g = M :=
  ((example_13_10 hab.le).2 f g).unique
    ⟨⟨z, hz⟩, by rintro _ ⟨t, rfl⟩; exact hu t⟩

theorem p830_l12 :
    ∃ f g : ContinuousIntervalMaps 0 1,
      (∀ t, f t = t.val ∧ g t = t.val ^ 2) ∧
      ContinuousAreaDistance zero_lt_one f g = 1 / 6 ∧ dist f g = 1 / 4 := by
  let f : ContinuousIntervalMaps 0 1 := ⟨Subtype.val, continuous_subtype_val⟩
  let g : ContinuousIntervalMaps 0 1 := ⟨fun t => t.val ^ 2, continuous_subtype_val.pow 2⟩
  have he (t : Icc (0 : ℝ) 1) : |f t - g t| = t.val - t.val ^ 2 := by
    change |t.val - t.val ^ 2| = _
    apply abs_of_nonneg
    nlinarith [t.property.1, t.property.2]
  refine ⟨f, g, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rw [areaOfFormula zero_lt_one f g (fun t => t - t ^ 2) he,
      intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun t : ℝ => t ^ 2)
        (continuous_id.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _)]
    norm_num [_root_.integral_id, _root_.integral_pow]
  · refine maximumOfFormula zero_lt_one f g ⟨1 / 2, by norm_num⟩ _ ?_ ?_
    · rw [he]
      norm_num
    · intro t
      rw [he]
      nlinarith [sq_nonneg (t.val - 1 / 2)]

abbrev IdentityAndSquareHaveAreaOneSixthAndMaximumOneQuarter := p830_l12

theorem p830_l21 (hab : a < b) :
    ¬ ∀ f g : ContinuousIntervalMaps a b,
      ContinuousAreaDistance hab f g =
        BoundedSupDistance (IncludeContinuousInBounded f) (IncludeContinuousInBounded g) := by
  intro h
  have hd (f g : ContinuousIntervalMaps a b) :=
    (h f g).trans ((p829_l10 hab.le).2 f g)
  let z : ContinuousIntervalMaps a b := ⟨fun _ => 0, continuous_const⟩
  let c : ContinuousIntervalMaps a b := ⟨fun _ => 1, continuous_const⟩
  let r : ContinuousIntervalMaps a b :=
    ⟨fun t => t.val - a, continuous_subtype_val.sub continuous_const⟩
  let y : Icc a b := ⟨b, hab.le, le_rfl⟩
  have hc (t : Icc a b) : |c t - z t| = 1 := by simp [c, z]
  have hr (t : Icc a b) : |r t - z t| = t.val - a := by
    change |t.val - a - 0| = _
    rw [sub_zero, abs_of_nonneg (sub_nonneg.mpr t.property.1)]
  have h₁ := hd c z
  rw [areaOfFormula hab c z (fun _ => 1) hc, _root_.integral_one,
    maximumOfFormula hab c z y 1 (hc y) (fun t => (hc t).le)] at h₁
  have h₂ := hd r z
  rw [areaOfFormula hab r z (fun t => t - a) hr,
    maximumOfFormula hab r z y (b - a) (hr y)
      (fun t => (hr t).trans_le (sub_le_sub_right t.property.2 a)),
    intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => a)
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const,
    _root_.integral_id, intervalIntegral.integral_const, smul_eq_mul] at h₂
  rw [show b = a + 1 by linarith] at h₂
  ring_nf at h₂
  norm_num at h₂

abbrev AreaMetricDoesNotGiveTheBoundedSubspaceDistance := @p830_l21

theorem exercise_13_3_4 :
    MetricLaws (ContinuousAreaDistance (zero_lt_one : (0 : ℝ) < 1)) ∧
      ContinuousAreaDistance (zero_lt_one : (0 : ℝ) < 1) ≠ dist := by
  refine ⟨example_13_14 zero_lt_one, fun h => ?_⟩
  obtain ⟨f, g, _, he, hd⟩ := p830_l12
  rw [h, hd] at he
  norm_num at he

abbrev ContinuousUnitIntervalHasTwoDifferentMetrics := exercise_13_3_4

abbrev p831_l20 :=
  {f : Icc (0 : ℝ) 1 → ℝ // RiemannIntegrable (IccExtend zero_le_one f) 0 1}

abbrev RiemannUnitMaps := p831_l20

def p831_l21 (f g : RiemannUnitMaps) : ℝ :=
  area 0 1 (IccExtend zero_le_one f.val) (IccExtend zero_le_one g.val)

abbrev RiemannAreaDistance := p831_l21

theorem p831_l21_riemann (f g : RiemannUnitMaps) :
    HasRiemannIntegral
      (fun t => |IccExtend zero_le_one f.val t - IccExtend zero_le_one g.val t|) 0 1
      (RiemannAreaDistance f g) :=
  areaRiemann f.property g.property

abbrev IntegratedDifferenceHasTheTaggedSumValue := p831_l21_riemann

theorem note_292 :
    (∀ f g, 0 ≤ RiemannAreaDistance f g) ∧
    (∀ f, RiemannAreaDistance f f = 0) ∧
    (∀ f g, RiemannAreaDistance f g = RiemannAreaDistance g f) ∧
    (∀ f g h, RiemannAreaDistance f g ≤ RiemannAreaDistance f h + RiemannAreaDistance h g) ∧
    ∃ f g, f ≠ g ∧ RiemannAreaDistance f g = 0 := by
  refine ⟨fun _ _ => intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _),
    fun _ => areaSelf _ _ _, fun _ _ => areaComm _ _ _ _,
    fun f g h => areaTriangle f.property g.property h.property, ?_⟩
  let F (t : Icc (0 : ℝ) 1) : ℝ := if t.val = 0 then 1 else 0
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IccExtend zero_le_one F t = if t = 0 then 1 else 0 :=
    IccExtend_of_mem zero_le_one F ht
  have hi : RiemannIntegrable (IccExtend zero_le_one F) 0 1 := by
    apply exercise_8_2_15 zero_lt_one
    · refine ⟨1, fun t ht => ?_⟩
      rw [hF t ht]
      split <;> norm_num
    · refine (finite_singleton (0 : ℝ)).subset ?_
      rintro t ⟨ht, hn⟩
      by_contra ht0
      change t ≠ 0 at ht0
      apply hn
      refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ ht
      filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin ht0] with x hx hx'
      exact (hF x hx).trans (if_neg hx')
  let f : RiemannUnitMaps := ⟨F, hi⟩
  let g : RiemannUnitMaps := ⟨fun _ => 0, p533_l42 zero_lt_one continuousOn_const⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro he
    have h := congrArg (fun u : RiemannUnitMaps => u.val ⟨0, le_rfl, zero_le_one⟩) he
    norm_num [f, g, F] at h
  · change (∫ t in (0 : ℝ)..1, |IccExtend zero_le_one F t - 0|) = 0
    refine Eq.trans ?_ (show (∫ _ in (0 : ℝ)..1, (0 : ℝ)) = 0 from intervalIntegral.integral_zero)
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [hF t (Ioo_subset_Icc_self ht), if_neg ht.1.ne']
    simp

abbrev IntegratedDifferenceFailsOnlySeparation := note_292

theorem exercise_13_3_5 : ¬ MetricLaws RiemannAreaDistance := by
  obtain ⟨f, g, hne, he⟩ := note_292.2.2.2.2
  exact fun h => hne ((h.2.1 f g).mp he)

abbrev AreaOnRiemannFunctionsIsNotAMetric := exercise_13_3_5

end Bruckner.ElementaryRealAnalysis.Chapter13
