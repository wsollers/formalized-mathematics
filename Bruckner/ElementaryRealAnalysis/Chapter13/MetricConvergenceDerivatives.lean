import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergenceUniform
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.ProjIcc

/-! Exercise 13.4.14. Record a continuous function and its continuous
derivative on the closed interval. At the endpoints take derivatives
within the interval, so the choice of extension has no effect. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set MeasureTheory
open scoped Topology

structure p837_l08 {a b : ℝ} (hab : a < b) where
  value : C(Icc a b, ℝ)
  slope : C(Icc a b, ℝ)
  derivative : ∀ t : Icc a b, HasDerivWithinAt
    (fun x => value (projIcc a b hab.le x)) (slope t) (Icc a b) t.val

abbrev COneInterval13 := @p837_l08

variable {a b : ℝ} {hab : a < b}

def cOneDist13 (f g : COneInterval13 hab) :=
  dist f.value g.value + dist f.slope g.slope

private theorem slopeUnique13 {f g : COneInterval13 hab} (h : f.value = g.value) :
    f.slope = g.slope := by
  ext t
  have ht := uniqueDiffOn_Icc hab t.val t.property
  have hf := (f.derivative t).derivWithin ht
  rw [h] at hf
  exact hf.symm.trans ((g.derivative t).derivWithin ht)

theorem p837_l09 (hab : a < b) (f g : C(Icc a b, ℝ)) :
    IsGreatest (range fun t => |f t - g t|) (dist f g) := by
  have hne : (Set.univ : Set (Icc a b)).Nonempty :=
    ⟨⟨a, left_mem_Icc.mpr hab.le⟩, mem_univ _⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn hne
    (f.continuous.sub g.continuous).abs.continuousOn
  have hle (t : Icc a b) : |f t - g t| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist t
  refine ⟨⟨x, le_antisymm (hle x) ?_⟩, ?_⟩
  · apply (ContinuousMap.dist_le (abs_nonneg _)).mpr
    intro y
    rw [Real.dist_eq]
    exact hx (mem_univ y)
  · rintro _ ⟨t, rfl⟩
    exact hle t

abbrev ContinuousDistanceIsMaximumOnClosedInterval := @p837_l09

theorem exercise_13_4_14 (hab : a < b) : MetricLaws (cOneDist13 (hab := hab)) := by
  refine ⟨fun _ _ => add_nonneg dist_nonneg dist_nonneg, ?_, ?_, ?_⟩
  · intro f g
    unfold cOneDist13
    constructor
    · intro h
      have hv := dist_eq_zero.mp (show dist f.value g.value = 0 by
        linarith [show 0 ≤ dist f.value g.value from dist_nonneg,
          show 0 ≤ dist f.slope g.slope from dist_nonneg])
      have hs := slopeUnique13 hv
      rcases f with ⟨fv, fs, fd⟩
      rcases g with ⟨gv, gs, gd⟩
      change fv = gv at hv
      change fs = gs at hs
      subst gv
      subst gs
      rfl
    · rintro rfl
      simp
  · intro f g
    exact congrArg₂ (· + ·) (dist_comm _ _) (dist_comm _ _)
  · intro f g h
    unfold cOneDist13
    linarith [dist_triangle f.value h.value g.value, dist_triangle f.slope h.slope g.slope]

abbrev SumOfFunctionAndDerivativeMaximaIsMetric := @exercise_13_4_14

def restrictCOne13 (hab : a < b) (F D : ℝ → ℝ) (hF : Continuous F) (hD : Continuous D)
    (h : ∀ t, HasDerivAt F (D t) t) : COneInterval13 hab where
  value := ⟨fun x => F x.val, hF.comp continuous_subtype_val⟩
  slope := ⟨fun x => D x.val, hD.comp continuous_subtype_val⟩
  derivative t := by
    apply (h t.val).hasDerivWithinAt.congr_of_mem _ t.property
    intro x hx
    simp only [projIcc_of_mem hab.le hx, ContinuousMap.coe_mk]

def zeroCOne13 (hab : a < b) : COneInterval13 hab :=
  ⟨0, 0, fun t => hasDerivWithinAt_const t.val (Icc a b) (0 : ℝ)⟩

def scaleCOne13 (c : ℝ) (f : COneInterval13 hab) : COneInterval13 hab :=
  ⟨c • f.value, c • f.slope, fun t => (f.derivative t).const_mul c⟩

private theorem cOneLimit13 (u : ℕ → COneInterval13 hab) (f : COneInterval13 hab) :
    Tendsto (fun k => cOneDist13 (u k) f) atTop (𝓝 0) ↔
      Tendsto (fun k => (u k).value) atTop (𝓝 f.value) ∧
      Tendsto (fun k => (u k).slope) atTop (𝓝 f.slope) := by
  rw [tendsto_iff_dist_tendsto_zero (f := fun k => (u k).value),
    tendsto_iff_dist_tendsto_zero (f := fun k => (u k).slope)]
  unfold cOneDist13
  constructor
  · intro h
    exact ⟨squeeze_zero (fun _ => dist_nonneg) (fun _ => le_add_of_nonneg_right dist_nonneg) h,
      squeeze_zero (fun _ => dist_nonneg) (fun _ => le_add_of_nonneg_left dist_nonneg) h⟩
  · rintro ⟨h, h'⟩
    simpa only [add_zero] using h.add h'

private theorem scaledLimit13 (f : COneInterval13 hab) :
    Tendsto (fun k => cOneDist13 (scaleCOne13 (unitFraction13 k) f) (zeroCOne13 hab))
      atTop (𝓝 0) := by
  apply (cOneLimit13 _ _).mpr
  constructor
  · change Tendsto (fun k => unitFraction13 k • f.value) atTop (𝓝 0)
    simpa only [zero_smul] using unitFraction13_tendsto.smul_const f.value
  · change Tendsto (fun k => unitFraction13 k • f.slope) atTop (𝓝 0)
    simpa only [zero_smul] using unitFraction13_tendsto.smul_const f.slope

def powerCOne13 (hab : a < b) (k : ℕ) : COneInterval13 hab :=
  restrictCOne13 hab (fun t => t ^ (k + 1)) (fun t => ((k : ℝ) + 1) * t ^ k)
    (by fun_prop) (by fun_prop) (fun t => by simpa using hasDerivAt_pow (k + 1) t)

abbrev UnitCOne13 := COneInterval13 (show (0 : ℝ) < 1 from zero_lt_one)

theorem exercise_13_4_14_a :
    ¬ ∃ f : UnitCOne13, Tendsto (fun k => cOneDist13 (powerCOne13 zero_lt_one k) f)
      atTop (𝓝 0) := by
  rintro ⟨f, hf⟩
  let t : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hd := ((cOneLimit13 _ _).mp hf).2
  have h := ((continuousUniform13 _ _).mp hd).tendsto_at t
  have hb : BddAbove (range fun k : ℕ => (k : ℝ) + 1) := by
    simpa [powerCOne13, restrictCOne13, t] using h.bddAbove_range
  obtain ⟨M, hM⟩ := hb
  obtain ⟨k, hk⟩ := exists_nat_gt M
  have hle : (k : ℝ) + 1 ≤ M := hM ⟨k, rfl⟩
  linarith

abbrev PowersHaveUnboundedEndpointDerivatives := exercise_13_4_14_a

theorem note_303 :
    Tendsto (fun k => cOneDist13 (powerCOne13 (show (0 : ℝ) < 1 / 2 by norm_num) k)
      (zeroCOne13 (by norm_num))) atTop (𝓝 0) := by
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hr : (1 / 2 : ℝ) < 1 := by norm_num
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hb.le hr
  have hd : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, add_zero] using
      (tendsto_self_mul_const_pow_of_lt_one hb.le hr).add hpow
  apply (cOneLimit13 _ _).mpr
  constructor
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (hpow.comp (tendsto_add_atTop_nat 1))
    intro k
    apply (ContinuousMap.dist_le (pow_nonneg hb.le (k + 1))).mpr
    intro t
    change dist (t.val ^ (k + 1)) (0 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg t.property.1 _)]
    exact pow_le_pow_left₀ t.property.1 t.property.2 _
  · apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hd
    intro k
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    change dist (((k : ℝ) + 1) * t.val ^ k) (0 : ℝ) ≤ _
    have ht : 0 ≤ t.val := t.property.1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht t.property.2 _) (by positivity)

abbrev PowersAndDerivativesVanishOnHalfInterval := note_303

def identityCOne13 : UnitCOne13 :=
  restrictCOne13 zero_lt_one (fun t => t) (fun _ => 1) continuous_id continuous_const
    (fun t => hasDerivAt_id' t)

theorem exercise_13_4_14_b :
    ∃ u : ℕ → UnitCOne13,
      (∀ k t, (u k).value t = t.val / ((k : ℝ) + 1)) ∧
      Tendsto (fun k => cOneDist13 (u k) (zeroCOne13 zero_lt_one)) atTop (𝓝 0) := by
  refine ⟨fun k => scaleCOne13 (unitFraction13 k) identityCOne13, ?_, scaledLimit13 _⟩
  intro k t
  change unitFraction13 k * t.val = _
  rw [unitFraction13, one_div, inv_mul_eq_div]

abbrev ScaledIdentityConvergesInCOne := exercise_13_4_14_b

def sineCOne13 (k : ℕ) : UnitCOne13 :=
  restrictCOne13 zero_lt_one (fun t => Real.sin (((k : ℝ) + 1) * t) / ((k : ℝ) + 1))
    (fun t => Real.cos (((k : ℝ) + 1) * t)) (by fun_prop) (by fun_prop) (fun t => by
      have hn : (k : ℝ) + 1 ≠ 0 := by positivity
      simpa only [mul_div_cancel_right₀ _ hn] using
        ((hasDerivAt_const_mul (x := t) ((k : ℝ) + 1)).sin.div_const ((k : ℝ) + 1)))

theorem exercise_13_4_14_c :
    ¬ ∃ f, Tendsto (fun k => cOneDist13 (sineCOne13 k) f) atTop (𝓝 0) := by
  rintro ⟨f, hf⟩
  obtain ⟨hv, hd⟩ := (cOneLimit13 _ _).mp hf
  have hz : Tendsto (fun k => (sineCOne13 k).value) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun _ => dist_nonneg) ?_ unitFraction13_tendsto
    intro k
    apply (ContinuousMap.dist_le (unitFraction13_mem k).1).mpr
    intro t
    change dist (Real.sin (((k : ℝ) + 1) * t.val) / ((k : ℝ) + 1)) (0 : ℝ) ≤ _
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (show 0 < (k : ℝ) + 1 by positivity)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have he : f.value = (zeroCOne13 zero_lt_one).value := tendsto_nhds_unique hv hz
  have hs := slopeUnique13 he
  let z : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have h := ((continuousUniform13 _ _).mp hd).tendsto_at z
  rw [hs] at h
  have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    simpa [sineCOne13, restrictCOne13, zeroCOne13, z] using h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')

abbrev ScaledSinesFailCOneConvergence := exercise_13_4_14_c

private theorem integratedSineDerivative13 (t : ℝ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, Real.sin (s * x))
      (∫ s in (0 : ℝ)..1, Real.cos (s * t) * s) t := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s : ℝ => Real.sin (s * x)) (F' := fun x s : ℝ => Real.cos (s * x) * s)
    (bound := fun s => |s|) (s := univ) (x₀ := t) (a := 0) (b := 1) (μ := volume)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x =>
      (show Continuous (fun s : ℝ => Real.sin (s * x)) by fun_prop).aestronglyMeasurable
  · exact (show Continuous (fun s : ℝ => Real.sin (s * t)) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun s : ℝ => Real.cos (s * t) * s) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun s _ x _ => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact continuous_id.abs.intervalIntegrable _ _
  · exact Eventually.of_forall fun s _ x _ => (hasDerivAt_const_mul (x := x) s).sin

def integratedSine13 : UnitCOne13 :=
  restrictCOne13 zero_lt_one (fun x => ∫ s in (0 : ℝ)..1, Real.sin (s * x))
    (fun x => ∫ s in (0 : ℝ)..1, Real.cos (s * x) * s)
    (continuous_iff_continuousAt.mpr fun x => (integratedSineDerivative13 x).continuousAt)
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x s : ℝ => Real.cos (s * x) * s) (by unfold Function.uncurry; fun_prop) 0 1)
    integratedSineDerivative13

theorem exercise_13_4_14_d :
    ∃ u : ℕ → UnitCOne13,
      (∀ k t, (u k).value t =
        ∫ s in (0 : ℝ)..unitFraction13 k, Real.sin (((k : ℝ) + 1) * s * t.val)) ∧
      Tendsto (fun k => cOneDist13 (u k) (zeroCOne13 zero_lt_one)) atTop (𝓝 0) := by
  refine ⟨fun k => scaleCOne13 (unitFraction13 k) integratedSine13, ?_, scaledLimit13 _⟩
  intro k t
  have hn : (k : ℝ) + 1 ≠ 0 := by positivity
  change unitFraction13 k * (∫ s in (0 : ℝ)..1, Real.sin (s * t.val)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun s => Real.sin (s * t.val)) hn]
  simp only [mul_zero, unitFraction13, one_div, mul_inv_cancel₀ hn, smul_eq_mul]

abbrev ShortSineIntegralsConvergeInCOne := exercise_13_4_14_d

end Bruckner.ElementaryRealAnalysis.Chapter13
