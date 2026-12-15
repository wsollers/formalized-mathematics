import Zorich.MathematicalAnalysis1.Chapter06.Singularities
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ContDiff
variable {x a b p : ℝ} {f : ℝ → ℝ}

lemma smoothPrimitive (h : ContDiff ℝ ∞ f) (a : ℝ) : ContDiff ℝ ∞ (p380_l77 f a) := by
  have D (x : ℝ) : HasDerivAt (p380_l77 f a) (f x) x := integral_hasDerivAt_right
    (h.continuous.intervalIntegrable _ _) ⟨univ,univ_mem,h.continuous.aestronglyMeasurable⟩
    h.continuous.continuousAt
  rw [contDiff_infty_iff_deriv,show deriv (p380_l77 f a) = f from funext fun t => (D t).deriv]
  exact ⟨fun t => (D t).differentiableAt,h⟩

-- 426:57-63 exercise SineIntegral | Fill the removable singularity by sinc(0)=1. Symmetry of the integrand gives oddness.
theorem exercise_6_5_1_a : OnCompacts sinc ∧ Function.Odd (p380_l77 sinc 0) ∧
    Converges sinc 0 .infinity := by
  refine ⟨continuousLocal continuous_sinc,?_,?_⟩
  · intro t
    have E := integral_comp_neg (a := 0) (b := t) sinc
    simp only [sinc_neg,neg_zero] at E
    unfold p380_l77; rw [integral_symm (-t) 0,← E]
  have H : Local sinc 0 .infinity := localContinuous (by trivial) continuous_sinc.continuousOn
  apply (p417_l56 H (c := π/2) ⟨pi_div_two_pos.le,trivial⟩).mpr
  obtain ⟨I,K⟩ := example_6_5_12.1
  refine ⟨I,localContinuous (by trivial) continuous_sinc.continuousOn,K.2.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (π/2)] with b hb
  apply integral_congr; rw [uIcc_of_le hb.le]
  exact fun t ht => (sinc_of_ne_zero (pi_div_two_pos.trans_le ht.1).ne').symm

-- 426:64-70 exercise ShiftedSineIntegral | The negative tails exist for all real x with the same shift.
theorem exercise_6_5_1_b : ∃ C, ∀ x, HasTail sinc x .infinity (C-p380_l77 sinc 0 x) := by
  obtain ⟨C,H⟩ := exercise_6_5_1_a.2.2
  refine ⟨C,fun x => ⟨localContinuous (by trivial) continuous_sinc.continuousOn,
    (H.2.sub_const _).congr' ?_⟩⟩
  exact Eventually.of_forall fun t => by
    unfold p380_l77
    linarith [integral_add_adjacent_intervals (μ := volume) (continuous_sinc.intervalIntegrable 0 x)
      (continuous_sinc.intervalIntegrable x t)]

-- 427:4-12 exercise CosineIntegralError | Integration by parts bounds the remainder by ∫ₓ^∞ t⁻²dt=1/x. Thus x>10⁴ is sufficient.
theorem exercise_6_5_1_c (h : 10000 < x) :
    ∃ I, HasTail (fun t => cos t/t) x .infinity I ∧ |-I-sin x/x| < 1/10000 := by
  have P : 0 < x := by linarith
  obtain ⟨I,H⟩ := trigPower P (p := 1) one_pos continuous_cos (cosBound _)
  simp only [rpow_one] at H
  have q (t) (ht : t ∈ part x .infinity) := P.trans_le ht.1
  have Z : Tendsto (fun t => t⁻¹*sin t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos ht]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one t)
  have A := (p417_l12 (a := x) («ω» := .infinity) (I := I) (f := fun t => t⁻¹)
    (u := fun t => -(1/t^2)) (g := sin) (v := cos) (by trivial)
    (fun t ht => by simpa [Pi.inv_def,div_eq_mul_inv] using ((hasDerivAt_id' t).inv (q t ht).ne').hasDerivWithinAt)
    (fun t _ => (hasDerivAt_sin t).hasDerivWithinAt)
    ((continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (q t ht).ne')).neg)
    continuous_cos.continuousOn Z).mp (by simpa [div_eq_mul_inv,mul_comm] using H)
  have B := proposition_6_5_1_c ((example_6_5_1 (p := 2) (I := 1)).mpr (by norm_num))
    (c := x) ⟨(by linarith : (1:ℝ) ≤ x),trivial⟩
  obtain ⟨_,J,K,U,V⟩ := (absoluteCompare A.1 B (by
    intro t ht
    have := q t ht
    simp [reciprocalPower,abs_mul,abs_of_pos this,rpow_two]
    exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _))).2
  have E := tendsto_nhds_unique K.2 A.2
  have L : 1-p380_l77 (reciprocalPower 2) 1 x = 1/x := by
    rw [p414_l12 _ one_pos P]; norm_num [rpow_neg P.le]; ring
  refine ⟨I,H,?_⟩
  rw [E,show (0:ℝ)-x⁻¹*sin x-I = -I-sin x/x by ring] at V
  rw [L] at V
  exact V.1.trans_lt (V.2.trans_lt (one_div_lt_one_div_of_lt (by norm_num) h))

lemma unweight (C : Continuous f) (l : p ≤ 0)
    (h : Converges (fun t => f t/t^p) 1 .infinity) : Converges f 1 .infinity := by
  have G : Local (fun t => t^p) 1 .infinity :=
    localContinuous (by trivial) fun t ht => continuousWithinAt_id.rpow_const
      (Or.inl (one_pos.trans_le (show 1 ≤ t from ht.1)).ne')
  have U : AntitoneOn (fun t => t^p) (part 1 .infinity) :=
    fun x hx y _ e => rpow_le_rpow_of_nonpos (one_pos.trans_le hx.1) e l
  have B : TailBound (fun t => t^p) 1 .infinity := by
    refine ⟨1,fun t ht => ?_⟩
    rw [abs_of_pos (rpow_pos_of_pos (one_pos.trans_le (show 1 ≤ t from ht.1)) _)]
    simpa using U (show (1:ℝ) ∈ part 1 .infinity from ⟨show (1:ℝ) ≤ 1 from le_rfl,trivial⟩) ht ht.1
  obtain ⟨I,H⟩ := proposition_6_5_4_a h G (.inr U) B
  refine ⟨I,localContinuous (by trivial) C.continuousOn,H.2.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  apply integral_congr; rw [uIcc_of_le hb.le]
  exact fun t ht => div_mul_cancel₀ _ (rpow_pos_of_pos (one_pos.trans_le (show 1 ≤ t from ht.1)) _).ne'

lemma periodic_failure (T : ℝ) (h : 0 < T) (x y : ℝ)
    (u : ∀ n : ℕ, |∫ t in (x+n*T)..(y+n*T), f t| ≥ 1) :
    ¬ Converges f 1 .infinity := by
  rintro ⟨I,H⟩
  obtain ⟨B,m,V⟩ := (proposition_6_5_2 H.1).mp ⟨I,H⟩ 1 one_pos
  obtain ⟨n,N⟩ := exists_nat_gt (max ((B-x)/T) ((B-y)/T))
  obtain ⟨X,Y⟩ := max_lt_iff.mp N
  have L : B < x+n*T := by linarith [(div_lt_iff₀ h).mp X]
  have R : B < y+n*T := by linarith [(div_lt_iff₀ h).mp Y]
  exact (not_lt_of_ge (u n)) (V _ ⟨m.1.trans L.le,trivial⟩ _ ⟨m.1.trans R.le,trivial⟩ L R)

lemma absolutePower (C : Continuous f) (B : ∀ x, |f x| ≤ 1)
    (u : ¬ Converges (fun x => |f x/x|) 1 .infinity) :
    definition_6_5_4 (fun t => f t/t^p) 1 .infinity ↔ 1 < p := by
  have L : Local (fun t => f t/t^p) 1 .infinity := by
    apply localContinuous (by trivial)
    intro t ht; have r := one_pos.trans_le (show 1 ≤ t from ht.1)
    exact C.continuousWithinAt.div (continuousWithinAt_id.rpow_const (Or.inl r.ne')) (rpow_pos_of_pos r _).ne'
  constructor
  · rintro ⟨_,I,H⟩
    by_contra! l
    have K : Local (fun t => |f t/t|) 1 .infinity := localContinuous (by trivial)
      (C.continuousOn.div continuousOn_id (fun t ht => (one_pos.trans_le (show 1 ≤ t from ht.1)).ne')).abs
    obtain ⟨J,M,_⟩ := theorem_6_5_1 K H (by
      intro t ht
      have r := one_pos.trans_le (show 1 ≤ t from ht.1)
      refine ⟨abs_nonneg _,?_⟩
      rw [abs_div,abs_div,abs_of_pos r,abs_of_pos (rpow_pos_of_pos r _)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (rpow_pos_of_pos r _)
        (by simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ t from ht.1) l))
    exact u ⟨J,M⟩
  intro r
  exact (absoluteCompare L (example_6_5_1.mpr ⟨r,rfl⟩) (by
    intro t ht
    have w := rpow_pos_of_pos (one_pos.trans_le (show 1 ≤ t from ht.1)) p
    rw [abs_div,abs_of_pos w]
    exact div_le_div_of_nonneg_right (B _) w.le)).1

-- 427:14-23 exercise SineAndCosinePowers | Both exact convergence thresholds. Strip a nondecaying power with Abel, then take translated half-periods.
theorem exercise_6_5_2_a (p : ℝ) :
    (Converges (fun t => sin t/t^p) 1 .infinity ↔ 0 < p) ∧
    (Converges (fun t => cos t/t^p) 1 .infinity ↔ 0 < p) ∧
    (definition_6_5_4 (fun t => sin t/t^p) 1 .infinity ↔ 1 < p) ∧
    (definition_6_5_4 (fun t => cos t/t^p) 1 .infinity ↔ 1 < p) := by
  refine ⟨⟨?_,fun l => trigPower one_pos l continuous_sin (sinBound _)⟩,
    ⟨?_,fun l => trigPower one_pos l continuous_cos (cosBound _)⟩,
    absolutePower continuous_sin abs_sin_le_one (trigonometric_not_abs le_rfl continuous_sin (-1)
      abs_sin_le_one (by intro t; rw [cos_two_mul']; nlinarith [sin_sq_add_cos_sq t])),
    absolutePower continuous_cos abs_cos_le_one (trigonometric_not_abs le_rfl continuous_cos 1
      abs_cos_le_one (by intro t; rw [cos_two_mul]; ring))⟩
  · intro H; by_contra! l
    apply periodic_failure (2*π) (by positivity) 0 π _ (unweight continuous_sin l H)
    intro n; rw [integral_sin,cos_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]; norm_num
  intro H; by_contra! l
  apply periodic_failure (2*π) (by positivity) 0 (π/2) _ (unweight continuous_cos l H)
  intro n; rw [integral_cos,sin_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]; norm_num

def fresnel (f : ℝ → ℝ) (x : ℝ) := 1/√2 * ∫ t in (0:ℝ)..√x, f (t^2)

lemma fresnel_limit (C : ContDiff ℝ ∞ f) (D : TailBound (p380_l77 f 1) 1 .infinity) :
    ContDiffOn ℝ ∞ (fresnel f) (Ioi 0) ∧ ∃ L, Tendsto (fresnel f) atTop (𝓝 L) := by
  let F := fun t : ℝ => f (t^2)
  have U : ContDiff ℝ ∞ F := C.comp (by fun_prop)
  have B : ContinuousOn (fun x => √x) (Ici (1:ℝ)) := continuous_sqrt.continuousOn
  refine ⟨contDiffOn_const.mul ((smoothPrimitive U 0).comp_contDiffOn
    (contDiffOn_id.sqrt (fun t ht => (show 0 < t from ht).ne'))),?_⟩
  obtain ⟨I,H⟩ := trigPower one_pos (p := 1/2) (by norm_num) C.continuous D
  refine ⟨_,((H.2.div_const 2).const_add (p380_l77 F 0 1) |>.const_mul (1/√2)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
  have S : MapsTo sqrt (uIcc 1 b) (Icc 1 (√b)) := by
    rw [uIcc_of_le hb.le]; exact fun t ht => ⟨by simpa using sqrt_le_sqrt ht.1,sqrt_le_sqrt ht.2⟩
  have P (t) (ht : t ∈ uIcc 1 b) : 0 < t := by rw [uIcc_of_le hb.le] at ht; exact one_pos.trans_le (show 1 ≤ t from ht.1)
  have E := (proposition_6_3_3 (φ := sqrt) (v := fun t => 1/(2*√t))
    (fun t ht => ((hasDerivAt_id' t).sqrt (P t ht).ne').hasDerivWithinAt)
    (continuousOn_const.div (by fun_prop) fun t ht => by have := P t ht; positivity)
    S sqrt_one rfl U.continuous.continuousOn).2
  have W : p380_l77 (fun t => f t/t^((1:ℝ)/2)) 1 b / 2 = ∫ t in (1:ℝ)..√b, F t := by
    rw [E,p380_l77,← intervalIntegral.integral_div]
    apply integral_congr; intro t ht; dsimp only; unfold F
    rw [sq_sqrt (P t ht).le,← sqrt_eq_rpow]; ring
  unfold fresnel; rw [W]
  exact congrArg (fun z => 1/√2*z) (integral_add_adjacent_intervals
    (U.continuous.intervalIntegrable 0 1) (U.continuous.intervalIntegrable 1 (√b)))

-- 427:24-38 exercise FresnelPair | Both square-root upper limits, including the external factor 1/√2.
theorem exercise_6_5_2_b :
    (ContDiffOn ℝ ∞ (fresnel cos) (Ioi 0) ∧ ∃ L, Tendsto (fresnel cos) atTop (𝓝 L)) ∧
    (ContDiffOn ℝ ∞ (fresnel sin) (Ioi 0) ∧ ∃ L, Tendsto (fresnel sin) atTop (𝓝 L)) :=
  ⟨fresnel_limit contDiff_cos (cosBound _),fresnel_limit contDiff_sin (sinBound _)⟩
abbrev SineIntegral := @exercise_6_5_1_a
abbrev ShiftedSineIntegral := @exercise_6_5_1_b
abbrev CosineIntegralError := @exercise_6_5_1_c
abbrev SineAndCosinePowers := @exercise_6_5_2_a
abbrev FresnelPair := @exercise_6_5_2_b
end
end Zorich.MathematicalAnalysis1.Chapter06
