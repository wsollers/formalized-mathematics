import Zorich.MathematicalAnalysis1.Chapter06.ComparisonExamples
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b p x y I : ℝ} {ω : EndPoint} {f g : ℝ → ℝ}

lemma Local.mul (h : Local f a ω) (k : Local g a ω) : Local (fun x => f x*g x) a ω :=
  ⟨h.1,fun t ht l => proposition_6_1_4_e (h.2 t ht l) (k.2 t ht l)⟩

def TailBound (f : ℝ → ℝ) (a : ℝ) (ω : EndPoint) :=
  ∃ C : ℝ, ∀ x ∈ part a ω, |f x| ≤ C

lemma mean_control (h : Local f a ω) (k : Local g a ω)
    (m : MonotoneOn g (part a ω) ∨ AntitoneOn g (part a ω))
    (d : ∀ ε > 0, ∃ B ∈ part a ω, ∀ x ∈ part a ω, ∀ y ∈ part a ω, B < x → B < y →
      ∀ z ∈ part a ω, B < z → |g z * ∫ t in x..y, f t| < ε) :
    Converges (fun t => f t*g t) a ω := by
  apply (proposition_6_5_2 (h.mul k)).mpr
  intro ε l
  obtain ⟨B,u,U⟩ := d (ε/2) (half_pos l)
  have A (x y) (hx : x ∈ part a ω) (hy : y ∈ part a ω) (p : B < x) (r : B < y) (e : x ≤ y) :
      |∫ t in x..y, f t*g t| < ε := by
    rcases e.eq_or_lt with rfl|e
    · simpa using l
    have S : Icc x y ⊆ part a ω := by simpa [uIcc_of_le e.le] using portion hx hy
    obtain ⟨z,w,q⟩ := theorem_6_2_6 (h.segment hx hy e) (k.segment hx hy e)
      (m.imp (fun v => v.mono S) (fun v => v.mono S))
    rw [q]
    exact (abs_add_le _ _).trans_lt (by
      linarith [U x hx z (S w) p (p.trans_le w.1) x hx p,U z (S w) y hy (p.trans_le w.1) r y hy r])
  refine ⟨B,u,fun x hx y hy p r => ?_⟩
  rcases le_total x y with e|e
  · exact A x y hx hy p r e
  rw [integral_symm,abs_neg]; exact A y x hy hx r p e

-- 423:72-424:16 proposition AbelTest | Proposition 4, first pair: small primitive increments and bounded monotone multiplier.
theorem proposition_6_5_4_a (h : Converges f a ω) (k : Local g a ω)
    (m : MonotoneOn g (part a ω) ∨ AntitoneOn g (part a ω)) (u : TailBound g a ω) :
    Converges (fun t => f t*g t) a ω := by
  obtain ⟨C,H⟩ := u
  have r := h.choose_spec.1
  apply mean_control r k m
  intro ε l
  obtain ⟨B,v,V⟩ := (proposition_6_5_2 r).mp h (ε/(|C|+1)) (by positivity)
  refine ⟨B,v,fun x hx y hy p q z hz _ => ?_⟩
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left ((H z hz).trans ((le_abs_self C).trans (by linarith)))
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp (V x hx y hy p q))

-- 423:72-424:16 proposition DirichletTest | Proposition 4, second pair: a bounded primitive gives the factor 2C in every tail.
theorem proposition_6_5_4_b (h : Local f a ω) (k : Local g a ω)
    (m : MonotoneOn g (part a ω) ∨ AntitoneOn g (part a ω))
    (u : TailBound (p380_l77 f a) a ω) (w : Tendsto g ω.near (𝓝 0)) :
    Converges (fun t => f t*g t) a ω := by
  obtain ⟨C,H⟩ := u
  apply mean_control h k m
  intro ε l
  have D : ∀ᶠ t in ω.near, |g t| < ε/(2*|C|+1) := w.abs.eventually
    (gt_mem_nhds (by rw [abs_zero]; positivity))
  obtain ⟨B,v,V⟩ := threshold h.1 D
  refine ⟨B,v,fun x hx y hy _ _ z hz p => ?_⟩
  rw [abs_mul,h.increment hx hy]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (show
    |p380_l77 f a y|+|p380_l77 f a x| ≤ 2*|C|+1 by linarith [H x hx,H y hy,le_abs_self C]))
    (abs_nonneg _)).trans_lt ((lt_div_iff₀ (by positivity)).mp (V z hz.2 p))

lemma trigPower (h : 0 < a) (u : 0 < p) (C : Continuous f)
    (B : TailBound (p380_l77 f a) a .infinity) :
    Converges (fun x => f x/x^p) a .infinity := by
  have K : Local (reciprocalPower p) a .infinity := ⟨trivial,fun _ _ l => powerLocal _ h l⟩
  have M : AntitoneOn (reciprocalPower p) (part a .infinity) := fun x hx y _ l =>
    one_div_le_one_div_of_le (rpow_pos_of_pos (h.trans_le hx.1) _)
      (rpow_le_rpow (h.le.trans hx.1) l u.le)
  have L : Tendsto (reciprocalPower p) atTop (𝓝 0) := by
    change Tendsto (fun x => 1/x^p) atTop _
    simpa [Pi.inv_def,reciprocalPower,one_div] using (tendsto_rpow_atTop u).inv_tendsto_atTop
  simpa [reciprocalPower,div_eq_mul_inv] using
    proposition_6_5_4_b (localContinuous (by trivial) C.continuousOn) K (.inr M) B L

lemma sinBound (a : ℝ) : TailBound (p380_l77 sin a) a .infinity := by
  refine ⟨2,fun t _ => ?_⟩; rw [p380_l77,integral_sin]
  exact (abs_sub _ _).trans (by linarith [abs_cos_le_one a,abs_cos_le_one t])

lemma cosBound (a : ℝ) : TailBound (p380_l77 cos a) a .infinity := by
  refine ⟨2,fun t _ => ?_⟩; rw [p380_l77,integral_cos]
  exact (abs_sub _ _).trans (by linarith [abs_sin_le_one a,abs_sin_le_one t])

lemma doubleBound (a : ℝ) : TailBound (p380_l77 (fun x => cos (2*x)) a) a .infinity := by
  refine ⟨1,fun t _ => ?_⟩
  rw [p380_l77,integral_comp_mul_left cos (by norm_num : (2:ℝ) ≠ 0),integral_cos,
    smul_eq_mul,abs_mul]
  have := abs_sub (sin (2*t)) (sin (2*a))
  norm_num; linarith [abs_sin_le_one (2*t),abs_sin_le_one (2*a)]

lemma trigonometric_not_abs (h : 1 ≤ a) (C : Continuous f) (σ : ℝ)
    (B : ∀ x, |f x| ≤ 1) (E : ∀ x, 2*f x^2 = 1+σ*cos (2*x)) :
    ¬ Converges (fun x => |f x/x|) a .infinity := by
  rintro ⟨I,H⟩
  obtain ⟨J,D⟩ := trigPower (one_pos.trans_le h) (p := 1) one_pos
    (by fun_prop) (doubleBound a)
  simp only [rpow_one] at D
  have U := proposition_6_5_1_b H D 2 (-σ)
  have Z : Local (reciprocalPower 1) 1 .infinity :=
    ⟨trivial,fun _ _ l => powerLocal _ one_pos l⟩
  have A : a ∈ part 1 .infinity := ⟨h,trivial⟩
  obtain ⟨K,P,_⟩ := theorem_6_5_1 (Z.cut A) U (by
    intro x hx
    have p := (one_pos.trans_le h).trans_le hx.1
    simp only [reciprocalPower,rpow_one,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      abs_div,abs_of_pos p]
    refine ⟨by positivity,?_⟩
    field_simp
    have eq := E x
    rw [mul_comm 2 x] at eq
    nlinarith [sq_abs (f x),mul_nonneg (abs_nonneg (f x)) (sub_nonneg.mpr (B x))])
  obtain ⟨_,L⟩ := (p417_l56 Z A).mpr ⟨K,P⟩
  exact lt_irrefl _ (example_6_5_1.mp L).1

-- 423:4-34 claim SineByParts | The finite boundary term vanishes at π/2 and at infinity.
theorem p423_l04 (I : ℝ) : HasTail (fun t => sin t/t) (π/2) .infinity I ↔
    HasTail (fun t => cos t/t^2) (π/2) .infinity (-I) := by
  have P (t) (h : t ∈ part (π/2) .infinity) : 0 < t := pi_div_two_pos.trans_le h.1
  have B : Tendsto (fun t => t⁻¹*(-cos t)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp only [Real.norm_eq_abs,abs_mul,abs_inv,abs_neg,abs_of_pos ht]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one t)
  have D := p417_l12 (a := π/2) (ω := .infinity) (I := I) (f := fun x => x⁻¹)
    (u := fun x => -(1/x^2)) (g := fun x => -cos x) (v := sin) (by trivial)
    (fun t ht => by simpa [Pi.inv_def,div_eq_mul_inv] using ((hasDerivAt_id' t).inv (P t ht).ne').hasDerivWithinAt)
    (fun t _ => by simpa [Pi.neg_def] using (hasDerivAt_cos t).neg.hasDerivWithinAt)
    ((continuousOn_const.div (by fun_prop) (fun t ht => pow_ne_zero _ (P t ht).ne')).neg)
    continuous_sin.continuousOn B
  simp only [cos_pi_div_two,neg_zero,mul_zero,sub_zero,zero_sub] at D
  simpa [div_eq_mul_inv,mul_comm] using D

-- 423:35-59 estimate SineLowerBound | (6.78) Square first and integrate the double-angle identity.
theorem p423_l35 (h : π/2 ≤ b) :
    ((∫ t in (π/2)..b, 1/t)-(∫ t in (π/2)..b, cos (2*t)/t))/2 ≤
      ∫ t in (π/2)..b, |sin t/t| := by
  have P (x) (hx : x ∈ Icc (π/2) b) := pi_div_two_pos.trans_le hx.1
  have A : IntervalIntegrable (fun t => 1/t) volume (π/2) b :=
    (continuousOn_const.div continuousOn_id (fun t ht => (P t ht).ne')).intervalIntegrable_of_Icc h
  have C : IntervalIntegrable (fun t => cos (2*t)/t) volume (π/2) b :=
    ((show Continuous (fun t : ℝ => cos (2*t)) by fun_prop).continuousOn.div continuousOn_id
      (fun t ht => (P t ht).ne')).intervalIntegrable_of_Icc h
  rw [← integral_sub A C,← intervalIntegral.integral_div]
  apply integral_mono_on h ((A.sub C).div_const 2)
    ((continuous_sin.continuousOn.div continuousOn_id (fun t ht => (P t ht).ne')).abs.intervalIntegrable_of_Icc h)
  intro t ht
  have := P t ht
  simp only [Pi.div_apply,id_eq]
  rw [abs_div,abs_of_pos this,cos_two_mul']
  field_simp; nlinarith [sq_abs (sin t),sin_sq_add_cos_sq t,mul_nonneg (abs_nonneg (sin t)) (sub_nonneg.mpr (abs_sin_le_one t))]

-- 423:4-68 example ConditionalSine | Both the bare and absolute assertions; the cosine correction converges by a bounded primitive.
theorem example_6_5_12 : definition_6_5_5 (fun t => sin t/t) (π/2) .infinity := by
  have H := trigPower pi_div_two_pos (p := 1) one_pos continuous_sin (sinBound _)
  simp only [rpow_one] at H
  exact ⟨H,fun u => trigonometric_not_abs (by linarith [pi_gt_three]) continuous_sin (-1)
    abs_sin_le_one (by intro t; rw [cos_two_mul']; nlinarith [sin_sq_add_cos_sq t]) u.2⟩
abbrev AbelTest := @proposition_6_5_4_a
abbrev DirichletTest := @proposition_6_5_4_b
abbrev SineByParts := @p423_l04
abbrev SineLowerBound := @p423_l35
abbrev ConditionalSine := @example_6_5_12
end
end Zorich.MathematicalAnalysis1.Chapter06
