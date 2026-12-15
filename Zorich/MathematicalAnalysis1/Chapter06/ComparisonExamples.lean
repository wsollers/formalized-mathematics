import Zorich.MathematicalAnalysis1.Chapter06.Convergence
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
variable {a b I J p : ℝ} {f g : ℝ → ℝ} {ω : EndPoint}

lemma rightLimit (h : Local f a (.finite b)) (k : IntervalIntegrable f volume a b) :
    HasTail f a (.finite b) (∫ t in a..b, f t) := by
  refine ⟨h,?_⟩
  apply (continuousOn_primitive_interval' k left_mem_uIcc b right_mem_uIcc).mono_left
  rw [uIcc_of_le (show a < b from h.1).le]
  exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
    ((later h.1).mono fun _ ht => ⟨ht.1.le,le_of_lt ht.2⟩))

lemma leftLimit (l : a < b) (h : ∀ x ∈ Ioo a b, Proper f x b)
    (k : IntervalIntegrable f volume a b) : p414_l58 f a b (∫ t in a..b, f t) := by
  refine ⟨l,h,?_⟩
  have D : Tendsto (fun x => ∫ t in b..x, f t) (𝓝[>] a) (𝓝 (∫ t in b..a, f t)) := by
    apply (continuousOn_primitive_interval' k right_mem_uIcc a left_mem_uIcc).mono_left
    rw [uIcc_of_le l.le]
    apply le_inf nhdsWithin_le_nhds
    apply le_principal_iff.mpr
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds l)]
      with t (m : a < t) (n : t < b); exact ⟨m.le,n.le⟩
  simpa only [← integral_symm] using D.neg

lemma absoluteCompare (h : Local f a ω) (k : HasTail g a ω J)
    (u : ∀ x ∈ part a ω, |f x| ≤ g x) :
    definition_6_5_4 f a ω ∧ ∃ I K, HasTail f a ω I ∧ HasTail (fun x => |f x|) a ω K ∧
      |I| ≤ K ∧ K ≤ J := by
  have d : Local (fun x => |f x|) a ω :=
    ⟨h.1,fun t ht l => proposition_6_1_4_c (h.2 t ht l)⟩
  obtain ⟨K,L,e⟩ := theorem_6_5_1 d k (fun x hx => ⟨abs_nonneg _,u x hx⟩)
  have H : definition_6_5_4 f a ω := ⟨h,K,L⟩
  obtain ⟨I,C⟩ := p418_l46 H
  exact ⟨H,I,K,C,L,le_of_tendsto_of_tendsto C.2.abs L.2
    ((later h.1).mono fun t ht => abs_integral_le_integral_abs ht.1.le),e⟩

-- 420:37-47 example RadicalTail | On x≥1 the denominator is at least x², so the majorant is x^(−3/2).
theorem example_6_5_4 : Converges (fun x => √x/√(1+x^4)) 1 .infinity := by
  have D : Continuous (fun x : ℝ => √x/√(1+x^4)) :=
    continuous_sqrt.div (by fun_prop) fun x => (sqrt_pos.mpr (by positivity)).ne'
  have H := (example_6_5_1 (p := 3/2)).mpr ⟨by norm_num,rfl⟩
  obtain ⟨I,K,_⟩ := theorem_6_5_1 (localContinuous (by trivial) D.continuousOn) H (by
    intro x hx
    have u := one_pos.trans_le (show 1 ≤ x from hx.1)
    refine ⟨by positivity,?_⟩
    have E : √x*x^((3:ℝ)/2) = x^2 := by
      rw [sqrt_eq_rpow,← rpow_add u]; norm_num
    unfold reciprocalPower
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,E]
    exact le_sqrt_of_sq_le (by nlinarith))
  exact ⟨I,K⟩

-- 420:41-47 estimate RadicalEquivalent | Divide both expressions by x² after multiplying by x^(3/2).
theorem p420_l41 : Tendsto (fun x : ℝ => (√x/√(1+x^4))/(1/x^((3:ℝ)/2))) atTop (𝓝 1) := by
  have T := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α := ℝ) (by decide : (4:ℕ) ≠ 0))
  have H : Tendsto (fun x : ℝ => (√((x^4)⁻¹+1))⁻¹) atTop (𝓝 1) := by
    simpa using ((T.add_const 1).sqrt.inv₀ (by norm_num))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have E : √x*x^((3:ℝ)/2) = x^2 := by rw [sqrt_eq_rpow,← rpow_add hx]; norm_num
  rw [show (x^4)⁻¹+1 = (1+x^4)/x^4 by field_simp,
    sqrt_div (by positivity),show √(x^4) = x^2 by
      rw [show x^4 = (x^2)^2 by ring,sqrt_sq (sq_nonneg _)],
    inv_div,one_div (x^((3:ℝ)/2)),div_inv_eq_mul,div_mul_eq_mul_div,E]
abbrev RadicalEquivalent := @p420_l41

-- 420:48-421:27 example CosineOverSquare | Absolute and signed integral bounds.
theorem example_6_5_5 :
    definition_6_5_4 (fun x : ℝ => cos x/x^2) 1 .infinity ∧
    ∃ I K, HasTail (fun x => cos x/x^2) 1 .infinity I ∧
      HasTail (fun x => |cos x/x^2|) 1 .infinity K ∧ |I| ≤ K ∧ K ≤ 1 := by
  have P : HasTail (reciprocalPower 2) 1 .infinity 1 := example_6_5_1.mpr (by norm_num)
  apply absoluteCompare _ P
  · intro x hx; have := one_pos.trans_le (show 1 ≤ x from hx.1)
    simp only [reciprocalPower,abs_div,abs_of_nonneg (sq_nonneg x),rpow_two]
    exact div_le_div_of_nonneg_right (abs_cos_le_one x) (sq_nonneg _)
  exact localContinuous (by trivial) (continuous_cos.continuousOn.div (by fun_prop)
    fun x hx => pow_ne_zero 2 (one_pos.trans_le (show 1 ≤ x from hx.1)).ne')

-- 421:28-39 example GaussianTail | Strictness survives the infinite limit because the gap already has a positive integral on [1,2].
theorem example_6_5_6 : ∃ I, HasTail (fun x => exp (-(x^2))) 1 .infinity I ∧ I < 1/exp 1 := by
  let f := fun x : ℝ => exp (-(x^2))
  let g := fun x : ℝ => exp (-x)
  have D : Continuous f := by unfold f; fun_prop
  have C : Continuous g := by unfold g; fun_prop
  have P : HasTail g 1 .infinity (1/exp 1) := by
    refine ⟨localContinuous (by trivial) C.continuousOn,?_⟩
    have T := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ))
    change Tendsto (fun b => ∫ t in (1:ℝ)..b, exp (-t)) atTop _
    simp_rw [integral_comp_neg exp,integral_exp]
    simpa [Function.comp_def,exp_neg,one_div] using
      T.const_sub (exp (-1))
  have L (x : ℝ) (hx : 1 ≤ x) : f x ≤ g x := exp_le_exp.mpr (by nlinarith)
  obtain ⟨I,H,_⟩ := theorem_6_5_1 (localContinuous (by trivial) D.continuousOn) P
    (fun x hx => ⟨(exp_pos _).le,L x hx.1⟩)
  have B : (2:ℝ) ∈ part 1 .infinity := ⟨by norm_num,trivial⟩
  have U := integral_lt_integral_of_continuousOn_of_le_of_exists_lt (show (1:ℝ) < 2 by norm_num)
    D.continuousOn C.continuousOn (fun x hx => L x hx.1.le)
    ⟨2,right_mem_Icc.mpr (by norm_num),exp_lt_exp.mpr (by norm_num)⟩
  have R := (proposition_6_5_1_c P B)
  obtain ⟨_,K,N⟩ := theorem_6_5_1 (H.1.cut B) R
    (fun x hx => ⟨(exp_pos _).le,L x (by linarith [show 2 ≤ x from hx.1])⟩)
  rw [tendsto_nhds_unique K.2 (proposition_6_5_1_c H B).2] at N
  unfold p380_l77 at N
  exact ⟨I,H,by linarith⟩

-- 421:40-47 example LogarithmicTail | No finite limit for any regular starting point above 1.
theorem example_6_5_7 (h : 1 < a) : ¬ Converges (fun x => 1/log x) a .infinity := by
  rintro ⟨I,K⟩
  have D : Local (reciprocalPower 1) 1 .infinity := ⟨trivial,fun b _ l => powerLocal _ one_pos l⟩
  have H : a ∈ part 1 .infinity := ⟨h.le,trivial⟩
  obtain ⟨J,G,_⟩ := theorem_6_5_1 (D.cut H) K (by
    intro x hx; have l := h.trans_le hx.1; have n := one_pos.trans l
    simp only [reciprocalPower,rpow_one]
    exact ⟨by positivity,one_div_le_one_div_of_le (log_pos l) (by linarith [log_le_sub_one_of_pos n])⟩)
  obtain ⟨_,Z⟩ := (p417_l56 D H).mpr ⟨J,G⟩
  exact lt_irrefl _ (example_6_5_1.mp Z).1

-- 421:52-55 estimate EulerLogComparison | Split off log(sinc x) before dividing by log x.
theorem p421_l52 :
    Tendsto (fun x : ℝ => |log (sin x)|/|log x|) (𝓝[>] 0) (𝓝 1) ∧
    ∀ᶠ x : ℝ in 𝓝[>] 0, |log x| < 1/√x := by
  have S : Tendsto sinc (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_sinc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have N : Tendsto (fun x => 1+log (sinc x)*(log x)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    simpa using (((S.log one_ne_zero).mul
      (tendsto_inv_atBot_zero.comp tendsto_log_nhdsGT_zero)).const_add 1)
  have Q := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 1/2)
  constructor
  · have P := N.abs
    rw [abs_one] at P
    apply P.congr'
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (lt_min zero_lt_one pi_pos))]
      with x (hx : 0 < x) (u : x < min 1 π)
    have m := (log_neg hx (lt_min_iff.mp u).1).ne
    rw [sinc_of_ne_zero hx.ne',log_div (sin_pos_of_pos_of_lt_pi hx (lt_min_iff.mp u).2).ne'
      hx.ne',← abs_div]
    congr 1
    field_simp; ring
  filter_upwards [self_mem_nhdsWithin,Q.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))]
    with x (hx : 0 < x) h
  rw [lt_div_iff₀ (sqrt_pos.mpr hx),sqrt_eq_rpow]
  simpa only [abs_mul,abs_of_pos (rpow_pos_of_pos hx (1/2))] using h
abbrev EulerLogComparison := @p421_l52

-- 421:48-55 example EulerLogSine | Logarithmic singularity, continuous away from zero. The analytic integral evaluates the finite truncation limit.
theorem example_6_5_8 : p414_l58 (fun t => log (sin t)) 0 (π/2) (-log 2*π/2) := by
  rw [← integral_log_sin_zero_pi_div_two]
  apply leftLimit pi_div_two_pos
  · intro x hx
    exact corollary_6_1_1 hx.2 (continuous_sin.continuousOn.log fun t ht =>
      (sin_pos_of_pos_of_lt_pi (hx.1.trans_le ht.1) (by linarith [ht.2,pi_pos])).ne')
  by_contra h
  have H := integral_undef h
  rw [integral_log_sin_zero_pi_div_two] at H
  exact (by have := log_pos (show (1:ℝ) < 2 by norm_num); positivity :
    0 < log 2*π/2).ne' (by linarith)
abbrev RadicalTail := @example_6_5_4
abbrev CosineOverSquare := @example_6_5_5
abbrev GaussianTail := @example_6_5_6
abbrev LogarithmicTail := @example_6_5_7
abbrev EulerLogSine := @example_6_5_8
end
end Zorich.MathematicalAnalysis1.Chapter06
