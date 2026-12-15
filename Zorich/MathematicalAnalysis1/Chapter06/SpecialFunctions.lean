import Zorich.MathematicalAnalysis1.Chapter06.OscillatoryProblems
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ContDiff
variable {x : ℝ}

def ei (x : ℝ) := ∫ t in Iic x, exp t/t

lemma ei_integrable (h : x < 0) : IntegrableOn (fun t => exp t/t) (Iic x) := by
  apply ((integrableOn_exp_Iic x).div_const (-x)).mono'
    (by exact (measurable_exp.div measurable_id).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  have l := (show t ≤ x from ht).trans_lt h
  rw [Real.norm_eq_abs,abs_div,abs_of_neg l,abs_of_pos (exp_pos _)]
  exact div_le_div_of_nonneg_left (exp_pos _).le (neg_pos.mpr h) (neg_le_neg ht)

lemma ei_derivative (h : x < 0) : HasDerivAt ei (exp x/x) x := by
  have D : HasDerivAt (fun y => ∫ t in x..y, exp t/t) (exp x/x) x :=
    integral_hasDerivAt_right (by simp)
      ⟨univ,univ_mem,(measurable_exp.div measurable_id).aestronglyMeasurable⟩
      (continuous_exp.continuousAt.div continuousAt_id h.ne)
  apply (D.const_add (ei x)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds h] with y hy
  unfold ei
  rw [← integral_Iic_sub_Iic (ei_integrable h) (ei_integrable hy)]; ring

-- 427:65-70 exercise ExponentialIntegral | Finite negative upper limits only; the derivative is smooth off the pole.
theorem exercise_6_5_4_a : (∀ x < 0, p414_l68 (fun t => exp t/t) x (ei x)) ∧
    ContDiffOn ℝ ∞ ei (Iio 0) := by
  constructor
  · intro x hx
    exact ⟨fun a ha => corollary_6_1_1 ha (continuous_exp.continuousOn.div continuousOn_id
      (fun t ht => (ht.2.trans_lt hx).ne)),
      intervalIntegral_tendsto_integral_Iic _ (ei_integrable hx) tendsto_id⟩
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun t ht => (ei_derivative ht).differentiableAt.differentiableWithinAt,?_⟩
  exact (contDiff_exp.contDiffOn.div contDiffOn_id (fun t ht => (show t < 0 from ht).ne)).congr
    (fun t ht => (ei_derivative ht).deriv)

def ecoef (n : ℕ) := (-1:ℝ)^n * n.factorial
def eapprox (n : ℕ) (t : ℝ) :=
  ∑ i ∈ Finset.range (n+1), ecoef i*(exp (-t)/t^(i+1))

lemma exp_piece (n : ℕ) (h : 0 < x) :
    HasDerivAt (fun t => exp (-t)/t^(n+1))
      (-(exp (-x)/x^(n+1))-((n:ℝ)+1)*exp (-x)/x^(n+2)) x := by
  apply ((hasDerivAt_id' x).neg.exp.div ((hasDerivAt_id' x).pow (n+1))
    (show x^(n+1) ≠ 0 from pow_ne_zero _ h.ne')).congr_deriv
  simp only [Pi.pow_apply,Pi.neg_apply,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ]
  field_simp <;> ring

lemma approx_derivative (n : ℕ) (h : 0 < x) :
    HasDerivAt (eapprox n) (-(exp (-x)/x)+ecoef (n+1)*exp (-x)/x^(n+2)) x := by
  induction n with
  | zero =>
    rw [show eapprox 0 = fun t => exp (-t)/t^(0+1) by funext t; simp [eapprox,ecoef]]
    apply (exp_piece 0 h).congr_deriv
    norm_num [ecoef]; ring
  | succ n ih =>
    have e : eapprox (n+1) = fun t => eapprox n t + ecoef (n+1)*(exp (-t)/t^(n+2)) := by
      funext t; unfold eapprox; rw [Finset.sum_range_succ]
    rw [e]
    apply (ih.add ((exp_piece (n+1) h).const_mul (ecoef (n+1)))).congr_deriv
    rw [show ecoef (n+1+1) = -((n:ℝ)+2)*ecoef (n+1) by
      unfold ecoef; rw [Nat.factorial_succ,pow_succ]; push_cast; ring]
    push_cast; ring

lemma exp_piece_limit (n : ℕ) : Tendsto (fun t : ℝ => exp (-t)/t^(n+1)) atTop (𝓝 0) :=
  (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_atTop (tendsto_pow_atTop (by omega))

-- 427:71-76 exercise EiExpansion | Normalize the difference by exp(−x)/x^(n+1), equivalent to little-oh inside the parentheses. Differentiation cancels all but the last coefficient.
theorem exercise_6_5_4_b (n : ℕ) :
    Tendsto (fun t : ℝ => (-ei (-t)-eapprox n t)/(exp (-t)/t^(n+1))) atTop (𝓝 0) := by
  have H : Tendsto (fun t => -ei (-t)) atTop (𝓝 0) := by
    have D := tendsto_integral_Iic_zero (f := fun t : ℝ => exp t/t) (μ := volume)
      (show Tendsto (fun t : ℝ => -t) atTop atBot from tendsto_neg_atTop_atBot)
    simpa [ei] using D.neg
  have K : Tendsto (eapprox n) atTop (𝓝 0) := by
    change Tendsto (fun t => eapprox n t) atTop (𝓝 0)
    simpa [eapprox] using tendsto_finsetSum (Finset.range (n+1))
      (fun i _ => (exp_piece_limit i).const_mul (ecoef i))
  apply HasDerivAt.lhopital_zero_atTop
    (f' := fun x => -(ecoef (n+1)*exp (-x)/x^(n+2)))
    (g' := fun x => -(exp (-x)/x^(n+1))-((n:ℝ)+1)*exp (-x)/x^(n+2))
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
    apply ((((ei_derivative (neg_lt_zero.mpr h)).comp x (hasDerivAt_id' x).neg).neg).sub
      (approx_derivative n h)).congr_deriv
    try simp only [Pi.neg_apply]
    field_simp <;> ring
  · exact (eventually_gt_atTop (0:ℝ)).mono fun _ ht => exp_piece n ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
    exact (sub_neg.mpr (lt_trans (by exact neg_neg_of_pos (by positivity)) (by positivity))).ne
  · simpa using H.sub K
  · exact exp_piece_limit n
  have U : Tendsto (fun x : ℝ => ecoef (n+1)/(x+(n+1:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_id)
  apply U.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t h
  have z : -(exp (-t)/t^(n+1))-((n:ℝ)+1)*exp (-t)/t^(n+2) ≠ 0 :=
    (sub_neg.mpr (lt_trans (neg_neg_of_pos (by positivity)) (by positivity))).ne
  rw [div_eq_div_iff (by positivity) z]
  simp only [pow_succ]; field_simp; ring

-- 427:77-80 exercise DivergentEiSeries | At nonzero x the reciprocal sequence tends to zero; x=0 is outside the domain of every positive-order reciprocal.
theorem exercise_6_5_4_c (x : ℝ) :
    (x = 0 → ∀ n : ℕ, 0 < n → x^n = 0) ∧
    (x ≠ 0 → ¬ Summable (fun n : ℕ => ecoef n/x^n)) := by
  refine ⟨fun e n h => by rw [e,zero_pow h.ne'],?_⟩
  intro h S
  have D := S.tendsto_atTop_zero.mul (Real.summable_pow_div_factorial (-x)).tendsto_atTop_zero
  have W : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    rw [mul_zero] at D
    apply D.congr'; exact Eventually.of_forall fun n => by
      dsimp only; unfold ecoef; rw [neg_eq_neg_one_mul x,mul_pow]
      have P : (n.factorial:ℝ) ≠ 0 := by positivity
      have e : (-1:ℝ)^n*(-1)^n = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination e
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds W)

lemma log_inverse_continuity : ContinuousOn (fun t : ℝ => 1/log t) (Ico 0 1) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|l
  · have H : Tendsto (fun t : ℝ => 1/log t) (𝓝[>] 0) (𝓝 (1/log 0)) := by
      simpa [one_div,Pi.inv_def] using tendsto_log_nhdsGT_zero.inv_tendsto_atBot
    apply (show ContinuousWithinAt (fun t : ℝ => 1/log t) (Ici 0) 0 from by
      rw [show Ici (0:ℝ) = insert 0 (Ioi 0) by ext t; simp [le_iff_eq_or_lt,eq_comm],
        continuousWithinAt_insert_self]; exact H).mono
    exact fun x hx => hx.1
  exact (continuousAt_const.div (continuousAt_log l.ne') (log_neg l ht.2).ne).continuousWithinAt

-- 426:38-45 claim LowerLogIntegral | Below the pole li is an ordinary primitive after filling the removable endpoint by zero.
theorem p426_l38 (h : x ∈ Ioo (0:ℝ) 1) : example_6_5_21 x (∫ t in (0:ℝ)..x, 1/log t) := by
  have C := log_inverse_continuity.mono (show Icc 0 x ⊆ Ico (0:ℝ) 1 from
    fun t ht => ⟨ht.1,ht.2.trans_lt h.2⟩)
  exact .inl ⟨h,leftLimit h.1 (fun t ht => corollary_6_1_1 ht.2
    (C.mono (Icc_subset_Icc_left ht.1.le))) (C.intervalIntegrable_of_Icc h.1.le)⟩

-- 427:81-84 exercise LowerLiEquivalent | The derivative quotient is log x/(log x−1), tending to one.
theorem exercise_6_5_4_d :
    Tendsto (fun x : ℝ => (∫ t in (0:ℝ)..x, 1/log t)/(x/log x)) (𝓝[>] 0) (𝓝 1) := by
  have H : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  apply HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => 1/log x)
    (g' := fun x => (log x-1)/(log x)^2)
  · filter_upwards [H] with x h
    have C := log_inverse_continuity.mono (show Icc 0 x ⊆ Ico (0:ℝ) 1 from
      fun t ht => ⟨ht.1,ht.2.trans_lt h.2⟩)
    exact integral_hasDerivAt_right (C.intervalIntegrable_of_Icc h.1.le)
      ⟨univ,univ_mem,(measurable_const.div measurable_log).aestronglyMeasurable⟩
      (continuousAt_const.div (continuousAt_log h.1.ne') (log_neg h.1 h.2).ne)
  · filter_upwards [H] with x h
    convert! (hasDerivAt_id' x).div (hasDerivAt_log h.1.ne') (log_neg h.1 h.2).ne using 1
    field_simp [h.1.ne'] <;> ring
  · filter_upwards [H] with x h
    have N := log_neg h.1 h.2
    exact div_ne_zero (by linarith) (pow_ne_zero 2 N.ne)
  · have C := log_inverse_continuity.mono (show Icc 0 (1/2) ⊆ Ico (0:ℝ) 1 from
      fun t ht => ⟨ht.1,ht.2.trans_lt (by norm_num)⟩)
    have D := continuousOn_primitive_interval' (C.intervalIntegrable_of_Icc (μ := volume) (by norm_num : (0:ℝ) ≤ 1/2))
      left_mem_uIcc 0 left_mem_uIcc
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at D
    have ev : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 (1/2:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    simpa using D.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (ev.mono fun _ h => ⟨h.1.le,h.2.le⟩)))
  · simpa [div_eq_mul_inv] using (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ))
      (s := Ioi 0) tendsto_id).mul tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have Q := (tendsto_log_nhdsGT_zero.inv_tendsto_atBot.const_sub 1).inv₀ (by norm_num)
  simp only [sub_zero,inv_one] at Q
  apply Q.congr'
  filter_upwards [H] with x h
  have N := log_neg h.1 h.2
  have W : log x-1 ≠ 0 := by linarith
  change (1-(log x)⁻¹)⁻¹ = (1/log x)/((log x-1)/(log x)^2)
  rw [show 1-(log x)⁻¹ = (log x-1)/log x by field_simp [N.ne]]
  field_simp [N.ne,W] <;> ring
abbrev ExponentialIntegral := @exercise_6_5_4_a
abbrev EiExpansion := @exercise_6_5_4_b
abbrev DivergentEiSeries := @exercise_6_5_4_c
abbrev LowerLogIntegral := @p426_l38
abbrev LowerLiEquivalent := @exercise_6_5_4_d
end
end Zorich.MathematicalAnalysis1.Chapter06
