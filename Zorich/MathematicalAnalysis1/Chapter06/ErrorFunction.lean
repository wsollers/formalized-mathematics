import Zorich.MathematicalAnalysis1.Chapter06.SpecialFunctions

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory intervalIntegral
open scoped ContDiff
variable {x : ℝ}

def erf (x : ℝ) := 1/√π * ∫ t in -x..x, bell t

-- 427:86-92 open exercise_6_5_5_a | The stated parity is false. Reversing the oriented interval negates the integral and its limit is one, not zero.
-- 427:86-92 correction CorrectErrorFunction | Corrected odd function, smooth at zero too. Explicit independent Gaussian exhaustion proves the normalization.
theorem exercise_6_5_5_a_corrected : OnCompacts bell ∧ Function.Odd erf ∧ ContDiff ℝ ∞ erf ∧
    Tendsto erf atTop (𝓝 1) := by
  have H : ContDiff ℝ ∞ bell := by unfold bell; fun_prop
  refine ⟨continuousLocal H.continuous,?_,?_,?_⟩
  · intro t; unfold erf; rw [neg_neg,integral_symm (-t) t,mul_neg]
  · have E : erf = fun t => 1/√π*(p380_l77 bell 0 t-p380_l77 bell 0 (-t)) := by
      ext t; unfold erf p380_l77
      rw [← integral_add_adjacent_intervals (H.continuous.intervalIntegrable (-t) 0)
        (H.continuous.intervalIntegrable 0 t),integral_symm 0 (-t)]; ring
    rw [E]
    exact contDiff_const.mul ((smoothPrimitive H 0).sub ((smoothPrimitive H 0).comp contDiff_neg))
  have L := intervalIntegral_tendsto_integral bell_integrable tendsto_neg_atTop_atBot tendsto_id
  rw [bell_integral] at L
  unfold erf
  simpa [one_div,(sqrt_pos.mpr pi_pos).ne'] using L.const_mul (1/√π)

-- 427:86-92 counterexample ErrorNotEven | A positive value is forced by the limit at infinity.
theorem exercise_6_5_5_a_obstruction : ¬ Function.Even erf := by
  obtain ⟨_,h,_,D⟩ := exercise_6_5_5_a_corrected
  obtain ⟨x,hx⟩ := (D.eventually (lt_mem_nhds zero_lt_one)).exists
  intro E; linarith [h x,E x]

-- 428:4-10 exercise GaussianHalf | Symmetry removes the moving lower limit for either sign of x.
theorem exercise_6_5_5_b_half (x : ℝ) : erf x = 2/√π * p380_l77 bell 0 x := by
  have H : Continuous bell := by unfold bell; fun_prop
  have E := integral_comp_neg (a := 0) (b := x) bell
  simp only [bell,neg_sq,neg_zero] at E
  unfold erf p380_l77
  rw [← integral_add_adjacent_intervals (H.intervalIntegrable (-x) 0) (H.intervalIntegrable 0 x)]
  unfold bell; rw [← E]; ring

def gaussTerms (x : ℝ) := 1/(2*x)-1/(4*x^3)+3/(8*x^5)-15/(16*x^7)

lemma bell_derivative (x : ℝ) : HasDerivAt bell (-2*x*bell x) x := by
  apply (((hasDerivAt_id' x).pow 2).neg.exp).congr_deriv
  simp [Pi.neg_apply,Pi.pow_apply,bell]; ring

lemma gaussTermDerivative (u : 0 < x) :
    HasDerivAt (fun t => 1-erf t-2/√π*bell t*gaussTerms t)
      (-(105/(8*√π))*bell x/x^8) x := by
  have H : Continuous bell := by unfold bell; fun_prop
  have E : HasDerivAt erf (2/√π*bell x) x := by
    rw [show erf = fun t => 2/√π*p380_l77 bell 0 t from funext exercise_6_5_5_b_half]
    exact (integral_hasDerivAt_right (H.intervalIntegrable 0 x)
      ⟨univ,univ_mem,H.aestronglyMeasurable⟩ H.continuousAt).const_mul _
  have X := hasDerivAt_id' x
  have D := ((hasDerivAt_const x (1:ℝ)).div (X.const_mul 2) (by change 2*x ≠ 0; positivity)).sub
    ((hasDerivAt_const x (1:ℝ)).div ((X.pow 3).const_mul 4) (by change 4*x^3 ≠ 0; positivity))
  have K := (D.add ((hasDerivAt_const x (3:ℝ)).div ((X.pow 5).const_mul 8) (by change 8*x^5 ≠ 0; positivity))).sub
    ((hasDerivAt_const x (15:ℝ)).div ((X.pow 7).const_mul 16) (by change 16*x^7 ≠ 0; positivity))
  apply ((E.const_sub 1).sub (((bell_derivative x).const_mul (2/√π)).mul K)).congr_deriv
  norm_num [Pi.pow_apply,gaussTerms]; field_simp <;> ring

-- 428:4-27 exercise ErrorExpansion | Four terms with alternating signs. Divide the residual by the full exterior scale exp(−x²)/x⁷ before taking its limit.
theorem exercise_6_5_5_b :
    Tendsto (fun x => (1-erf x-2/√π*bell x*gaussTerms x)/(bell x/x^7)) atTop (𝓝 0) := by
  have B : Tendsto bell atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have Q : Tendsto gaussTerms atTop (𝓝 0) := by
    have L (c d : ℝ) (u : 0 < d) (n : ℕ) (h : n ≠ 0) :
        Tendsto (fun x : ℝ => c/(d*x^n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop h).const_mul_atTop u)
    change Tendsto (fun t => gaussTerms t) atTop (𝓝 0)
    simpa [gaussTerms] using (((L 1 2 (by norm_num) 1 (by decide)).sub (L 1 4 (by norm_num) 3
      (by decide))).add (L 3 8 (by norm_num) 5 (by decide))).sub (L 15 16 (by norm_num) 7 (by decide))
  have D (t) (ht : 0 < t) : HasDerivAt (fun z => bell z/z^7) (-(bell t*(2*t^2+7))/t^8) t := by
    apply ((bell_derivative t).div ((hasDerivAt_id' t).pow 7) (show t^7 ≠ 0 from pow_ne_zero _ ht.ne')).congr_deriv
    norm_num [Pi.pow_apply,gaussTerms]; field_simp <;> ring
  apply HasDerivAt.lhopital_zero_atTop
    (f' := fun t => -(105/(8*√π))*bell t/t^8) (g' := fun t => -(bell t*(2*t^2+7))/t^8)
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => gaussTermDerivative ht)
    ((eventually_gt_atTop (0:ℝ)).mono fun t ht => D t ht)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold bell; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  · simpa using ((exercise_6_5_5_a_corrected.2.2.2.const_sub 1).sub ((B.const_mul (2/√π)).mul Q))
  · exact B.div_atTop (tendsto_pow_atTop (by decide))
  have G : Tendsto (fun t : ℝ => 2*t^2+7) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  apply ((tendsto_const_nhds (x := 105/(8*√π))).div_atTop G).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have P : 0 < bell t := exp_pos _
  field_simp <;> ring
abbrev CorrectErrorFunction := @exercise_6_5_5_a_corrected
abbrev ErrorNotEven := @exercise_6_5_5_a_obstruction
abbrev GaussianHalf := @exercise_6_5_5_b_half
abbrev ErrorExpansion := @exercise_6_5_5_b
end
end Zorich.MathematicalAnalysis1.Chapter06
