import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Vector

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

open Complex

noncomputable def example_5_18 (t : ℝ) : ℂ := t + (t:ℂ)^2 * example_5_17 (1/t^2)
noncomputable abbrev ComplexOscillatingDenominator := @example_5_18

noncomputable def example_5_18_D (t : ℝ) : ℂ :=
  1 + (2*t - 2*I/t)*example_5_17 (1/t^2)
noncomputable abbrev ComplexOscillatingDenominatorDerivative := @example_5_18_D

theorem example_5_18_deriv (hx : x ≠ 0) : HasDerivAt example_5_18 (example_5_18_D x) x := by
  have h : HasDerivAt (fun t : ℝ => 1/t^2) (-2/x^3) x := by
    convert! (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_pow 2 x) (pow_ne_zero _ hx) using 1
    norm_num
    field_simp
  have k := (example_5_17_deriv (1/x^2)).1.scomp x h
  have e := (hasDerivAt_id' x).ofReal_comp
  convert! e.add ((e.pow 2).mul k) using 1
  unfold example_5_18_D
  rw [Complex.real_smul]
  simp only [Pi.pow_apply,Function.comp_apply]
  push_cast
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx
  field_simp
  ring
noncomputable abbrev DerivativeOfComplexDenominator := @example_5_18_deriv

theorem example_5_18_bound (hx : 0 < x) : 2/x-1 ≤ ‖example_5_18_D x‖ := by
  let z : ℂ := 2*x - 2*I/x
  have h : 2/x ≤ ‖z‖ := by
    apply le_trans _ (abs_im_le_norm z)
    have e : z.im = -(2/x) := by
      unfold z
      simp [Complex.div_im, Complex.normSq_apply]
      field_simp
    rw [e,abs_neg,abs_of_pos (by positivity)]
  have k := norm_sub_le (example_5_18_D x) 1
  have H : example_5_18_D x - 1 = z * example_5_17 (1/x^2) := by
    simp [z,example_5_18_D]
  rw [H,norm_mul,show ‖example_5_17 (1/x^2)‖ = 1 from norm_exp_ofReal_mul_I _,mul_one,norm_one] at k
  linarith
noncomputable abbrev DenominatorDerivativeLowerBound := @example_5_18_bound

theorem example_5_18_ratio (hx : x ∈ Ioo (0 : ℝ) 1) :
    example_5_18_D x ≠ 0 ∧ ‖1/example_5_18_D x‖ ≤ x/(2-x) := by
  have h : (2-x)/x ≤ ‖example_5_18_D x‖ := by
    rw [sub_div,div_self hx.1.ne']
    exact example_5_18_bound hx.1
  have hp : 0 < (2-x)/x := div_pos (by linarith [hx.2]) hx.1
  refine ⟨norm_pos_iff.mp (hp.trans_le h),?_⟩
  simpa [one_div] using one_div_le_one_div_of_le hp h
noncomputable abbrev DerivativeRatioUpperBound := @example_5_18_ratio

theorem example_5_18_limits :
    Tendsto (fun t : ℝ => (t : ℂ)/example_5_18 t) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => 1/example_5_18_D t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => (t:ℂ)*example_5_17 (1/t^2)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have e (t : ℝ) : ‖example_5_17 t‖ = 1 := norm_exp_ofReal_mul_I _
    simpa [e] using ht.norm
  constructor
  · have H := tendsto_const_nhds.div (tendsto_const_nhds.add h)
      (by simp : (1:ℂ)+0 ≠ 0) (a := (1:ℂ))
    rw [add_zero,div_one] at H
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hn : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt ht')
    simp only [Pi.div_apply]
    rw [← mul_div_mul_left _ _ hn]
    unfold example_5_18
    congr 1 <;> ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H : Tendsto (fun t : ℝ => t/(2-t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ht.div (tendsto_const_nhds.sub ht) (by norm_num : (2:ℝ)-0 ≠ 0)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ H
  filter_upwards [(nhdsGT_basis (0:ℝ)).mem_of_mem one_pos] with t ht'
  exact (example_5_18_ratio ht').2
noncomputable abbrev DistinctComplexFunctionAndDerivativeRatioLimits := @example_5_18_limits

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
