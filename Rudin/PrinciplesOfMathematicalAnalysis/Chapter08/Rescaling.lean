import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gaussian

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def helper_base (x u : ℝ) := ((1+u)*exp (-u))^x
noncomputable abbrev StirlingBase := @helper_base

theorem theorem_8_22_substitution {x : ℝ} (hx : 0 < x) :
    Gamma (x+1) = x^(x+1)*exp (-x) * ∫ u in Ioi (-1:ℝ), StirlingBase x u := by
  let g := fun t : ℝ => exp (-t)*t^x
  have A := integral_comp_mul_left_Ioi g 0 hx
  rw [mul_zero,smul_eq_mul] at A
  have B : (∫ u in Ioi (-1:ℝ), g (x*(1+u))) = ∫ v in Ioi (0:ℝ), g (x*v) := by
    rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi]
    conv_rhs => rw [← integral_add_left_eq_self _ (1:ℝ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards with t
    simp only [indicator,mem_Ioi,show 0 < 1+t ↔ -1 < t by constructor <;> intro <;> linarith]
  rw [Gamma_eq_integral (by positivity : 0 < x+1),add_sub_cancel_right]
  change (∫ t in Ioi (0:ℝ), g t) = _
  rw [← mul_inv_cancel_left₀ hx.ne' (∫ t in Ioi (0:ℝ), g t),← A,← B,
    ← integral_const_mul,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have p : 0 < 1+u := by linarith [show -1 < u from hu]
  unfold g StirlingBase helper_base
  rw [mul_rpow hx.le p.le,mul_rpow p.le (exp_pos _).le,← exp_mul,rpow_add_one hx.ne',
    show -(x*(1+u)) = -x + -u*x by ring,exp_add]
  ring
noncomputable abbrev StirlingFirstSubstitution := @theorem_8_22_substitution

def stirling_dominance (x s : ℝ) :=
  if -1 < √(2/x)*s then StirlingBase x (√(2/x)*s) else 0
noncomputable abbrev StirlingDomination := @stirling_dominance

theorem helper_cutoff : StirlingDomination 2 (-1) = 0 := by
  norm_num [StirlingDomination,stirling_dominance]
noncomputable abbrev StirlingCutoffCounterexample := @helper_cutoff

theorem theorem_8_22_rescale {x : ℝ} (hx : 0 < x) :
    Gamma (x+1) = x^x*exp (-x)*√(2*x) * ∫ s : ℝ, StirlingDomination x s := by
  have R : 0 < √(2/x) := by positivity
  have A := Measure.integral_comp_mul_left
    ((Ioi (-1:ℝ)).indicator (StirlingBase x)) (√(2/x))
  rw [abs_of_pos (inv_pos.mpr R),smul_eq_mul,integral_indicator measurableSet_Ioi] at A
  change (∫ s : ℝ, StirlingDomination x s) = _ at A
  rw [A,theorem_8_22_substitution hx,rpow_add_one hx.ne',
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring
noncomputable abbrev StirlingSecondSubstitution := @theorem_8_22_rescale

theorem theorem_8_22_integrable {x : ℝ} (hx : 0 < x) :
    Integrable (StirlingDomination x) := by
  by_contra h
  have A := theorem_8_22_rescale hx
  rw [integral_undef h,mul_zero] at A
  exact (Gamma_pos_of_pos (by positivity : 0 < x+1)).ne' A
noncomputable abbrev StirlingIntegrability := @theorem_8_22_integrable

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
