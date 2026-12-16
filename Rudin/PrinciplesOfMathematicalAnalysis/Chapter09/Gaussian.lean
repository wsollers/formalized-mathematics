import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real MeasureTheory

def example_9_43_cos (t : ℝ) := ∫ x : ℝ, exp (-x^2) * cos (x*t)
noncomputable abbrev GaussianCosine := @example_9_43_cos

def example_9_43_sin (t : ℝ) := ∫ x : ℝ, -(x * exp (-x^2)) * sin (x*t)
noncomputable abbrev GaussianSineMoment := @example_9_43_sin

theorem helper_gaussian_dom (u : ℝ → ℝ) (C : Continuous u) (h : ∀ x, |u x| ≤ 1) :
    Integrable fun x => exp (-x^2) * u x := by
  have G : Integrable fun x : ℝ => exp (-x^2) := by
    simpa using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  refine G.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (exp_pos _).le (h x)
noncomputable abbrev GaussianDomination := @helper_gaussian_dom

theorem example_9_43_derivative (t : ℝ) :
    Integrable (fun x : ℝ => exp (-x^2) * cos (x*t)) ∧
    Integrable (fun x : ℝ => -(x * exp (-x^2)) * sin (x*t)) ∧
    HasDerivAt example_9_43_cos (example_9_43_sin t) t := by
  have H := helper_gaussian_dom (fun x => cos (x*t)) (by fun_prop) (fun _ => abs_cos_le_one _)
  have G : Integrable fun x : ℝ => ‖x * exp (-x^2)‖ := by
    simpa using (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)).norm
  refine ⟨H, hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x : ℝ => exp (-x^2) * cos (x*t))
    (F' := fun t x : ℝ => -(x * exp (-x^2)) * sin (x*t))
    univ_mem (Eventually.of_forall fun _ => by fun_prop) H (by fun_prop)
    (ae_of_all _ fun x u _ => ?_) G (ae_of_all _ fun x u _ => ?_)⟩
  · rw [norm_mul, norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
  · convert! (((hasDerivAt_id' u).const_mul x).cos.const_mul (exp (-x^2))) using 1
    ring
noncomputable abbrev GaussianParameterDerivative := @example_9_43_derivative

theorem example_9_43_ode (t : ℝ) :
    2 * example_9_43_sin t + t * example_9_43_cos t = 0 := by
  obtain ⟨F,G,_⟩ := example_9_43_derivative t
  let u := fun x : ℝ => exp (-x^2)
  let v := fun x : ℝ => sin (x*t)
  let du := fun x : ℝ => 2 * -(x * exp (-x^2))
  let dv := fun x : ℝ => t * cos (x*t)
  have a : ∀ x, HasDerivAt u (du x) x := by
    intro x
    unfold u du
    convert! (hasDerivAt_pow 2 x).neg.exp using 1
    simp only [Pi.neg_apply]
    ring
  have b : ∀ x, HasDerivAt v (dv x) x := by
    intro x
    unfold v dv
    convert! ((hasDerivAt_id' x).mul_const t).sin using 1
    ring
  have P := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => a x) (fun x _ => b x)
    (by simpa only [Pi.mul_def, u, dv, mul_left_comm t] using F.const_mul t)
    (by simpa only [Pi.mul_def, du, v, mul_assoc] using G.const_mul 2)
    (helper_gaussian_dom v (by unfold v; fun_prop) (fun _ => abs_sin_le_one _))
  simp only [u,v,du,dv,mul_left_comm _ t, mul_assoc, integral_const_mul] at P
  unfold example_9_43_cos example_9_43_sin
  linarith
noncomputable abbrev GaussianDifferentialEquation := @example_9_43_ode

theorem example_9_43 (t : ℝ) : example_9_43_cos t = √π * exp (-(t^2)/4) := by
  let F := fun x => example_9_43_cos x * exp (x^2/4)
  have D (x : ℝ) : HasDerivAt F 0 x := by
    have d := (example_9_43_derivative x).2.2.mul ((hasDerivAt_pow 2 x).div_const 4).exp
    convert! d using 1
    linear_combination -(exp (x^2/4)/2) * example_9_43_ode x
  have H := is_const_of_deriv_eq_zero (fun x => (D x).differentiableAt)
    (fun x => (D x).deriv) t 0
  have Z : example_9_43_cos 0 = √π := by
    simpa [example_9_43_cos] using integral_gaussian 1
  simp only [F, Z, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    exp_zero, mul_one] at H
  rw [neg_div, exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne']
  exact H
noncomputable abbrev GaussianCosineTransform := @example_9_43

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
