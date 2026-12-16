import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Beta
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Ratio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Real MeasureTheory intervalIntegral

theorem exercise_8_31_beta (n : ℕ) :
    (∫ x in (-1:ℝ)..1, (1 - x^2)^n) =
      √π * Gamma (n + 1) / Gamma (n + (3/2:ℝ)) := by
  have C : Continuous (fun t : ℝ => (1 - t ^ 2) ^ n) := by fun_prop
  have A := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1)
    (fun t => (1 - t^2)^n)
  simp only [neg_sq, neg_zero] at A
  have B := (theorem_8_20 (by norm_num : (0:ℝ) < 1/2)
    (by positivity : (0:ℝ) < n + 1)).2
  rw [Gamma_one_half_eq, show (1/2:ℝ) + (n + 1) = n + (3/2:ℝ) by ring] at B
  rw [← B, ← integral_add_adjacent_intervals (C.intervalIntegrable _ 0)
    (C.intervalIntegrable _ _), ← A, ← two_mul, ← intervalIntegral.integral_const_mul]
  let g := fun t : ℝ => t ^ ((1/2:ℝ)-1) * (1-t) ^ ((n:ℝ)+1-1)
  have D := integral_comp_mul_deriv_of_deriv_nonneg (a := (0:ℝ)) (b := 1)
    (f := fun x => x^2) (f' := fun x => 2*x) (g := g) (by fun_prop)
    (fun x _ => by simpa using (hasDerivAt_pow 2 x))
    (fun x hx => by simp at hx; linarith [hx.1])
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow] at D
  change _ = ∫ t in (0:ℝ)..1, g t
  rw [← D]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with x hx
  rw [uIoc_of_le zero_le_one] at hx
  have p := hx.1
  simp only [Function.comp_apply, g, add_sub_cancel_right, rpow_natCast]
  rw [show (1/2:ℝ)-1 = -(1/2:ℝ) by norm_num, rpow_neg (sq_nonneg _),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq p.le]
  field_simp
noncomputable abbrev KernelBetaIntegral := @exercise_8_31_beta

theorem exercise_8_31 :
    Tendsto (fun n : ℕ => √(n:ℝ) * ∫ x in (-1:ℝ)..1, (1 - x^2)^n) atTop (𝓝 (√π)) := by
  have T := ((exercise_8_30 (3/2)).comp tendsto_natCast_atTop_atTop).inv₀ one_ne_zero
    |>.const_mul (√π)
  rw [inv_one, mul_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, exercise_8_31_beta, Gamma_add_one p.ne', inv_div]
  rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, rpow_add p, rpow_one, ← sqrt_eq_rpow]
  ring
noncomputable abbrev KernelMassLimit := @exercise_8_31

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
