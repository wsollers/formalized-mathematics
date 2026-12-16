import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem helper_sine_cell (n : ℕ) :
    (∫ x in (n:ℝ)*π..(n+1)*π, |sin x|) = 2 := by
  have T := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
    (fun x => |sin x|) ((n:ℝ)*π)
  rw [zero_add,show π+n*π = (n+1)*π by ring] at T
  rw [← T]
  convert! integral_sin (a := 0) (b := π) using 1
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le pi_pos.le] at hx
    dsimp only
    rw [sin_add_nat_mul_pi,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  · norm_num
noncomputable abbrev AbsoluteSineCell := @helper_sine_cell

theorem helper_sinc_lower (n : ℕ) :
    2/π*(harmonic n:ℝ) ≤ ∫ x in (0:ℝ)..n*π, |sinc x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have T : (n:ℝ)*π ≤ (n+1)*π := by linarith [pi_pos]
    have A := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) T
      ((show Continuous (fun x => |sin x|/((n+1)*π)) by fun_prop).intervalIntegrable _ _)
      (continuous_sinc.abs.intervalIntegrable _ _) (by
        intro x hx
        have X := (show 0 ≤ (n:ℝ)*π by positivity).trans_lt hx.1
        rw [sinc_of_ne_zero X.ne',abs_div,abs_of_pos X]
        exact div_le_div_of_nonneg_left (abs_nonneg _) X hx.2.le)
    rw [intervalIntegral.integral_div,helper_sine_cell] at A
    rw [harmonic_succ,Nat.cast_succ,← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.abs.intervalIntegrable 0 ((n:ℝ)*π)) (continuous_sinc.abs.intervalIntegrable _ _)]
    push_cast
    convert! add_le_add ih A using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
noncomputable abbrev HarmonicSincLower := @helper_sinc_lower

theorem helper_sinc_upper (n : ℕ) :
    (∫ x in (0:ℝ)..(n+1)*π, |sinc x|) ≤ π + 2/π*(harmonic n:ℝ) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,harmonic_zero,Rat.cast_zero,mul_zero,add_zero]
    convert! intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
      (continuous_sinc.abs.intervalIntegrable _ _) (intervalIntegrable_const (c := (1:ℝ)))
      (fun x _ => abs_sinc_le_one x) using 1
    simp
  | succ n ih =>
    have T : (n+1:ℝ)*π ≤ (↑(n+1:ℕ)+1)*π := by push_cast;linarith [pi_pos]
    have A := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) T
      (continuous_sinc.abs.intervalIntegrable _ _)
      ((show Continuous (fun x => |sin x|/((n+1)*π)) by fun_prop).intervalIntegrable _ _) (by
        intro x hx
        have N : 0 < ((n:ℝ)+1)*π := by positivity
        have X := N.trans hx.1
        rw [sinc_of_ne_zero X.ne',abs_div,abs_of_pos X]
        exact div_le_div_of_nonneg_left (abs_nonneg _) N hx.1.le)
    rw [intervalIntegral.integral_div,← Nat.cast_succ,helper_sine_cell] at A
    rw [harmonic_succ,← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sinc.abs.intervalIntegrable 0 (((n:ℝ)+1)*π)) (continuous_sinc.abs.intervalIntegrable _ _)]
    push_cast at A ⊢
    convert! add_le_add ih A using 1
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
noncomputable abbrev HarmonicSincUpper := @helper_sinc_upper

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
