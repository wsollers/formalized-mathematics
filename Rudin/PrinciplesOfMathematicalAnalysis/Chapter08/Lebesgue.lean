import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Fejer
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.SincGrowth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

def exercise_8_21_constant (n : ℕ) :=
  (∫ t in -π..π, ‖DirichletKernel n t‖)/(2*π)
noncomputable abbrev LebesgueConstant := @exercise_8_21_constant

theorem helper_dirichlet_half (n : ℕ) :
    LebesgueConstant n = (∫ t in (0:ℝ)..π, ‖DirichletKernel n t‖)/π := by
  have C : Continuous (fun t => ‖DirichletKernel n t‖) := by
    unfold DirichletKernel definition_8_13_kernel Mode definition_8_9_mode
    fun_prop
  have A := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := π)
    (fun t => ‖DirichletKernel n t‖)
  have E (t : ℝ) : DirichletKernel n (-t) = DirichletKernel n t := by
    simp [helper_dirichlet_real,CosineKernel,helper_cosine_sum]
  simp only [E,neg_zero] at A
  unfold LebesgueConstant exercise_8_21_constant
  rw [← intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable _ 0)
    (C.intervalIntegrable _ _),← A]
  ring
noncomputable abbrev LebesgueHalfPeriod := @helper_dirichlet_half

theorem helper_recip_sine {y : ℝ} (p : 0 < y) (h : y ≤ π/2) :
    (sin y)⁻¹ ≤ y⁻¹+π := by
  have S := sin_pos_of_pos_of_lt_pi p (by linarith [pi_pos])
  have E : y ≤ π*sin y := by
    have T := mul_le_sin p.le h
    field_simp at T
    linarith
  field_simp
  nlinarith [sin_gt_sub_cube p, show y ≤ 6 by linarith [pi_lt_four],
    mul_le_mul_of_nonneg_left E p.le,mul_le_mul_of_nonneg_right
      (show y ≤ 6 by linarith [pi_lt_four]) (sq_nonneg y)]
noncomputable abbrev SineReciprocalEstimate := @helper_recip_sine

theorem helper_kernel_comparison (n : ℕ) {x : ℝ} (h : x ∈ Ioo 0 π) :
    let u := (n:ℝ)+1/2
    2*u*|sinc (u*x)| ≤ ‖DirichletKernel n x‖ ∧
    ‖DirichletKernel n x‖ ≤ 2*u*|sinc (u*x)|+π := by
  intro u
  have P : 0 < u := by unfold u;positivity
  have X := h.1
  have T := half_pos X
  have S := sin_pos_of_pos_of_lt_pi T (by linarith [h.2])
  rw [definition_8_13_sine n x S.ne',norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos S,sinc_of_ne_zero (mul_pos P X).ne',
    abs_div,abs_of_pos (mul_pos P X),show 2*u*(|sin (u*x)|/(u*x)) =
      |sin (u*x)| * (x/2)⁻¹ by field_simp]
  change |sin (u*x)| * _ ≤ |sin (u*x)| / _ ∧ |sin (u*x)| / _ ≤ _
  rw [div_eq_mul_inv (|sin (u*x)|) (sin (x/2))]
  constructor
  · exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le S (sin_le T.le)) (abs_nonneg _)
  · have A := mul_le_mul_of_nonneg_left (helper_recip_sine T (by linarith [h.2]))
      (abs_nonneg (sin (u*x)))
    linarith [mul_le_mul_of_nonneg_right (abs_sin_le_one (u*x)) pi_pos.le]
noncomputable abbrev DirichletSincComparison := @helper_kernel_comparison

theorem exercise_8_21_comparison (n : ℕ) :
    4/π^2*(harmonic n:ℝ) ≤ LebesgueConstant n ∧
    LebesgueConstant n ≤ 4/π^2*(harmonic n:ℝ) + 2+π := by
  let u := (n:ℝ)+1/2
  have P : 0 < u := by unfold u;positivity
  have C : Continuous (fun t => ‖DirichletKernel n t‖) := by
    unfold DirichletKernel definition_8_13_kernel Mode definition_8_9_mode
    fun_prop
  have S : Continuous (fun x => 2*u*|sinc (u*x)|) :=
    continuous_const.mul (continuous_sinc.comp (continuous_const.mul continuous_id)).abs
  have J := C.intervalIntegrable 0 π (μ := volume)
  have I := S.intervalIntegrable 0 π (μ := volume)
  have A := intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le I J
    (fun x hx => (helper_kernel_comparison n hx).1)
  have B := intervalIntegral.integral_mono_on_of_le_Ioo pi_pos.le J
    (I.add (intervalIntegrable_const (c := π))) (fun x hx => (helper_kernel_comparison n hx).2)
  have K : (∫ x in (0:ℝ)..π, 2*u*|sinc (u*x)|) = 2*(∫ x in (0:ℝ)..u*π, |sinc x|) := by
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left
      (fun x => |sinc x|) P.ne',mul_zero,smul_eq_mul]
    field_simp
  rw [K] at A
  rw [intervalIntegral.integral_add I intervalIntegrable_const,K,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at B
  have L := (helper_sinc_lower n).trans (intervalIntegral.integral_mono_interval
    le_rfl (by positivity) (show (n:ℝ)*π ≤ u*π by unfold u;linarith [pi_pos])
    (Eventually.of_forall fun x => abs_nonneg _) (continuous_sinc.abs.intervalIntegrable _ _))
  have U := (intervalIntegral.integral_mono_interval le_rfl
    (show 0 ≤ u*π by positivity) (show u*π ≤ (n+1)*π by unfold u;linarith [pi_pos])
    (Eventually.of_forall fun x => abs_nonneg _) (continuous_sinc.abs.intervalIntegrable _ _)).trans
    (helper_sinc_upper n)
  rw [helper_dirichlet_half]
  constructor
  · field_simp at L ⊢
    rw [mul_comm π u] at L
    linarith [mul_le_mul_of_nonneg_right A pi_pos.le]
  · field_simp at U ⊢
    linarith [mul_le_mul_of_nonneg_right B pi_pos.le]
noncomputable abbrev LebesgueHarmonicComparison := @exercise_8_21_comparison

theorem exercise_8_21 :
    ∃ C K : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      C*log n < LebesgueConstant n ∧ |LebesgueConstant n - 4/π^2*log n| ≤ K := by
  refine ⟨4/π^2,4/π^2+2+π,by positivity,fun n hn => ?_⟩
  have X : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨A,B⟩ := exercise_8_21_comparison n
  have L := log_add_one_le_harmonic n
  push_cast at L
  have P : 0 < 4/π^2 := by positivity
  have G := (mul_lt_mul_of_pos_left ((log_lt_log X (by linarith : (n:ℝ) < n+1)).trans_le L) P).trans_le A
  exact ⟨G,abs_le.mpr ⟨by linarith [pi_pos],
    by linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) P.le]⟩⟩
noncomputable abbrev LebesgueConstants := @exercise_8_21

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
