import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Pulse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real MeasureTheory

theorem exercise_8_13_coeff {n : ℤ} (h : n ≠ 0) :
    fourierCoeffOn two_pi_pos (fun x => (x:ℂ)) n = Complex.I / n := by
  have C : fourierCoeffOn two_pi_pos (fun _ => (1:ℂ)) n = 0 := by
    rw [fourierCoeffOn_of_hasDerivAt two_pi_pos h (f' := fun _ => 0)
      (fun x _ => hasDerivAt_const x _) intervalIntegrable_const]
    simp [fourierCoeffOn_eq_integral]
  rw [fourierCoeffOn_of_hasDerivAt two_pi_pos h (f' := fun _ => 1)
    (fun x _ => by simpa using! (hasDerivAt_id' x).ofReal_comp) intervalIntegrable_const,C]
  simp only [Complex.ofReal_zero,QuotientAddGroup.mk_zero,fourier_eval_zero,
    sub_zero,one_mul,mul_zero,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp
  <;> simp [sq,Complex.I_mul_I]
noncomputable abbrev SawtoothCoefficients := @exercise_8_13_coeff

theorem exercise_8_13_mean :
    fourierCoeffOn two_pi_pos (fun x => (x:ℂ)) 0 = π := by
  rw [fourierCoeffOn_eq_integral,neg_zero]
  simp only [fourier_zero,ContinuousMap.one_apply,one_smul,sub_zero,Complex.real_smul]
  rw [intervalIntegral.integral_ofReal,integral_id]
  push_cast
  field_simp
  <;> ring
noncomputable abbrev SawtoothMean := @exercise_8_13_mean

theorem exercise_8_13 :
    HasSum (fun k : ℕ => (1:ℝ)/(k+1)^2) (π^2/6) := by
  let a := fun n => ‖fourierCoeffOn two_pi_pos (fun x => (x:ℂ)) n‖^2
  have M : MemLp (fun x : ℝ => (x:ℂ)) 2 (volume.restrict (Ioc 0 (2*π))) := by
    rw [restrict_Ioc_eq_restrict_Icc]
    apply MemLp.of_bound Complex.continuous_ofReal.aestronglyMeasurable (2*π)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have T := hasSum_sq_fourierCoeffOn two_pi_pos M
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs,integral_pow,sub_zero,smul_eq_mul] at T
  have E (k : ℕ) : a (k+1:ℤ) + a (-(k+1:ℤ)) = 2*((1:ℝ)/(k+1)^2) := by
    have K : (k:ℤ)+1 ≠ 0 := by omega
    unfold a
    rw [exercise_8_13_coeff K,exercise_8_13_coeff (neg_ne_zero.mpr K)]
    simp only [norm_div,Complex.norm_I,Complex.norm_intCast]
    simp only [Int.cast_neg,Int.cast_add,
      Int.cast_natCast,Int.cast_one,abs_neg,one_div,inv_pow,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+1)]
    ring
  have V := ((T.comp helper_band).sub_const (a 0)).div_const 2
  have A : a 0 = π^2 := by simp [a,exercise_8_13_mean,Real.norm_eq_abs,sq_abs]
  apply (hasSum_iff_tendsto_nat_of_nonneg (by intro k; positivity) _).mpr
  rw [show ((2*π)⁻¹ * (((2*π)^(2+1)-0^(2+1))/((↑(2:ℕ):ℝ)+1)) - a 0)/2 = π^2/6 by
    rw [A]; norm_num; field_simp; ring] at V
  apply V.congr
  · intro N
    change ((∑ m ∈ Finset.Icc (-(N:ℤ)) N, a m) - a 0)/2 = _
    rw [helper_symmetric a _ E,add_sub_cancel_left,← Finset.mul_sum]
    ring
noncomputable abbrev SawtoothBasel := @exercise_8_13

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
