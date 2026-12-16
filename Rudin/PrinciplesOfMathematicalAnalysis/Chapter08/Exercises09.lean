import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Correction
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem exercise_8_9 :
    Tendsto (fun n : ℕ => (harmonic n:ℝ)-log n) atTop (𝓝 eulerMascheroniConstant) :=
  tendsto_harmonic_sub_log
noncomputable abbrev EulerConstant := @exercise_8_9

theorem helper_log_error {u : ℝ} (p : 0 < u) :
    u-u^2/2 ≤ log (1+u) ∧ log (1+u) ≤ u-u^2/(2*(1+u)) := by
  have H : -1 < u := by linarith
  have A := theorem_8_22_strict (show (0:ℝ) ∈ Ioi (-1) by norm_num) H p
  rw [theorem_8_22_zero] at A
  have B : 1/(1+u) ≤ StirlingAuxiliary u := by
    conv_lhs => lhs; rw [← theorem_8_22_zero]
    unfold StirlingAuxiliary stirling_aux
    simp only [zero_mul,add_zero,div_one]
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      ((helper_cont H).intervalIntegrable_of_Icc zero_le_one)
    intro t ht
    exact div_le_div_of_nonneg_left (mul_nonneg two_pos.le ht.1) (helper_den H ht)
      (by nlinarith [ht.2])
  rw [theorem_8_22_formula H p.ne'] at A B
  constructor
  · field_simp at A ⊢
    linarith
  · field_simp at B ⊢
    linarith
noncomputable abbrev LogarithmicRemainderBounds := @helper_log_error

def helper_shift (n : ℕ) := (harmonic n:ℝ)-log n - 1/(2*(n:ℝ))
noncomputable abbrev ShiftedHarmonic := @helper_shift

theorem helper_shift_step {n : ℕ} (hn : 1 ≤ n) :
    ShiftedHarmonic n ≤ ShiftedHarmonic (n+1) ∧
    ShiftedHarmonic (n+1) + 1/(2*((n:ℝ)+1)^2) ≤ ShiftedHarmonic n + 1/(2*(n:ℝ)^2) := by
  have N : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨L,U⟩ := helper_log_error (show 0 < 1/(n:ℝ) by positivity)
  rw [show (1:ℝ)+1/n = (n+1)/n by field_simp,log_div (by positivity) N.ne'] at L U
  unfold ShiftedHarmonic helper_shift
  rw [harmonic_succ]
  push_cast
  constructor
  · field_simp at U ⊢
    linarith
  · field_simp at L ⊢
    nlinarith [mul_le_mul_of_nonneg_left L (by positivity : (0:ℝ) ≤ ((n:ℝ)+1)^2)]
noncomputable abbrev ShiftedHarmonicIncrements := @helper_shift_step

theorem exercise_8_9_error {n : ℕ} (hn : 1 ≤ n) :
    ShiftedHarmonic n ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ ShiftedHarmonic n + 1/(2*(n:ℝ)^2) := by
  have X : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have T : Tendsto ShiftedHarmonic atTop (𝓝 eulerMascheroniConstant) := by
    simpa only [sub_zero] using! exercise_8_9.sub (tendsto_const_nhds.div_atTop
      (X.const_mul_atTop two_pos) (a := (1:ℝ)))
  have V := T.add (tendsto_const_nhds.div_atTop
    (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp X).const_mul_atTop (by norm_num : (0:ℝ)<2)) (a := (1:ℝ)))
  rw [add_zero] at V
  constructor
  · apply ge_of_tendsto T
    filter_upwards [eventually_ge_atTop n] with m hm
    exact monotoneOn_nat_Ici_of_le_succ (fun k hk => (helper_shift_step hk).1) hn (hn.trans hm) hm
  · apply le_of_tendsto V
    filter_upwards [eventually_ge_atTop n] with m hm
    exact antitoneOn_nat_Ici_of_succ_le (f := fun k => ShiftedHarmonic k + 1/(2*(k:ℝ)^2))
      (fun k hk => by simpa only [Nat.cast_add,Nat.cast_one] using (helper_shift_step hk).2)
      hn (hn.trans hm) hm
noncomputable abbrev EulerConstantError := @exercise_8_9_error

theorem exercise_8_9_threshold (m : ℕ) :
    100 < (harmonic (10^m):ℝ) ↔ 44 ≤ m := by
  have A := harmonic_le_one_add_log (10^m)
  have B := log_add_one_le_harmonic (10^m)
  push_cast at A B
  have C := (Real.log_le_log (by positivity : (0:ℝ) < 10^m)
    (le_add_of_nonneg_right zero_le_one)).trans B
  rw [Real.log_pow,Real.log_ten_eq] at A C
  constructor
  · intro H
    by_contra! h
    have M : (m:ℝ) ≤ 43 := by exact_mod_cast (show m ≤ 43 by omega)
    have D := mul_le_mul_of_nonneg_right M (show 0 ≤ log 2+log 5 by
      linarith [log_two_gt_d9,log_five_gt_d9])
    by_cases h0 : m = 0
    · subst m; norm_num at H
    have P : 10 ≤ (10:ℕ)^m := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 10) (show 1 ≤ m by omega)
    have Y := (exercise_8_9_error (n := 10^m) (by omega)).1.trans_lt eulerMascheroniConstant_lt_two_thirds
    unfold ShiftedHarmonic helper_shift at Y
    push_cast at Y
    rw [Real.log_pow,Real.log_ten_eq] at Y
    have Q : (10:ℝ) ≤ 10^m := by exact_mod_cast P
    have W : (1:ℝ)/(2*10^m) ≤ 1/20 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    linarith [log_two_lt_d9,log_five_lt_d9]
  · intro h
    have M : (44:ℝ) ≤ m := by exact_mod_cast h
    have D := mul_le_mul_of_nonneg_right M (show 0 ≤ log 2+log 5 by
      linarith [log_two_gt_d9,log_five_gt_d9])
    linarith [log_two_gt_d9,log_five_gt_d9]
noncomputable abbrev HarmonicPowerThreshold := @exercise_8_9_threshold

set_option maxHeartbeats 1600000 in
theorem exercise_8_9_digits :
    0.5772 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5773 := by
  have E : (harmonic 128:ℝ) =
      72552921080947538317446905633815133414572988188576608701 /
      13353756090997411579403749204440236542538872688049072000 := by
    norm_num [harmonic,Finset.sum_range_succ]
  obtain ⟨A,B⟩ := exercise_8_9_error (by decide : 1 ≤ 128)
  unfold ShiftedHarmonic helper_shift at A B
  rw [E,show (↑(128:ℕ):ℝ) = 2^7 by norm_num,Real.log_pow] at A B
  norm_num at A B
  constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]
noncomputable abbrev EulerConstantDigits := @exercise_8_9_digits

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
