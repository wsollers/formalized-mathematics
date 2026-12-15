import Bridger.RealAnalysisConstructive.Chapter05.IntegralTest

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Filter Real Chapter03

abbrev exercise_5_3_17_a := proposition_3_3_16
abbrev HarmonicIntegralExercise := @exercise_5_3_17_a

theorem exercise_5_3_17_b : Conv (fun k => 1/((k:ℝ)+1)^2) := by
  simpa [ps,rpow_two] using (show Conv (fun k => ps 2 k) from remark_3_3_20.2)
abbrev InverseSquareSeriesExercise := @exercise_5_3_17_b

abbrev exercise_5_3_17_c := proposition_3_3_18
abbrev PowerSeriesDichotomy := @exercise_5_3_17_c

theorem exercise_5_3_17_d : Tendsto (pref (fun k => log ((k:ℝ)+1)/((k:ℝ)+1))) atTop atTop := by
  refine theorem_3_3_17_2 (s := harm) ?_ p133_l119.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (exp 1))] with n i
  rw [harm,abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_right ((le_log_iff_exp_le (by positivity)).mpr (by linarith))
    (by positivity)
abbrev LogOverIndex := @exercise_5_3_17_d

def logTerm (p n : ℕ) : ℝ := 1/((n:ℝ)*(log n)^p)

lemma logPositive (p : ℕ) : ∀ n, 0 ≤ logTerm p (n+2) := by
  intro n
  unfold logTerm; push_cast
  have i := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n:ℝ)+2)
  positivity

theorem p201_l70 (p : ℕ) : Conv (fun n => logTerm p (n+2)) ↔ 1 < p := by
  have h : 0 ≤ᶠ[atTop] logTerm p := by
    filter_upwards [eventually_ge_atTop 2] with n i
    simpa [Nat.sub_add_cancel i] using logPositive p (n-2)
  have m : ∀ᶠ n in atTop, logTerm p (n+1) ≤ logTerm p n := by
    filter_upwards [eventually_ge_atTop 2] with n i
    have q : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have r := log_pos q
    unfold logTerm; push_cast
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ r.le (log_le_log (by linarith)
      (by linarith)) p) (by positivity) (by positivity)
  have e : (fun n : ℕ => (2:ℝ)^n*logTerm p (2^n)) =
      (fun n : ℕ => (1/(n:ℝ)^p)*((log 2)^p)⁻¹) := by
    funext n
    unfold logTerm
    push_cast
    simp only [log_pow,mul_pow,one_div,mul_inv_rev]
    have k := pow_ne_zero n (by norm_num : (2:ℝ) ≠ 0)
    calc
      _ = ((log 2)^p)⁻¹*((n:ℝ)^p)⁻¹*((2:ℝ)^n*((2:ℝ)^n)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ k,mul_one,mul_comm]
  rw [positiveSum (logPositive p),summable_nat_add_iff 2,
    ← summable_condensed_iff_of_eventually_nonneg h m,e,
    summable_mul_right_iff (inv_ne_zero (pow_ne_zero p (log_pos (by norm_num : (1:ℝ) < 2)).ne')),
    summable_one_div_nat_pow]
abbrev CondensedLogSeries := @p201_l70

theorem exercise_5_3_17_e :
    Tendsto (pref (fun n => 1/(((n:ℝ)+2)*log ((n:ℝ)+2)))) atTop atTop := by
  simpa [logTerm] using (escapesUp (logPositive 1)).mp (mt (p201_l70 1).mp (lt_irrefl 1))
abbrev OneLogDivergence := @exercise_5_3_17_e

theorem exercise_5_3_17_f : Conv (fun n => 1/(((n:ℝ)+2)*log ((n:ℝ)+2)^2)) := by
  simpa [logTerm] using (p201_l70 2).mpr (by decide)
abbrev TwoLogsConvergence := @exercise_5_3_17_f

end
end Bridger.RealAnalysisConstructive.Chapter05
