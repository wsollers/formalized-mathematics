import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.Condensation
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Asymptotics

theorem helper_eventually_nonnegative_series_iff (a : ℕ → ℝ) (ha : ∀ᶠ n in atTop, 0 ≤ a n) :
    definition_3_21_converges a ↔ Summable a := by
  constructor
  · intro h
    have hnorm : definition_3_21_converges (fun n => ‖a n‖) := by
      apply theorem_3_25a _ a h
      filter_upwards [ha] with n hn
      simp [Real.norm_eq_abs,abs_of_nonneg hn]
    exact ((helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp hnorm).of_norm
  · rintro ⟨s,hs⟩
    exact ⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩
abbrev EventuallyNonnegativeOrderedSeriesBridge := @helper_eventually_nonnegative_series_iff

theorem helper_scaled_log_equivalent (c : ℝ) (hc : 0 < c) :
    (fun n : ℕ => Real.log ((n:ℝ)*c)) ~[atTop] (fun n : ℕ => Real.log (n:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hn : Tendsto (fun n : ℕ => ‖Real.log (n:ℝ)‖) atTop atTop := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (helper_nat_log_nonnegative _)] using ht
  have he := (IsEquivalent.refl (u := fun n : ℕ => Real.log (n:ℝ)) (l := atTop)).add_const_of_norm_tendsto_atTop
    (c := Real.log c) hn
  apply he.congr_left
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (Real.log_mul (by exact_mod_cast Nat.ne_of_gt hn) (ne_of_gt hc)).symm
abbrev MultiplicativeLogArgumentHasSameAsymptotics := @helper_scaled_log_equivalent

theorem helper_scaled_log_series (c : ℝ) (hc : 0 < c) (q : ℕ) :
    (Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log ((n:ℝ)*c))^q))) ↔ 1 < q := by
  have he := (IsEquivalent.refl (u := fun n : ℕ => (n:ℝ)) (l := atTop)).mul
    ((helper_scaled_log_equivalent c hc).pow q)
  have hi := (IsEquivalent.refl (u := fun _ : ℕ => (1:ℝ)) (l := atTop)).div he
  have hi' : (fun n : ℕ => 1/((n:ℝ)*(Real.log ((n:ℝ)*c))^q)) ~[atTop]
      (fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^q)) := hi
  have hiff : (Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log ((n:ℝ)*c))^q))) ↔
      Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^q)) :=
    ⟨fun h => summable_of_isBigO_nat h hi'.symm.isBigO,
      fun h => summable_of_isBigO_nat h hi'.isBigO⟩
  rw [hiff]
  simpa only [Real.rpow_natCast,Nat.one_lt_cast] using
    helper_log_series_nonnegative_exponent (q:ℝ) (Nat.cast_nonneg q)
abbrev ScaledLogarithmicSeriesCriterion := @helper_scaled_log_series

theorem helper_iterated_log_eventually_nonnegative (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ 1/((n:ℝ)*Real.log (n:ℝ)*(Real.log (Real.log (n:ℝ)))^q) := by
  have h := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop))).eventually_ge_atTop 0
  filter_upwards [h] with n hn
  exact div_nonneg zero_le_one (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (helper_nat_log_nonnegative n)) (pow_nonneg hn q))
abbrev IteratedLogSeriesTermsEventuallyNonnegative := @helper_iterated_log_eventually_nonnegative

theorem helper_iterated_log_summable (q : ℕ) :
    (Summable (fun n : ℕ => 1/((n:ℝ)*Real.log (n:ℝ)*(Real.log (Real.log (n:ℝ)))^q))) ↔ 1 < q := by
  have hmono : ∀ᶠ n : ℕ in atTop,
      1/(((n+1:ℕ):ℝ)*Real.log ((n+1:ℕ):ℝ)*(Real.log (Real.log ((n+1:ℕ):ℝ)))^q) ≤
      1/((n:ℝ)*Real.log (n:ℝ)*(Real.log (Real.log (n:ℝ)))^q) := by
    have ht := (Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop 2
    filter_upwards [ht,eventually_ge_atTop 2] with n hlog hn
    dsimp only [Function.comp_def] at hlog
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hle : (n:ℝ) ≤ (n+1:ℕ) := by exact_mod_cast Nat.le_succ n
    have hlogle := Real.log_le_log (by linarith : (0:ℝ)<n) hle
    have hll := Real.log_pos (by linarith : 1<Real.log (n:ℝ))
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul
    · exact mul_le_mul hle hlogle (by linarith) (by positivity)
    · exact pow_le_pow_left₀ hll.le (Real.log_le_log (by linarith) hlogle) q
    · exact pow_nonneg hll.le q
    · exact mul_nonneg (by positivity) (by linarith)
  rw [← summable_condensed_iff_of_eventually_nonneg (helper_iterated_log_eventually_nonnegative q) hmono]
  have he : (fun k : ℕ => (2:ℝ)^k *
      (1/(((2^k:ℕ):ℝ)*Real.log ((2^k:ℕ):ℝ)*(Real.log (Real.log ((2^k:ℕ):ℝ)))^q))) =ᶠ[atTop]
      (fun k : ℕ => (1/Real.log 2)*(1/((k:ℝ)*(Real.log ((k:ℝ)*Real.log 2))^q))) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    push_cast
    rw [Real.log_pow]
    simp only [one_div,mul_inv_rev]
    have h2 : (2:ℝ)^k ≠ 0 := by positivity
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  rw [summable_congr_atTop he,summable_mul_left_iff (by positivity)]
  exact helper_scaled_log_series (Real.log 2) (Real.log_pos (by norm_num)) q
abbrev IteratedLogarithmicSeriesCriterion := @helper_iterated_log_summable

theorem iterated_log_series :
    definition_3_21_diverges (fun n : ℕ =>
      1/(((n+3:ℕ):ℝ)*Real.log ((n+3:ℕ):ℝ)*Real.log (Real.log ((n+3:ℕ):ℝ)))) ∧
    definition_3_21_converges (fun n : ℕ =>
      1/(((n+3:ℕ):ℝ)*Real.log ((n+3:ℕ):ℝ)*(Real.log (Real.log ((n+3:ℕ):ℝ)))^2)) := by
  have h (q : ℕ) : definition_3_21_converges (fun n : ℕ =>
      1/(((n+3:ℕ):ℝ)*Real.log ((n+3:ℕ):ℝ)*(Real.log (Real.log ((n+3:ℕ):ℝ)))^q)) ↔ 1<q := by
    rw [helper_eventually_nonnegative_series_iff _
      ((tendsto_add_atTop_nat 3).eventually (helper_iterated_log_eventually_nonnegative q))]
    rw [summable_nat_add_iff 3 (f := fun n : ℕ =>
      1/((n:ℝ)*Real.log (n:ℝ)*(Real.log (Real.log (n:ℝ)))^q)),helper_iterated_log_summable]
  constructor
  · simpa only [definition_3_21_diverges,pow_one,lt_self_iff_false,iff_false] using h 1
  · exact (h 2).mpr (by norm_num)
abbrev IteratedLogarithmConvergenceBoundaryExamples := @iterated_log_series

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
