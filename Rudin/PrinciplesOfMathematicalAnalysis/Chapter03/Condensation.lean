import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SeriesConvergence
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_27 (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → a n ≤ a m) :
    definition_3_21_converges a ↔ definition_3_21_converges (fun k => (2:ℝ)^k*a (2^k)) := by
  rw [helper_nonnegative_series_iff a ha,
    helper_nonnegative_series_iff _ (fun k => mul_nonneg (by positivity) (ha _))]
  exact (summable_condensed_iff_of_nonneg ha hm).symm
abbrev CauchyCondensationTest := @theorem_3_27

theorem theorem_3_27_upper (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → a n ≤ a m)
    (n k : ℕ) (hn : n < 2^k) :
    ∑ i ∈ Finset.Ico 1 (n+1), a i ≤ ∑ i ∈ Finset.range (k+1), (2:ℝ)^i*a (2^i) := by
  calc
    _ ≤ ∑ i ∈ Finset.Ico 1 (2^k), a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) (fun i _ _ => ha i)
    _ ≤ ∑ i ∈ Finset.range k, (2:ℝ)^i*a (2^i) := by
      simpa only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using Finset.le_sum_condensed' hm k
    _ ≤ _ := by rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (ha _))
abbrev CondensationBoundsOriginalPartialSums := @theorem_3_27_upper

theorem theorem_3_27_lower (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hm : ∀ ⦃m n⦄, 0 < m → m ≤ n → a n ≤ a m)
    (n k : ℕ) (hn : 2^k < n) :
    ∑ i ∈ Finset.range (k+1), (2:ℝ)^i*a (2^i) ≤ 2*∑ i ∈ Finset.Ico 1 (n+1), a i := by
  have hb := Finset.sum_condensed_le (fun _ _ h hmn => hm (by omega) hmn) k
  have hs : ∑ i ∈ Finset.Ico 2 (2^k+1), a i ≤ ∑ i ∈ Finset.Ico 2 (n+1), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) (fun i _ _ => ha i)
  have hn1 : 1 ≤ 2^k := Nat.one_le_two_pow
  have he := Finset.sum_Ico_consecutive (f := a) (show 1 ≤ 2 by omega) (show 2 ≤ n+1 by omega)
  norm_num [Finset.sum_Ico_succ_top] at he
  simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hb
  linarith [ha 1]
abbrev CondensationBoundsCondensedPartialSums := @theorem_3_27_lower

theorem theorem_3_28 (p : ℝ) :
    definition_3_21_converges (fun n : ℕ => 1/((n:ℝ)+1)^p) ↔ 1 < p := by
  rw [helper_nonnegative_series_iff _ (fun n => by positivity)]
  rw [← Real.summable_one_div_nat_rpow]
  simpa only [Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1 (f := fun n : ℕ => 1/(n:ℝ)^p))
abbrev PSeriesConvergenceCriterion := @theorem_3_28

theorem helper_nat_log_nonnegative (n : ℕ) : 0 ≤ Real.log (n:ℝ) := by
  rcases n with _ | n
  · simp
  · apply Real.log_nonneg
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
abbrev NaturalLogarithmsOfNaturalNumbersAreNonnegative := @helper_nat_log_nonnegative

theorem helper_log_series_term_nonnegative (p : ℝ) (n : ℕ) :
    0 ≤ 1/((n:ℝ)*(Real.log (n:ℝ))^p) := by
  apply div_nonneg zero_le_one
  exact mul_nonneg (Nat.cast_nonneg n) (Real.rpow_nonneg (helper_nat_log_nonnegative n) p)
abbrev LogarithmicSeriesTermsAreNonnegative := @helper_log_series_term_nonnegative

theorem theorem_3_29_condensation (p : ℝ) (k : ℕ) (hk : 0 < k) :
    (2:ℝ)^k * (1 / (((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^p)) =
      (1/(Real.log 2)^p) * (1/(k:ℝ)^p) := by
  push_cast
  rw [Real.log_pow,Real.mul_rpow (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))]
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hp1 := Real.rpow_pos_of_pos hkpos p
  have hp2 := Real.rpow_pos_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) p
  field_simp
abbrev LogarithmicSeriesCondensationIdentity := @theorem_3_29_condensation

theorem helper_log_series_nonnegative_exponent (p : ℝ) (hp : 0 ≤ p) :
    (Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^p))) ↔ 1 < p := by
  have hmono : ∀ᶠ n : ℕ in atTop,
      1/(((n+1:ℕ):ℝ)*(Real.log ((n+1:ℕ):ℝ))^p) ≤ 1/((n:ℝ)*(Real.log (n:ℝ))^p) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (Real.rpow_pos_of_pos hlog p))
    apply mul_le_mul
    · exact_mod_cast Nat.le_succ n
    · exact Real.rpow_le_rpow hlog.le (Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)) hp
    · exact Real.rpow_nonneg hlog.le p
    · positivity
  rw [← summable_condensed_iff_of_eventually_nonneg
    (Eventually.of_forall (helper_log_series_term_nonnegative p)) hmono]
  have he : (fun k : ℕ => (2:ℝ)^k * (1/(((2^k:ℕ):ℝ)*(Real.log ((2^k:ℕ):ℝ))^p))) =ᶠ[atTop]
      (fun k : ℕ => (1/(Real.log 2)^p)*(1/(k:ℝ)^p)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact theorem_3_29_condensation p k hk
  rw [summable_congr_atTop he,summable_mul_left_iff (by positivity),Real.summable_one_div_nat_rpow]
abbrev LogarithmicSeriesCriterionForNonnegativeExponents := @helper_log_series_nonnegative_exponent

theorem helper_log_series_negative_exponent (p : ℝ) (hp : p < 0) :
    ¬ Summable (fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^p)) := by
  intro hs
  apply Real.not_summable_one_div_natCast
  apply hs.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have hnlarge : ∀ᶠ n : ℕ in atTop, Real.exp 1 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hnlarge] with n hn
  have hpos : (0:ℝ) < n := (Real.exp_pos 1).trans_le hn
  have hlog : 1 ≤ Real.log (n:ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hn
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (mul_pos hpos (Real.rpow_pos_of_pos (by linarith) p))
  nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hlog hp.le]
abbrev NegativeLogarithmicExponentsGiveDivergence := @helper_log_series_negative_exponent

theorem theorem_3_29 (p : ℝ) :
    definition_3_21_converges
      (fun n : ℕ => 1/(((n+2:ℕ):ℝ)*(Real.log ((n+2:ℕ):ℝ))^p)) ↔ 1 < p := by
  rw [helper_nonnegative_series_iff _ (fun n => helper_log_series_term_nonnegative p (n+2)),
    summable_nat_add_iff 2 (f := fun n : ℕ => 1/((n:ℝ)*(Real.log (n:ℝ))^p))]
  by_cases hp : 0 ≤ p
  · exact helper_log_series_nonnegative_exponent p hp
  · have hp' := lt_of_not_ge hp
    exact iff_of_false (helper_log_series_negative_exponent p hp') (by linarith)
abbrev LogarithmicPSeriesCriterion := @theorem_3_29

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
