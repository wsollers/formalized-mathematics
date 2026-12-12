import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.IteratedLogarithms
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Factorial.BigOperators
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
noncomputable def definition_3_30 : ℝ := ∑' n : ℕ, 1/(n.factorial:ℝ)
noncomputable abbrev EulerNumberAsFactorialSeries := @definition_3_30

theorem helper_factorial_hasSum : HasSum (fun n : ℕ => 1/(n.factorial:ℝ)) (Real.exp 1) := by
  simpa [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
abbrev FactorialSeriesEqualsExponentialAtOne := @helper_factorial_hasSum

theorem definition_3_30_eq_exp : definition_3_30 = Real.exp 1 := helper_factorial_hasSum.tsum_eq
abbrev EulerNumberEqualsExponentialAtOne := @definition_3_30_eq_exp

theorem factorial_series_bound :
    definition_3_21 (fun n : ℕ => 1/(n.factorial:ℝ)) definition_3_30 ∧
    definition_3_30 < 3 ∧ (∀ n : ℕ, ∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ) < 3) := by
  rw [definition_3_30_eq_exp]
  refine ⟨(helper_series_limit_iff _ _).mpr helper_factorial_hasSum.tendsto_sum_nat,
    Real.exp_one_lt_three,fun n => ?_⟩
  have h : (∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ)) ≤ Real.exp 1 := by
    simpa using Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) (n+1)
  exact h.trans_lt Real.exp_one_lt_three
abbrev FactorialSeriesConvergesAndIsLessThanThree := @factorial_series_bound

theorem helper_factorial_majorant_small_indices :
    (∑ k ∈ Finset.range 2, 1/(k.factorial:ℝ)) = 1 + ∑ k ∈ Finset.range 1, (1/2:ℝ)^k ∧
    (∑ k ∈ Finset.range 3, 1/(k.factorial:ℝ)) = 1 + ∑ k ∈ Finset.range 2, (1/2:ℝ)^k := by
  norm_num [Finset.sum_range_succ,Nat.factorial]
abbrev FactorialStrictMajorantSmallIndexCounterexamples := @helper_factorial_majorant_small_indices

theorem helper_factorial_ge_power_two (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.factorial_succ]
    have hf := Nat.factorial_pos (n+1)
    nlinarith
abbrev FactorialDominatesShiftedPowersOfTwo := @helper_factorial_ge_power_two

theorem factorial_series_bound_majorant (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ)) ≤ 1 + ∑ k ∈ Finset.range n, (1/2:ℝ)^k := by
  rw [Finset.sum_range_succ']
  norm_num only [Nat.factorial_zero,Nat.cast_one,div_one]
  rw [add_comm]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro k hk
  have h : (2:ℝ)^k ≤ ((k+1).factorial:ℝ) := by exact_mod_cast helper_factorial_ge_power_two k
  simpa only [div_pow,one_pow] using one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^k) h
abbrev CorrectedNonStrictFactorialGeometricMajorant := @factorial_series_bound_majorant

theorem factorial_series_bound_majorant_strict (n : ℕ) (hn : 3 ≤ n) :
    (∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ)) < 1 + ∑ k ∈ Finset.range n, (1/2:ℝ)^k := by
  rw [Finset.sum_range_succ']
  norm_num only [Nat.factorial_zero,Nat.cast_one,div_one]
  rw [add_comm]
  apply add_lt_add_of_le_of_lt le_rfl
  apply Finset.sum_lt_sum
  · intro k hk
    have h : (2:ℝ)^k ≤ ((k+1).factorial:ℝ) := by exact_mod_cast helper_factorial_ge_power_two k
    simpa only [div_pow,one_pow] using one_div_le_one_div_of_le (by positivity : (0:ℝ)<2^k) h
  · refine ⟨2,Finset.mem_range.mpr (by omega),?_⟩
    norm_num [Nat.factorial]
abbrev StrictFactorialGeometricMajorantFromThirdIndex := @factorial_series_bound_majorant_strict

theorem theorem_3_31 :
    definition_3_1 (fun n : ℕ => (1+1/((n:ℝ)+1))^(n+1)) definition_3_30 := by
  rw [definition_3_30_eq_exp]
  apply (helper_limit_iff _ _).mpr
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
    (Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1)
abbrev EulerLimitOfOnePlusReciprocalPowers := @theorem_3_31

theorem helper_euler_binomial_term (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (n.choose k:ℝ)/(n:ℝ)^k = (1/(k.factorial:ℝ)) *
      ∏ i ∈ Finset.range k, (1-(i:ℝ)/(n:ℝ)) := by
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hfact : (k.factorial:ℝ) ≠ 0 := by positivity
  have hp : (∏ i ∈ Finset.range k, ((n:ℝ)-(i:ℝ))) = (n.descFactorial k:ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
  have he (i : ℕ) : 1-(i:ℝ)/(n:ℝ) = ((n:ℝ)-(i:ℝ))/(n:ℝ) := by field_simp
  simp_rw [he]
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_range,hp,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  field_simp
abbrev EulerBinomialCoefficientProductIdentity := @helper_euler_binomial_term

theorem theorem_3_31_binomial (n : ℕ) (hn : 0 < n) :
    (1+1/(n:ℝ))^n = ∑ k ∈ Finset.range (n+1), (1/(k.factorial:ℝ)) *
      ∏ i ∈ Finset.range k, (1-(i:ℝ)/(n:ℝ)) := by
  rw [add_comm 1 (1/(n:ℝ)),add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← helper_euler_binomial_term n k hn (by have := Finset.mem_range.mp hk; omega)]
  simp [div_eq_mul_inv,mul_comm]
abbrev EulerFiniteBinomialProductExpansion := @theorem_3_31_binomial

theorem theorem_3_31_partial_upper (n : ℕ) (hn : 0 < n) :
    (1+1/(n:ℝ))^n ≤ ∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ) := by
  rw [add_comm 1 (1/(n:ℝ)),add_pow]
  apply Finset.sum_le_sum
  intro k hk
  simp only [one_pow,mul_one,div_pow]
  have h := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hR : (k.factorial:ℝ)*(n.choose k:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast h
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hf : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  apply (le_div_iff₀ hf).mpr
  calc
    _ = ((k.factorial:ℝ)*(n.choose k:ℝ))/(n:ℝ)^k := by ring
    _ ≤ 1 := (div_le_one (pow_pos hnR k)).mpr hR
abbrev EulerPowersBoundedByFactorialPartialSums := @theorem_3_31_partial_upper

theorem theorem_3_31_truncation (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    ∑ k ∈ Finset.range (m+1), (1/(k.factorial:ℝ)) *
      ∏ i ∈ Finset.range k, (1-(i:ℝ)/(n:ℝ)) ≤ (1+1/(n:ℝ))^n := by
  rw [theorem_3_31_binomial n hn]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro k hk _
  rw [← helper_euler_binomial_term n k hn (by have := Finset.mem_range.mp hk; omega)]
  positivity
abbrev EulerPowersDominateFiniteBinomialTruncations := @theorem_3_31_truncation

theorem theorem_3_31_truncation_limit (m : ℕ) :
    definition_3_1 (fun n : ℕ => ∑ k ∈ Finset.range (m+1), (1/(k.factorial:ℝ)) *
      ∏ i ∈ Finset.range k, (1-(i:ℝ)/((n:ℝ)+1)))
      (∑ k ∈ Finset.range (m+1), 1/(k.factorial:ℝ)) := by
  apply (helper_limit_iff _ _).mpr
  apply tendsto_finsetSum
  intro k hk
  have hprod : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range k, (1-(i:ℝ)/((n:ℝ)+1))) atTop (𝓝 1) := by
    convert tendsto_finsetProd (Finset.range k) (fun i hi =>
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (i:ℝ)) atTop (𝓝 (i:ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat)) using 1 <;> simp [div_eq_mul_inv]
  simpa only [mul_one] using tendsto_const_nhds.mul hprod
abbrev FixedBinomialTruncationsTendToFactorialPartialSums := @theorem_3_31_truncation_limit

theorem theorem_3_31_upper_lower_limits :
    definition_3_16_upper (fun n : ℕ => (1+1/((n:ℝ)+1))^(n+1)) ≤ (definition_3_30:EReal) ∧
    (definition_3_30:EReal) ≤ definition_3_16_lower (fun n : ℕ => (1+1/((n:ℝ)+1))^(n+1)) := by
  have h := (examples_3_18c _ _).mp theorem_3_31
  exact ⟨h.1.le,h.2.ge⟩
abbrev EulerUpperAndLowerLimitsMeetAtFactorialSeries := @theorem_3_31_upper_lower_limits

theorem factorial_series_remainder (n : ℕ) (hn : 0 < n) :
    0 < definition_3_30 - ∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ) ∧
    definition_3_30 - ∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ) < 1/((n.factorial:ℝ)*(n:ℝ)) := by
  rw [definition_3_30_eq_exp]
  have hlo : (∑ k ∈ Finset.range (n+2), 1/(k.factorial:ℝ)) ≤ Real.exp 1 := by
    simpa using Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) (n+2)
  rw [Finset.sum_range_succ] at hlo
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hfnext : (0:ℝ) < 1/((n+1).factorial:ℝ) := by positivity
  refine ⟨by linarith,?_⟩
  have hhi := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) ≤ 1)
    (show 0<n+2 by omega)
  simp only [one_pow,one_mul] at hhi
  rw [Finset.sum_range_succ] at hhi
  have hb : 1/((n+1).factorial:ℝ) + (((n+2:ℕ):ℝ)+1)/(((n+2).factorial:ℝ)*((n+2:ℕ):ℝ)) <
      1/((n.factorial:ℝ)*(n:ℝ)) := by
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    apply (lt_div_iff₀ (mul_pos hf hnR)).mpr
    field_simp
    nlinarith
  linarith
abbrev EulerFactorialRemainderBounds := @factorial_series_remainder

theorem factorial_series_remainder_decimal :
    0 < definition_3_30 - ∑ k ∈ Finset.range 11, 1/(k.factorial:ℝ) ∧
    definition_3_30 - ∑ k ∈ Finset.range 11, 1/(k.factorial:ℝ) < (1:ℝ)/10^7 := by
  obtain ⟨hp,hb⟩ := factorial_series_remainder 10 (by norm_num)
  refine ⟨hp,hb.trans ?_⟩
  norm_num [Nat.factorial]
abbrev TenthFactorialTruncationErrorBelowTenMillionth := @factorial_series_remainder_decimal

theorem helper_factorial_scaled_sum_integer (n : ℕ) :
    ∃ z : ℤ, (z:ℝ) = (n.factorial:ℝ)*(∑ k ∈ Finset.range (n+1), 1/(k.factorial:ℝ)) := by
  refine ⟨(∑ k ∈ Finset.range (n+1), n.factorial/k.factorial : ℕ),?_⟩
  rw [Int.cast_natCast,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by have := Finset.mem_range.mp hk; omega))
    (by positivity : (k.factorial:ℝ) ≠ 0)]
  ring
abbrev FactorialScaledPartialSumsAreIntegers := @helper_factorial_scaled_sum_integer

theorem helper_factorial_scaled_rational_integer (q : ℚ) :
    ∃ z : ℤ, (z:ℝ) = (q.den.factorial:ℝ)*(q:ℝ) := by
  refine ⟨q.num * (q.den.factorial/q.den : ℕ),?_⟩
  rw [Int.cast_mul,Int.cast_natCast,Rat.cast_def,
    Nat.cast_div (Nat.dvd_factorial q.den_pos le_rfl) (by exact_mod_cast q.den_ne_zero : (q.den:ℝ) ≠ 0)]
  ring
abbrev DenominatorFactorialClearsRationalDenominators := @helper_factorial_scaled_rational_integer

theorem theorem_3_32 : Irrational definition_3_30 := by
  rintro ⟨q,hq⟩
  obtain ⟨z₁,hz₁⟩ := helper_factorial_scaled_rational_integer q
  obtain ⟨z₂,hz₂⟩ := helper_factorial_scaled_sum_integer q.den
  obtain ⟨hp,hb⟩ := factorial_series_remainder q.den q.den_pos
  have hf : (0:ℝ) < q.den.factorial := by exact_mod_cast Nat.factorial_pos q.den
  have hn : (1:ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have he : ((z₁-z₂:ℤ):ℝ) = (q.den.factorial:ℝ)*
      (definition_3_30 - ∑ k ∈ Finset.range (q.den+1), 1/(k.factorial:ℝ)) := by
    rw [Int.cast_sub,hz₁,hz₂,hq]
    ring
  have hzpos : 0 < z₁-z₂ := by
    have hreal : (0:ℝ) < (z₁-z₂:ℤ) := by rw [he]; exact mul_pos hf hp
    exact_mod_cast hreal
  have hzlt : ((z₁-z₂:ℤ):ℝ) < 1 := by
    rw [he]
    calc
      _ < (q.den.factorial:ℝ)*(1/((q.den.factorial:ℝ)*(q.den:ℝ))) := mul_lt_mul_of_pos_left hb hf
      _ = 1/(q.den:ℝ) := by field_simp
      _ ≤ 1 := (div_le_one (by linarith : (0:ℝ)<q.den)).mpr hn
  have hzlt' : z₁-z₂ < 1 := by exact_mod_cast hzlt
  omega
abbrev EulerNumberIsIrrational := @theorem_3_32

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
