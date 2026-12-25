import Tao.Analysis2.Chapter04.WeightedPowerRatios

/-! Definition 4.5.1 (PDF 92). The exponential is the sum of the
ordered power series with coefficient 1/n! and center zero. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def reciprocalFactorial (n : ℕ) : ℝ := 1 / n.factorial

def definition_4_5_1 := PowerSeriesSum 0 reciprocalFactorial

abbrev seriesExp := definition_4_5_1

def expTerms (x : ℝ) (n : ℕ) := x^n / (n.factorial : ℝ)

theorem expTermsEq (x : ℝ) : terms 0 reciprocalFactorial x = expTerms x := by
  funext n
  simp [terms, PowerTerm, definition_4_1_1, reciprocalFactorial, expTerms, div_eq_mul_inv, mul_comm]

/-- Any limit of the displayed partial sums equals the defined value.
Theorem 4.5.2(a) establishes convergence for every real x. -/
theorem seriesExpOfOrderedSum {x L : ℝ} (limit : NumericalSeriesSumsTo (expTerms x) L) :
    seriesExp x = L := by
  rw [← expTermsEq] at limit
  exact sumOfConvergentTerms limit

open Filter Topology

/-- Exercise 4.5.1 (PDF 94). At nonzero x the ratio of consecutive
absolute terms is |x|/(n+1). The case x = 0 needs no ratio test. -/
theorem exercise_4_5_1_ratio {x : ℝ} (hx : x ≠ 0) :
    Tendsto (absoluteRatios (expTerms x)) atTop (𝓝 0) := by
  have ratio (n : ℕ) : absoluteRatios (expTerms x) n = |x| * (1 / ((n:ℝ)+1)) := by
    have positive : 0 < |x| := abs_pos.mpr hx
    have factorialPositive : 0 < (n.factorial:ℝ) := by positivity
    simp only [absoluteRatios, expTerms, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, abs_div, abs_pow, abs_mul, abs_of_pos factorialPositive,
      abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
    rw [pow_succ]
    field_simp
  have limit := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |x|
  rw [mul_zero] at limit
  exact limit.congr fun n => (ratio n).symm

abbrev ExponentialTermRatio := @exercise_4_5_1_ratio

end

end Tao.Analysis2.Chapter04
