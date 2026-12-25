import Tao.Analysis2.Chapter04.DerivativeOnSmallerIntervals
import Tao.Analysis2.Chapter04.WeightedPowerRatios
import Tao.Analysis2.Chapter04.RecenteringSeries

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

open Chapter03 Set
open scoped ENNReal

theorem exponentialAbsolute (x : ℝ) : AbsolutelyConvergentNumericalSeries (expTerms x) := by
  by_cases zero : x = 0
  · subst x
    rw [← expTermsEq]
    exact (p079_l25 _ _).2
  have nonzero (n : ℕ) : expTerms x n ≠ 0 := div_ne_zero (pow_ne_zero n zero) (by positivity)
  exact ratioTestConvergence nonzero (exercise_4_5_1_ratio zero) zero_lt_one

theorem exponentialSum (x : ℝ) : NumericalSeriesSumsTo (expTerms x) (seriesExp x) := by
  obtain ⟨L, limit⟩ := numericalConvergenceOfAbsolute (exponentialAbsolute x)
  rw [seriesExpOfOrderedSum limit]
  exact limit

theorem exponentialRadius : Radius reciprocalFactorial = ∞ := by
  apply p081_l15 0
  · intro x _
    rw [expTermsEq]
    exact ⟨_, exponentialSum x⟩
  · exact fun _ h => (not_top_lt h).elim

theorem exponentialInside (x : ℝ) : x ∈ convergenceInterval 0 reciprocalFactorial := by
  change ENNReal.ofReal |x-0| < Radius reciprocalFactorial
  rw [exponentialRadius]
  exact ENNReal.ofReal_lt_top

/-- Theorem 4.5.2(a) (PDF 92). Recenter a sufficiently large expansion
about zero at each desired point to obtain real analyticity. -/
theorem theorem_4_5_2_a :
    (∀ x, AbsolutelyConvergentNumericalSeries (expTerms x) ∧
      NumericalSeriesSumsTo (expTerms x) (seriesExp x)) ∧
    Radius reciprocalFactorial = ∞ ∧ RealAnalyticOn univ seriesExp := by
  refine ⟨fun x => ⟨exponentialAbsolute x, exponentialSum x⟩, exponentialRadius, isOpen_univ, ?_⟩
  intro x _
  have expansion : Expansion univ seriesExp 0 (|x|+1) reciprocalFactorial :=
    expansionOfSums (by positivity) (subset_univ _) (fun y _ => p080_l49 (exponentialInside y))
  exact exercise_4_2_8_f expansion (memCentered.mpr (by simp))

abbrev ExponentialEntireRealAnalytic := theorem_4_5_2_a

/-- Theorem 4.5.2(b) (PDF 92). The coefficient of degree n in
the differentiated series is (n+1)/(n+1)! = 1/n!. -/
theorem theorem_4_5_2_b (x : ℝ) : HasDerivAt seriesExp (seriesExp x) x := by
  have coefficients : derivativeCoefficients reciprocalFactorial = reciprocalFactorial := by
    funext n
    simp only [derivativeCoefficients, reciprocalFactorial, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  have derivative := theorem_4_1_6_d (exponentialInside x)
  rw [coefficients] at derivative
  exact derivative

abbrev ExponentialDerivative := theorem_4_5_2_b

theorem exponentialDifferentiable : Differentiable ℝ seriesExp ∧ deriv seriesExp = seriesExp := by
  refine ⟨fun x => (theorem_4_5_2_b x).differentiableAt, ?_⟩
  funext x
  exact (theorem_4_5_2_b x).deriv

end

end Tao.Analysis2.Chapter04
