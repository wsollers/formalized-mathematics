import Tao.Analysis2.Chapter04.OrderedPowerSeries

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

end

end Tao.Analysis2.Chapter04
