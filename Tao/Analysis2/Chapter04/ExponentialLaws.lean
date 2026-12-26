import Tao.Analysis2.Chapter04.ExponentialAddition
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exercise 4.5.1 (PDF 94). Assemble the six parts of Theorem 4.5.2
before identifying the sum function with the library exponential. -/

namespace Tao.Analysis2.Chapter04

open Chapter03 Set
open scoped ENNReal

theorem exercise_4_5_1 :
    ((∀ x, AbsolutelyConvergentNumericalSeries (expTerms x) ∧
      NumericalSeriesSumsTo (expTerms x) (seriesExp x)) ∧
      Radius reciprocalFactorial = ∞ ∧ RealAnalyticOn univ seriesExp) ∧
    (∀ x, HasDerivAt seriesExp (seriesExp x) x) ∧
    (Continuous seriesExp ∧ ∀ a b : ℝ, a ≤ b →
      RiemannArea seriesExp a b (seriesExp b - seriesExp a)) ∧
    (∀ x y, seriesExp (x+y) = seriesExp x * seriesExp y) ∧
    (seriesExp 0 = 1 ∧ ∀ x, 0 < seriesExp x ∧ seriesExp (-x) = 1 / seriesExp x) ∧
    (∀ x y, seriesExp x < seriesExp y ↔ x < y) :=
  ⟨theorem_4_5_2_a, theorem_4_5_2_b, theorem_4_5_2_c,
    theorem_4_5_2_d, theorem_4_5_2_e, theorem_4_5_2_f⟩

abbrev VerifyExponentialLaws := exercise_4_5_1

/-- Both functions are limits of the same ordered partial sums. -/
theorem seriesExpBridge : seriesExp = Real.exp := by
  funext x
  rw [Real.exp_eq_exp_ℝ]
  exact tendsto_nhds_unique (exponentialSum x)
    (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

end Tao.Analysis2.Chapter04
