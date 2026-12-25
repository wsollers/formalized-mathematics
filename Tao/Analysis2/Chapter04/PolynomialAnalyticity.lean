import Tao.Analysis2.Chapter04.TaylorAtCenter
import Tao.Analysis2.Chapter04.PolynomialExpansions

/-! Exercise 4.2.5 (PDF 85). Compare the translated expansion and Taylor
coefficients after establishing analyticity. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem exercise_4_2_5_taylor (a b : ℝ) (n : ℕ) :
    TaylorCoefficients univ (fun x => (x-a)^n) b = truncated n (translated a b n) ∧
    ∀ m ≤ n, translated a b n m =
      DerivativeOn univ (monomial a 1 n) m b / (m.factorial:ℝ) := by
  constructor
  · -- Exercise 4.2.6 first gives an actual expansion, including its zero tail.
    have expansion := translatedExpansion a b n zero_lt_one
    exact expansion.taylor
  · -- Compute the same coefficients directly from Exercise 4.2.1.
    intro m degree
    rw [exercise_4_2_1 a 1 n m degree]
    unfold monomial translated
    ring

abbrev BinomialCoefficientsAgreeWithTaylor := exercise_4_2_5_taylor

end

end Tao.Analysis2.Chapter04
