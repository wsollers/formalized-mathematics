import Tao.Analysis2.Chapter04.TaylorCoefficients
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
  refine ⟨(translatedExpansion a b n zero_lt_one).taylor,fun m hm => ?_⟩
  rw [exercise_4_2_1 a 1 n m hm]
  unfold monomial translated
  ring

abbrev BinomialCoefficientsAgreeWithTaylor := exercise_4_2_5_taylor

end

end Tao.Analysis2.Chapter04
