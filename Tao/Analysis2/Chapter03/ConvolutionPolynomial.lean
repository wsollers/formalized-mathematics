import Tao.Analysis2.Chapter03.Convolution
import Tao.Analysis2.Chapter03.PolynomialCoefficients

/-! Finite linearity for the integral used in Lemma 3.8.13 and
Exercise 3.8.8, including the empty interval. -/

namespace Tao.Analysis2.Chapter03

variable {a b : ℝ}

theorem finiteSumIntegral (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (areas : ∀ k, ClosedIntervalArea (F k) a b (C k)) :
    ClosedIntervalArea (fun y => ∑ k ∈ s, F k y) a b (∑ k ∈ s, C k) := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at areas ⊢
    exact finiteSumArea ordered s F C areas
  · simp only [ClosedIntervalArea, if_neg ordered] at areas ⊢
    exact Finset.sum_eq_zero fun k _ => areas k

end Tao.Analysis2.Chapter03
