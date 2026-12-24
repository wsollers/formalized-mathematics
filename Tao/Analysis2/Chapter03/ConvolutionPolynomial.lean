import Tao.Analysis2.Chapter03.Convolution
import Tao.Analysis2.Chapter03.PolynomialCoefficients

/-! The finite sum integral for the earlier representation of moments in
Exercise 3.8.8. The proof of Lemma 3.8.13 is in PolynomialCoefficients. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Tao.Analysis1.Chapter11

variable {a b : ℝ}

theorem finiteSumIntegral (s : Finset ℕ) (F : ℕ → ℝ → ℝ) (C : ℕ → ℝ)
    (h : ∀ k, RI (Icc a b) (F k) (C k)) :
    RI (Icc a b) (fun y => ∑ k ∈ s, F k y) (∑ k ∈ s, C k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Has.zero (positiveId _) boxCC (fun _ _ => Finset.sum_empty)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end
end Tao.Analysis2.Chapter03
