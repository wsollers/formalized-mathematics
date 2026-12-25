import Tao.Analysis2.Chapter04.SmoothMonomials

/-! Exercise 4.2.1 (PDF 85). Repeatedly differentiate one monomial. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem exercise_4_2_1_beyond (a c : ℝ) (n k : ℕ) (h : n < k) :
    DerivativeOn univ (monomial a c n) k = fun _ => 0 := by
  -- At order n the monomial is constant, so its next derivative vanishes.
  have firstZero : DerivativeOn univ (monomial a c n) (n+1) = fun _ => 0 := by
    rw [derivativeOnSucc, exercise_4_2_1 _ _ _ _ le_rfl, monomialStep]
    funext x
    simp [monomial]
  -- All subsequent derivatives differentiate the zero function.
  induction k, h using Nat.le_induction with
  | base => exact firstZero
  | succ k _ previous =>
    rw [derivativeOnSucc, previous]
    funext x
    rw [derivWithin_univ]
    exact (hasDerivAt_const _ _).deriv

abbrev HigherMonomialDerivativesVanish := exercise_4_2_1_beyond

end

end Tao.Analysis2.Chapter04
