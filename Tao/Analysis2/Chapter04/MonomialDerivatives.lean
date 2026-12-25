import Tao.Analysis2.Chapter04.HigherDerivatives
import Tao.Analysis2.Chapter04.SmoothMonomials

/-! Exercise 4.2.1 (PDF 85). Repeatedly differentiate one monomial. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem exercise_4_2_1_beyond (a c : ℝ) (n k : ℕ) (h : n < k) :
    DerivativeOn univ (monomial a c n) k = fun _ => 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [(p082_l34 _ _ k).2.2.1]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|hl
    · rw [exercise_4_2_1 _ _ _ _ le_rfl,monomialStep]
      funext x
      simp [monomial]
    · rw [ih hl]
      funext x
      rw [derivWithin_univ]
      exact (hasDerivAt_const _ _).deriv

abbrev HigherMonomialDerivativesVanish := exercise_4_2_1_beyond

end

end Tao.Analysis2.Chapter04
