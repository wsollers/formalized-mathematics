import Tao.Analysis2.Chapter04.HigherDerivatives
import Tao.Analysis2.Chapter04.SmoothMonomials

/-! Exercise 4.2.1 (PDF 85). Repeatedly differentiate one monomial. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem exercise_4_2_1 (a c : ℝ) (n k : ℕ) (h : k ≤ n) :
    DerivativeOn univ (monomial a c n) k =
      monomial a (c * n.factorial / ((n-k).factorial:ℝ)) (n-k) := by
  induction k with
  | zero =>
    simp [DerivativeOn,definition_4_2_4_derivative,Nat.factorial_ne_zero]
  | succ k ih =>
    rw [(p082_l34 _ _ k).2.2.1,ih (by omega),monomialStep]
    have he : n-k = n-(k+1)+1 := by omega
    have hfac : ((n-k).factorial:ℝ) = (n-k : ℕ) * ((n-(k+1)).factorial:ℝ) := by
      rw [he,Nat.factorial_succ,Nat.cast_mul]
    rw [hfac,show n-k-1 = n-(k+1) by omega]
    have hp : (0:ℝ) < ((n-k:ℕ):ℝ) := by exact_mod_cast (show 0 < n-k by omega)
    congr 1
    field_simp

abbrev MonomialDerivativeByFactorials := exercise_4_2_1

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

theorem monomialAtCenter (a c : ℝ) (n : ℕ) :
    DerivativeOn univ (monomial a c n) n a = n.factorial*c := by
  rw [exercise_4_2_1 _ _ _ _ le_rfl]
  simp [monomial,mul_comm]

end

end Tao.Analysis2.Chapter04
