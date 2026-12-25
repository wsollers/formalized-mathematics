import Tao.Analysis2.Chapter04.IteratedDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exercise 4.2.1 (PDF 85). The derivative of a shifted monomial is
another such monomial. This includes degree zero, since the new
coefficient then vanishes. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

def monomial (a c : ℝ) (n : ℕ) (x : ℝ) := c * (x-a)^n

theorem monomialSlope (a c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (monomial a c n) (c*n*(x-a)^(n-1)) x := by
  apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const a).fun_pow n).const_mul c)
  ring

theorem monomialStep (a c : ℝ) (n : ℕ) :
    derivWithin (monomial a c n) univ = monomial a (c*n) (n-1) := by
  funext x
  rw [derivWithin_univ]
  exact (monomialSlope _ _ _ _).deriv

theorem exercise_4_2_1_smooth (a c : ℝ) (n : ℕ) :
    SmoothOn univ (monomial a c n) := by
  intro k
  induction k generalizing n c with
  | zero => exact (p082_l34 _ _ 0).2.1
  | succ k lowerOrder =>
    apply (p082_l34 _ _ k).2.2.2.mpr
    constructor
    · intro x _
      exact ⟨_, relativeSlopeOnLine (monomialSlope a c n x)⟩
    · rw [monomialStep]
      exact lowerOrder (c * n) (n - 1)

abbrev MonomialsSmooth := exercise_4_2_1_smooth

theorem exercise_4_2_1 (a c : ℝ) (n k : ℕ) (h : k ≤ n) :
    DerivativeOn univ (monomial a c n) k =
      monomial a (c * n.factorial / ((n-k).factorial:ℝ)) (n-k) := by
  induction k with
  | zero =>
    simp [derivativeOnZero, Nat.factorial_ne_zero]
  | succ k previous =>
    rw [derivativeOnSucc, previous (by omega), monomialStep]
    have remaining : n - k = n - (k + 1) + 1 := by omega
    have factorial : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      rw [remaining, Nat.factorial_succ, Nat.cast_mul]
    rw [factorial, show n - k - 1 = n - (k + 1) by omega]
    -- The factor introduced by differentiation cancels one factorial step.
    have positive : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < n - k by omega)
    congr 1
    field_simp

abbrev MonomialDerivativeByFactorials := exercise_4_2_1

theorem monomialAtCenter (a c : ℝ) (n : ℕ) :
    DerivativeOn univ (monomial a c n) n a = n.factorial*c := by
  rw [exercise_4_2_1 _ _ _ _ le_rfl]
  simp [monomial,mul_comm]

end

end Tao.Analysis2.Chapter04
