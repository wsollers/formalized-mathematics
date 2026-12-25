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

end

end Tao.Analysis2.Chapter04
