import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Definition 4.2.4 (PDF 82). Every derivative is relative to the
same domain E. The order-zero function is f itself. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

def definition_4_2_4_derivative (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  (fun u : ℝ → ℝ => derivWithin u E)^[k] f

abbrev DerivativeOn := definition_4_2_4_derivative

theorem derivativeOnZero (E : Set ℝ) (f : ℝ → ℝ) : DerivativeOn E f 0 = f := rfl

theorem derivativeOnOne (E : Set ℝ) (f : ℝ → ℝ) :
    DerivativeOn E f 1 = derivWithin f E := rfl

theorem derivativeOnSucc (E : Set ℝ) (f : ℝ → ℝ) (k : ℕ) :
    DerivativeOn E f (k+1) = derivWithin (DerivativeOn E f k) E :=
  Function.iterate_succ_apply' _ k _

end

end Tao.Analysis2.Chapter04
