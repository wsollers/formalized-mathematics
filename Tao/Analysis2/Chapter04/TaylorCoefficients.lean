import Tao.Analysis2.Chapter04.HigherDerivatives
import Tao.Analysis2.Chapter04.TaylorAtCenter

/-! Corollaries 4.2.10 and 4.2.12 and Exercise 4.2.4 (PDF 83–85).
At the center the constant term of the differentiated series is
exactly the contribution of the kth monomial. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

variable {a r s : ℝ} {c d : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

def p084_l06 (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :=
  DerivativeOn E f n a / (n.factorial:ℝ)

abbrev TaylorCoefficients := p084_l06

theorem Expansion.taylor (h : Expansion E f a r c) : TaylorCoefficients E f a = c := by
  funext k
  rw [TaylorCoefficients,p084_l06,corollary_4_2_10_coeff h]
  have hp : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  field_simp

theorem corollary_4_2_10 (h : Expansion E f a r c) :
    Expansion E f a r (TaylorCoefficients E f a) := by
  rwa [h.taylor]

abbrev TaylorFormula := @corollary_4_2_10
abbrev exercise_4_2_4 := @corollary_4_2_10
abbrev VerifyTaylorFormula := @exercise_4_2_4

theorem corollary_4_2_12 (h : Expansion E f a r c) (k : Expansion E f a s d) :
    ∀ n, c n = d n := by
  intro n
  have he := (corollary_4_2_10_coeff h n).symm.trans (corollary_4_2_10_coeff k n)
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℝ) ≠ 0) he

abbrev UniqueExpansionAtCenter := @corollary_4_2_12

end

end Tao.Analysis2.Chapter04
