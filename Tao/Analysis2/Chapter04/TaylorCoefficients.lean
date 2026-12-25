import Tao.Analysis2.Chapter04.HigherDerivatives
import Tao.Analysis2.Chapter04.TaylorAtCenter

/-! Corollary 4.2.12 (PDF 84). Uniqueness of the expansion at a fixed center. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

variable {a r s : ℝ} {c d : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem corollary_4_2_12 (h : Expansion E f a r c) (k : Expansion E f a s d) :
    ∀ n, c n = d n := by
  intro n
  have he := (corollary_4_2_10_coeff h n).symm.trans (corollary_4_2_10_coeff k n)
  exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n : (n.factorial:ℝ) ≠ 0) he

abbrev UniqueExpansionAtCenter := @corollary_4_2_12

end

end Tao.Analysis2.Chapter04
