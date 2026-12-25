import Tao.Analysis2.Chapter04.RepeatedExpansion
import Tao.Analysis2.Chapter04.MonomialDerivatives

/-! Corollary 4.2.10 (PDF 83), coefficient identity in Exercise 4.2.4
(PDF 85). At the center, the constant term in the differentiated
expansion is precisely the contribution of the kth monomial. -/

namespace Tao.Analysis2.Chapter04

open Filter

variable {a r s : ℝ} {c d : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem Expansion.atCenter (h : Expansion E f a r c) : f a = c 0 := by
  have inside : a ∈ centered a r := memCentered.mpr (by simpa using h.1)
  exact tendsto_nhds_unique (h.2.2.2 a inside) (p079_l25 a c).1

theorem corollary_4_2_10_coeff (h : Expansion E f a r c) (k : ℕ) :
    DerivativeOn E f k a = k.factorial * c k := by
  have constantTerm := (h.iterate k).atCenter
  rw [derivativeCoefficientFormula] at constantTerm
  calc
    _ = derivedCoefficient c k 0 := constantTerm
    _ = DerivativeOn Set.univ (monomial a (c k) k) k a := by
      rw [exercise_4_2_1 _ _ _ _ le_rfl]
      simp [derivedCoefficient, monomial]
    _ = _ := monomialAtCenter a (c k) k

abbrev DerivativesDetermineCoefficients := @corollary_4_2_10_coeff
abbrev exercise_4_2_4_coeff := @corollary_4_2_10_coeff
abbrev VerifyTaylorCoefficients := @exercise_4_2_4_coeff

noncomputable section

/- Taylor’s formula (PDF 83–84). Divide by k! at each order, including
order zero. Substitution leaves both the domain and the radius unchanged. -/
def p084_l06 (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ) (n : ℕ) :=
  DerivativeOn E f n a / (n.factorial:ℝ)

abbrev TaylorCoefficients := p084_l06

theorem Expansion.taylor (h : Expansion E f a r c) : TaylorCoefficients E f a = c := by
  funext k
  have positive : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [TaylorCoefficients, p084_l06, corollary_4_2_10_coeff h, div_eq_iff positive.ne']
  exact mul_comm _ _

theorem corollary_4_2_10 (h : Expansion E f a r c) :
    Expansion E f a r (TaylorCoefficients E f a) := by
  rw [h.taylor]
  exact h

abbrev TaylorFormula := @corollary_4_2_10
abbrev exercise_4_2_4 := @corollary_4_2_10
abbrev VerifyTaylorFormula := @exercise_4_2_4

/-- Corollary 4.2.12 (PDF 84). The center is common, but the
two radii can differ. Identify both products with the same derivative. -/
theorem corollary_4_2_12
    (first : Expansion E f a r c) (second : Expansion E f a s d) :
    ∀ n, c n = d n := by
  intro n
  have equalProducts : n.factorial * c n = n.factorial * d n := calc
    _ = DerivativeOn E f n a := (corollary_4_2_10_coeff first n).symm
    _ = _ := corollary_4_2_10_coeff second n
  have nonzero : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact mul_left_cancel₀ nonzero equalProducts

abbrev UniqueExpansionAtCenter := @corollary_4_2_12

end

end Tao.Analysis2.Chapter04
