import Tao.Analysis2.Chapter04.RepeatedExpansion
import Tao.Analysis2.Chapter04.MonomialDerivatives

/-! Corollary 4.2.10 (PDF 83), coefficient identity in Exercise 4.2.4
(PDF 85). At the center, the constant term in the differentiated
expansion is precisely the contribution of the kth monomial. -/

namespace Tao.Analysis2.Chapter04

open Filter

variable {a r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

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

end Tao.Analysis2.Chapter04
