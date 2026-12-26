import Mathlib.Analysis.Normed.Lp.lpSpace

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

/-- Exercise A.1.9, p. 236, lines 43–46. Index i records Lebl's
term numbered i + 1. At exponent two the norm power in the general
sequence space is exactly the square of the real term. -/
theorem p236_l43 (x : ℕ → ℝ) : Memℓp x 2 ↔ Summable (fun i => x i ^ 2) := by
  have exponent : (2 : ENNReal).toReal = 2 := by simp
  have positive : 0 < (2 : ENNReal).toReal := by
    rw [exponent]
    exact zero_lt_two
  rw [memℓp_gen_iff positive]
  simp only [exponent, Real.rpow_two, Real.norm_eq_abs, sq_abs]
abbrev SquareSumCondition := @p236_l43 -- 236:43-46

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
