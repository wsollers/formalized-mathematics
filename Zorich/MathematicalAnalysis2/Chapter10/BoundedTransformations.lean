import Zorich.MathematicalAnalysis2.Chapter10.LeastTransformationBound

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [NormedField K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (A : multilinearTransformations K X Y)

-- PDF 70:3–8. A single real constant must work for every tuple.
def definition_10_2_4 : Prop := ∃ M : ℝ, formula_10_29 A M

-- The definition permits arbitrary real constants. Replacing one
-- witness by its absolute value always gives a nonnegative witness,
-- even if some factor space consists entirely of the zero vector.
theorem bounded_iff_nonnegative_bound :
    definition_10_2_4 A ↔ ∃ M : ℝ, 0 ≤ M ∧ formula_10_29 A M := by
  constructor
  · rintro ⟨M, bound⟩
    refine ⟨|M|, abs_nonneg _, fun x => ?_⟩
    have nonnegative : 0 ≤ ∏ i, ‖x i‖ :=
      Finset.prod_nonneg fun i _ => norm_nonneg _
    exact (bound x).trans (mul_le_mul_of_nonneg_right (le_abs_self _) nonnegative)
  rintro ⟨M, _, bound⟩
  exact ⟨M, bound⟩

abbrev BoundedMultilinearTransformation := @definition_10_2_4

end Zorich.MathematicalAnalysis2.Chapter10
