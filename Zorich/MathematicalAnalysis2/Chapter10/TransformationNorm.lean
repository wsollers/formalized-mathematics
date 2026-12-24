import Zorich.MathematicalAnalysis2.Chapter10.MultilinearTransformations
import Zorich.MathematicalAnalysis2.Chapter10.NormAxioms
import Mathlib.Data.ENNReal.Real

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set
open scoped ENNReal

variable {K : Type*} [NormedField K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  (A : multilinearTransformations K X Y)

-- PDF 68:50–69:14. No bound on A is assumed. The extended
-- nonnegative reals allow the supremum to be infinite.
def definition_10_2_3 : ℝ≥0∞ :=
  ⨆ (x : ∀ i, X i) (_ : ∀ i, x i ≠ 0), ENNReal.ofReal (‖A x‖ / ∏ i, ‖x i‖)

-- On the specified tuples the denominator is positive, so embedding
-- the quotient into the extended reals preserves its original value.
theorem normRatioValue (x : ∀ i, X i) (nonzero : ∀ i, x i ≠ 0) :
    (ENNReal.ofReal (‖A x‖ / ∏ i, ‖x i‖)).toReal = ‖A x‖ / ∏ i, ‖x i‖ := by
  have positive : 0 < ∏ i, ‖x i‖ :=
    Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
  exact ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) positive.le)

-- PDF 69:3–14. Check both parts of the supremum in (10.24)
-- against precisely the set of quotients specified in the text.
theorem formula_10_24 :
    IsLUB {r : ℝ≥0∞ | ∃ x : ∀ i, X i, (∀ i, x i ≠ 0) ∧
      ENNReal.ofReal (‖A x‖ / ∏ i, ‖x i‖) = r} (definition_10_2_3 A) := by
  constructor
  · rintro _ ⟨x, nonzero, rfl⟩
    exact le_iSup₂_of_le x nonzero le_rfl
  intro bound upper
  exact iSup₂_le fun x nonzero => upper ⟨x, nonzero, rfl⟩

abbrev MultilinearTransformationNorm := @definition_10_2_3
abbrev TransformationNormSupremum := @formula_10_24

end
end Zorich.MathematicalAnalysis2.Chapter10
