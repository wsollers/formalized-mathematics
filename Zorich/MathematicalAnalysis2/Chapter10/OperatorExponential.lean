import Zorich.MathematicalAnalysis2.Chapter10.OperatorGeometricSeries
import Mathlib.Analysis.SpecificLimits.Normed

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]

-- PDF 85:32–43. Powers denote repeated composition, with the
-- identity in degree zero.
def exponentialTerm (A : X →L[K] X) (n : ℕ) : X →L[K] X :=
  (n.factorial : K)⁻¹ • (A ^ n)

def formula_10_37 [CompleteSpace X] (A : X →L[K] X) : X →L[K] X :=
  ∑' n : ℕ, exponentialTerm A n

-- PDF 85:44–50. Bound the series term by term by the numerical
-- exponential series at the norm of A.
theorem exponentialTermBound (A : X →L[K] X) (n : ℕ) :
    ‖exponentialTerm A n‖ ≤ ‖A‖ ^ n / n.factorial := by
  rw [exponentialTerm, norm_smul, norm_inv, RCLike.norm_natCast, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (operatorPowerBound A le_rfl n) (by positivity)

theorem example_10_3_7 [CompleteSpace X] (A : X →L[K] X) :
    Summable (fun n => ‖exponentialTerm A n‖) ∧
      HasSum (exponentialTerm A) (formula_10_37 A) := by
  letI := completeOperatorSpace K X
  have absolute : Summable (fun n => ‖exponentialTerm A n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (exponentialTermBound A)
      (Real.summable_pow_div_factorial ‖A‖)
  exact ⟨absolute, absolute.of_norm.hasSum⟩

abbrev OperatorExponential := @formula_10_37
abbrev ConvergenceOfOperatorExponential := @example_10_3_7

end
end Zorich.MathematicalAnalysis2.Chapter10
