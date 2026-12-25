import Zorich.MathematicalAnalysis2.Chapter10.ExponentialExpansion
import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]

-- PDF 86:3–6. The series L(A) is continuous linear by the preceding
-- estimate, and the error in (10.38) is of smaller order at zero.
theorem p086_l03 [CompleteSpace X] (A : X →L[K] X) :
    ∃ d : definition_10_3_1 Set.univ formula_10_37 A K,
      differentialAt d = textbookOperator (exponentialLinearPart A) := by
  let remainder := fun h => formula_10_37 (A + h) - formula_10_37 A - exponentialLinearPart A h
  apply differentialOfExpansion (α := remainder) (by simp)
  refine ⟨?_, (formula_10_38_corrected A).mono nhdsWithin_le_nhds⟩
  intro h _
  exact (add_sub_cancel (exponentialLinearPart A h)
    (formula_10_37 (A + h) - formula_10_37 A)).symm

abbrev DifferentialOfOperatorExponential := @p086_l03

end
end Zorich.MathematicalAnalysis2.Chapter10
