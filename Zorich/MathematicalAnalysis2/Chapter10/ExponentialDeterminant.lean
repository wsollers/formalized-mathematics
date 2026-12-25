import Zorich.MathematicalAnalysis2.Chapter10.ExponentialEigenvalues
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open Module.End

-- PDF 89:6–7. By part (a), multiplying the eigenvalues of exp A
-- gives the exponential of the sum of the eigenvalues of A.
theorem exercise_10_3_4_b {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) :
    LinearMap.det (formula_10_37 A).toLinearMap =
      Complex.exp (LinearMap.trace ℂ X A.toLinearMap) := by
  rw [det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), exercise_10_3_4_a,
    ← Complex.exp_multiset_sum, trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]

abbrev DeterminantOfOperatorExponential := @exercise_10_3_4_b

end
end Zorich.MathematicalAnalysis2.Chapter10
