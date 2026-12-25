import Zorich.MathematicalAnalysis2.Chapter10.ExponentialDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  [CompleteSpace X]
local notation "EndX" => X →L[K] X

-- PDF 88:62–65. The parameter on the line through A is always real.
def exponentialPath (A : EndX) (t : ℝ) : EndX :=
  formula_10_37 ((t : K) • A)

-- PDF 88:66. The exponential is continuous by the differential
-- established in Example 7. Restrict it to the line t ↦ tA.
theorem exercise_10_3_3_a (A : EndX) : Continuous (exponentialPath A) := by
  have exponential : Continuous (formula_10_37 : EndX → EndX) :=
    continuous_iff_continuousAt.mpr fun B => p079_l24 (p086_l03 B).choose
  have line : Continuous (fun t : ℝ => (t : K) • A) :=
    (show Continuous (fun t : ℝ => (t : K)) from RCLike.continuous_ofReal).smul
      (continuous_const (y := A))
  exact exponential.comp line

abbrev ContinuityOfExponentialPath := @exercise_10_3_3_a

end
end Zorich.MathematicalAnalysis2.Chapter10
