import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

-- PDF 77:4–6. Apply the finite-dimensional estimate from PDF 70:19–21,
-- then the one-input case of Proposition 1. Only X needs a finite basis.
theorem exercise_10_2_1_a {K : Type*} [RCLike K] {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace K X] [FiniteDimensional K X]
    [NormedAddCommGroup Y] [NormedSpace K Y] {A : X → Y}
    (linear : definition_10_2_1 K A) : Continuous A := by
  have finite : linearTransformationNorm linear.toLinearMap < ∞ :=
    finiteLinearTransformationNorm linear.toLinearMap
  exact (finiteLinearNorm_iff_continuous linear.toLinearMap).mp finite

abbrev ContinuousLinearTransformationOfFiniteDomain := @exercise_10_2_1_a

end Zorich.MathematicalAnalysis2.Chapter10
