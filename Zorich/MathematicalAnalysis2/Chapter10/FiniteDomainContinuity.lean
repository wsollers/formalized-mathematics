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

-- PDF 77:7–8. With finitely many basis vectors in each input,
-- the multilinear norm is finite. Proposition 1 gives joint continuity.
theorem exercise_10_2_1_b {K : Type*} [RCLike K] {n : ℕ} {X : Fin n → Type*} {Y : Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
    [∀ i, FiniteDimensional K (X i)] [NormedAddCommGroup Y] [NormedSpace K Y]
    {A : (∀ i, X i) → Y} (linear : definition_10_2_2 K A) : Continuous A := by
  have finite : definition_10_2_3 linear.toMultilinearMap < ∞ :=
    p070_l19 linear.toMultilinearMap
  exact ((proposition_10_2_1 linear.toMultilinearMap).out 0 2).mp finite

abbrev ContinuousMultilinearTransformationOfFiniteDomains := @exercise_10_2_1_b

end Zorich.MathematicalAnalysis2.Chapter10
