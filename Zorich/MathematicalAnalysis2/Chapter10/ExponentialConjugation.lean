import Zorich.MathematicalAnalysis2.Chapter10.OperatorExponential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
local notation "EndX" => X →L[K] X

-- In degree zero use C B = E. Each additional factor introduces
-- the adjacent pair B C, which also cancels.
private theorem conjugatePower (A : EndX) {B C : EndX} (left : C * B = 1) (right : B * C = 1)
    (n : ℕ) : (C * A * B) ^ n = C * A ^ n * B := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, left]
  | succ n previous =>
    rw [pow_succ, previous, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc B C, right, one_mul]

-- Left and right multiplication are continuous. Thus whenever the
-- original series converges, its conjugate converges to the conjugate sum.
theorem exponentialSeriesUnderConjugation {A B C S : EndX}
    (left : C * B = 1) (right : B * C = 1) (series : HasSum (exponentialTerm A) S) :
    HasSum (exponentialTerm (C * A * B)) (C * S * B) := by
  have term (n : ℕ) : exponentialTerm (C * A * B) n = C * exponentialTerm A n * B := by
    rw [exponentialTerm, conjugatePower A left right, exponentialTerm,
      mul_smul_comm, smul_mul_assoc]
  rw [funext term]
  exact (series.mul_left C).mul_right B

-- PDF 88:56–58. Use the two-sided inverse of Example 6 and the
-- convergence established in Example 7.
theorem exercise_10_3_2_a [CompleteSpace X] (A B : EndX)
    (invertible : B ∈ invertibleOperators K X X) :
    formula_10_37 (operatorInverse B * A * B) =
      operatorInverse B * formula_10_37 A * B := by
  obtain ⟨left, right⟩ := operatorInverse_spec invertible
  have leftProduct : operatorInverse B * B = 1 := ContinuousLinearMap.ext left
  have rightProduct : B * operatorInverse B = 1 := ContinuousLinearMap.ext right
  exact (example_10_3_7 _).2.unique
    (exponentialSeriesUnderConjugation leftProduct rightProduct (example_10_3_7 A).2)

abbrev ExponentialUnderConjugation := @exercise_10_3_2_a

end
end Zorich.MathematicalAnalysis2.Chapter10
