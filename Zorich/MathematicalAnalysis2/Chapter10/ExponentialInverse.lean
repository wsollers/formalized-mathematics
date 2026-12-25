import Zorich.MathematicalAnalysis2.Chapter10.ExponentialOfSum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
local notation "EndX" => X →L[K] X

-- The constant term is the identity and every positive power vanishes.
theorem exponentialZeroSeries : HasSum (exponentialTerm (0 : EndX)) 1 := by
  have vanish (n : ℕ) (positive : n ≠ 0) : exponentialTerm (0 : EndX) n = 0 := by
    rw [exponentialTerm, zero_pow positive, smul_zero]
  simpa only [exponentialTerm, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_smul] using hasSum_single 0 vanish

-- The operators A and −A commute. Apply the product argument of
-- part (b) in both orders to obtain the two inverse identities.
theorem exponentialInverseProducts {A S T : EndX}
    (positive : HasSum (exponentialTerm A) S) (negative : HasSum (exponentialTerm (-A)) T) :
    T * S = 1 ∧ S * T = 1 := by
  have commute : Commute A (-A) := by
    show A * -A = -A * A
    rw [mul_neg, neg_mul]
  have left := exponentialSumSeries commute.symm negative positive
  have right := exponentialSumSeries commute positive negative
  rw [neg_add_cancel] at left
  rw [add_neg_cancel] at right
  exact ⟨left.unique exponentialZeroSeries, right.unique exponentialZeroSeries⟩

-- PDF 88:60–61. The inverse is the exponential at the opposite operator.
theorem exercise_10_3_2_c [CompleteSpace X] (A : EndX) :
    formula_10_37 (0 : EndX) = 1 ∧
    formula_10_37 A ∈ invertibleOperators K X X ∧
    operatorInverse (formula_10_37 A) = formula_10_37 (-A) := by
  obtain ⟨leftProduct, rightProduct⟩ :=
    exponentialInverseProducts (example_10_3_7 A).2 (example_10_3_7 (-A)).2
  have left : Function.LeftInverse (formula_10_37 (-A)) (formula_10_37 A) :=
    fun x => congrArg (fun B : EndX => B x) leftProduct
  have right : Function.RightInverse (formula_10_37 (-A)) (formula_10_37 A) :=
    fun x => congrArg (fun B : EndX => B x) rightProduct
  exact ⟨(example_10_3_7 _).2.unique exponentialZeroSeries, ⟨_, left, right⟩,
    operatorInverse_eq left right⟩

abbrev InverseOfOperatorExponential := @exercise_10_3_2_c

end
end Zorich.MathematicalAnalysis2.Chapter10
