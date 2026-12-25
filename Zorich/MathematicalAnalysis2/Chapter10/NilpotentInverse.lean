import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Finset

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]

-- PDF 88:40–45. The geometric sum terminates because Aᵏ = 0.
-- Multiplying on either side cancels all powers except the identity.
theorem exercise_10_3_1_a (A : X →L[K] X) {k : ℕ} (nilpotent : A ^ k = 0) :
    1 - A ∈ invertibleOperators K X X ∧
      operatorInverse (1 - A) = ∑ j ∈ range k, A ^ j := by
  let S := ∑ j ∈ range k, A ^ j
  have cancel : S - (∑ j ∈ range k, A ^ (j + 1)) = 1 := by
    have split := (sum_range_succ (fun j => A ^ j) k).symm.trans
      (sum_range_succ' (fun j => A ^ j) k)
    rw [nilpotent, add_zero, pow_zero] at split
    exact sub_eq_iff_eq_add'.mpr split
  have leftProduct : S * (1 - A) = 1 := by
    rw [mul_sub, mul_one]
    unfold S
    rw [Finset.sum_mul]
    simpa only [pow_succ] using cancel
  have rightProduct : (1 - A) * S = 1 := by
    rw [sub_mul, one_mul]
    unfold S
    rw [Finset.mul_sum]
    simpa only [pow_succ'] using cancel
  have left : Function.LeftInverse S (1 - A : X →L[K] X) := fun x =>
    congrArg (fun B : X →L[K] X => B x) leftProduct
  have right : Function.RightInverse S (1 - A : X →L[K] X) := fun x =>
    congrArg (fun B : X →L[K] X => B x) rightProduct
  exact ⟨⟨S, left, right⟩, operatorInverse_eq left right⟩

abbrev InverseForNilpotentOperator := @exercise_10_3_1_a

end
end Zorich.MathematicalAnalysis2.Chapter10
