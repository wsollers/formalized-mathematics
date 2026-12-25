import Zorich.MathematicalAnalysis2.Chapter10.ExponentialLinearPart

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Finset

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
  {A h : X →L[K] X}

-- Move h to the right in each of its n+1 positions. The number of
-- identical terms cancels the extra factor in (n+1)!.
private theorem commutingExponentialTerm (commutes : Commute A h) (n : ℕ) :
    exponentialLinearTerm A h n = exponentialTerm A n * h := by
  have identical : (∑ i ∈ range (n + 1), A ^ (n - i) * h * A ^ i) =
      ∑ _i ∈ range (n + 1), A ^ n * h := by
    apply sum_congr rfl
    intro i inside
    have index : i ≤ n := Nat.le_of_lt_succ (mem_range.mp inside)
    rw [mul_assoc, ← (commutes.pow_left i).eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel index]
  have nonzero : ((n + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [exponentialLinearTerm, identical, sum_const, card_range, ← Nat.cast_smul_eq_nsmul K,
    smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ nonzero, mul_one, exponentialTerm, smul_mul_assoc]

-- PDF 86:7–9. Sum the simplified series by multiplying (10.37) by h.
theorem p086_l07 [CompleteSpace X] (commutes : Commute A h) :
    exponentialLinearPart A h = formula_10_37 A * h := by
  apply ((p085_l54 A).1 h).unique
  rw [funext (commutingExponentialTerm commutes)]
  exact (example_10_3_7 A).2.mul_right h

abbrev ExponentialLinearPartForCommutingIncrement := @p086_l07

end
end Zorich.MathematicalAnalysis2.Chapter10
