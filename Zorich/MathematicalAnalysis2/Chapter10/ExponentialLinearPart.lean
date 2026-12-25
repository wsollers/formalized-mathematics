import Zorich.MathematicalAnalysis2.Chapter10.OperatorExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Bilinear

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Finset

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
local notation "EndX" => X →L[K] X

-- With n copies of A left after the insertion, the summand indexed
-- by i places n-i copies on the left of h and i copies on the right.
def exponentialLinearTerm (A h : EndX) (n : ℕ) : EndX :=
  ((n + 1).factorial : K)⁻¹ • ∑ i ∈ range (n + 1), A ^ (n - i) * h * A ^ i

private theorem slotBound (A h : EndX) (n i : ℕ) (inside : i ∈ range (n + 1)) :
    ‖A ^ (n - i) * h * A ^ i‖ ≤ ‖A‖ ^ n * ‖h‖ := by
  have index : i ≤ n := Nat.le_of_lt_succ (mem_range.mp inside)
  calc
    _ ≤ ‖A ^ (n - i) * h‖ * ‖A ^ i‖ := norm_mul_le _ _
    _ ≤ (‖A‖ ^ (n - i) * ‖h‖) * ‖A‖ ^ i := by
      apply mul_le_mul _ (operatorPowerBound A le_rfl i) (norm_nonneg _) (by positivity)
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (operatorPowerBound A le_rfl _) (norm_nonneg _))
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel index]

-- There are n+1 positions, canceling the extra factor in (n+1)!.
theorem exponentialLinearTermBound (A h : EndX) (n : ℕ) :
    ‖exponentialLinearTerm A h n‖ ≤ ‖A‖ ^ n / n.factorial * ‖h‖ := by
  rw [exponentialLinearTerm, norm_smul, norm_inv, RCLike.norm_natCast]
  calc
    _ ≤ ((n + 1).factorial : ℝ)⁻¹ * ∑ _i ∈ range (n + 1), ‖A‖ ^ n * ‖h‖ :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        (sum_le_sum (slotBound A h n))) (by positivity)
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
      have positive : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ positive.ne', one_mul,
        ← mul_assoc, div_eq_mul_inv, mul_comm ((n.factorial : ℝ)⁻¹)]

theorem scalarExponentialMajorant (r : ℝ) :
    HasSum (fun n : ℕ => r ^ n / n.factorial) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

theorem exponentialLinearSummable [CompleteSpace X] (A h : EndX) :
    Summable (exponentialLinearTerm A h) := by
  letI := completeOperatorSpace K X
  exact Summable.of_norm_bounded ((scalarExponentialMajorant ‖A‖).mul_right ‖h‖).summable
    (exponentialLinearTermBound A h)

-- Sum at each h. Absolute convergence allows addition and scalar
-- multiplication to pass through the sum.
def exponentialLinearMap [CompleteSpace X] (A : EndX) : EndX →ₗ[K] EndX where
  toFun h := ∑' n, exponentialLinearTerm A h n
  map_add' h k := by
    rw [← (exponentialLinearSummable A h).tsum_add (exponentialLinearSummable A k)]
    apply tsum_congr
    intro n
    simp only [exponentialLinearTerm, mul_add, add_mul, sum_add_distrib, smul_add]
  map_smul' c h := by
    rw [RingHom.id_apply, ← (exponentialLinearSummable A h).tsum_const_smul c]
    apply tsum_congr
    intro n
    simp only [exponentialLinearTerm, mul_smul_comm, smul_mul_assoc, ← smul_sum]
    exact smul_comm _ _ _

theorem exponentialLinearEstimate [CompleteSpace X] (A h : EndX) :
    ‖exponentialLinearMap A h‖ ≤ Real.exp ‖A‖ * ‖h‖ :=
  tsum_of_norm_bounded ((scalarExponentialMajorant ‖A‖).mul_right ‖h‖)
    (exponentialLinearTermBound A h)

def exponentialLinearPart [CompleteSpace X] (A : EndX) : EndX →L[K] EndX :=
  (exponentialLinearMap A).mkContinuous (Real.exp ‖A‖) (exponentialLinearEstimate A)

-- PDF 85:54–63. The scalar exponential majorizes the entire series.
theorem p085_l54 [CompleteSpace X] (A : EndX) :
    (∀ h : EndX, HasSum (exponentialLinearTerm A h) (exponentialLinearPart A h)) ∧
    ‖exponentialLinearPart A‖ ≤ Real.exp ‖A‖ := by
  refine ⟨fun h => (exponentialLinearSummable A h).hasSum, ?_⟩
  exact (exponentialLinearPart A).opNorm_le_bound (Real.exp_pos _).le (exponentialLinearEstimate A)

abbrev BoundOnExponentialLinearPart := @p085_l54

end
end Zorich.MathematicalAnalysis2.Chapter10
