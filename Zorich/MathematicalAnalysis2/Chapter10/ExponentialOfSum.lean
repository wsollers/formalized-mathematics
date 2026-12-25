import Zorich.MathematicalAnalysis2.Chapter10.OperatorExponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Finset

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
local notation "EndX" => X →L[K] X

-- A binomial coefficient divided by n! supplies the two factorials
-- in a product of terms of degrees k and n−k.
private theorem exponentialCoefficient {n k : ℕ} (order : k ≤ n) :
    (n.factorial : K)⁻¹ * (n.choose k : K) =
      (k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹ := by
  have factorial : (n.choose k : K) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial order
  have total : (n.factorial : K) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have first : (k.factorial : K) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have second : ((n - k).factorial : K) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  field_simp
  exact factorial

-- Commutation allows the binomial expansion in the operator algebra.
theorem exponentialOfSumTerm {A B : EndX} (commute : Commute A B) (n : ℕ) :
    exponentialTerm (A + B) n =
      ∑ k ∈ range (n + 1), exponentialTerm A k * exponentialTerm B (n - k) := by
  rw [exponentialTerm, commute.add_pow, Finset.smul_sum]
  apply sum_congr rfl
  intro k member
  have order : k ≤ n := Nat.le_of_lt_succ (mem_range.mp member)
  rw [← Nat.cast_comm (n.choose k), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
    smul_smul, exponentialCoefficient order, exponentialTerm, exponentialTerm,
    smul_mul_assoc, mul_smul_comm, smul_smul]

-- Whenever the two series converge, the same scalar majorant as in
-- Example 7 permits grouping their product by total degree.
theorem exponentialSumSeries {A B S T : EndX} (commute : Commute A B)
    (first : HasSum (exponentialTerm A) S) (second : HasSum (exponentialTerm B) T) :
    HasSum (exponentialTerm (A + B)) (S * T) := by
  have absolute (C : EndX) : Summable (fun n => ‖exponentialTerm C n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (exponentialTermBound C)
      (Real.summable_pow_div_factorial ‖C‖)
  rw [funext (exponentialOfSumTerm commute), ← first.tsum_eq, ← second.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm' (absolute A) first.summable
    (absolute B) second.summable

-- PDF 88:59. Apply this product formula to the exponential of (10.37).
theorem exercise_10_3_2_b [CompleteSpace X] {A B : EndX} (commute : Commute A B) :
    formula_10_37 (A + B) = formula_10_37 A * formula_10_37 B := by
  exact (example_10_3_7 _).2.unique
    (exponentialSumSeries commute (example_10_3_7 A).2 (example_10_3_7 B).2)

abbrev ExponentialOfCommutingSum := @exercise_10_3_2_b

end
end Zorich.MathematicalAnalysis2.Chapter10
