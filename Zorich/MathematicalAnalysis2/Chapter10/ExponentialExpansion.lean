import Zorich.MathematicalAnalysis2.Chapter10.ExponentialLinearPart
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology Finset

variable {K : Type*} [RCLike K] {X : Type*} [NormedAddCommGroup X] [NormedSpace K X]
local notation "EndX" => X →L[K] X

-- Separate the words containing exactly one h from those containing
-- at least two. Keep the factors in their original order.
private def oneIncrement (A h : EndX) (n : ℕ) : EndX :=
  ∑ i ∈ range (n + 1), A ^ (n - i) * h * A ^ i

private def higherIncrements (A h : EndX) (n : ℕ) : EndX :=
  (A + h) ^ (n + 1) - A ^ (n + 1) - oneIncrement A h n

private theorem oneIncrement_succ (A h : EndX) (n : ℕ) :
    oneIncrement A h (n + 1) = A * oneIncrement A h n + h * A ^ (n + 1) := by
  unfold oneIncrement
  rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i inside
  rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp inside)), pow_succ']
  simp only [mul_assoc]

private theorem higherIncrements_succ (A h : EndX) (n : ℕ) :
    higherIncrements A h (n + 1) =
      (A + h) * higherIncrements A h n + h * oneIncrement A h n := by
  unfold higherIncrements
  rw [oneIncrement_succ, pow_succ' (A + h) (n + 1), pow_succ' A (n + 1)]
  noncomm_ring

-- Each further multiplication either adds a factor bounded by ‖A‖+1
-- or changes a first-order word into a higher-order word.
private theorem powerErrorBound (A h : EndX) (nearby : ‖h‖ ≤ 1) (n : ℕ) :
    let M := ‖A‖ + 2
    ‖oneIncrement A h n‖ ≤ M ^ (n + 1) * ‖h‖ ∧
      ‖higherIncrements A h n‖ ≤ M ^ (n + 1) * ‖h‖ ^ 2 := by
  let M := ‖A‖ + 2
  have larger : ‖A‖ + 1 ≤ M := by
    unfold M
    linarith
  have nonneg : 0 ≤ M := by
    unfold M
    positivity
  induction n with
  | zero =>
    simp only [higherIncrements, oneIncrement, sum_range_one, Nat.sub_zero, pow_zero,
      one_mul, mul_one, zero_add, pow_one, add_sub_cancel_left, sub_self, norm_zero]
    exact ⟨le_mul_of_one_le_left (norm_nonneg _) (by linarith [norm_nonneg A]), by positivity⟩
  | succ n previous =>
    obtain ⟨linear, error⟩ := previous
    constructor
    · rw [oneIncrement_succ]
      calc
        _ ≤ ‖A‖ * ‖oneIncrement A h n‖ + ‖h‖ * ‖A ^ (n + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ ‖A‖ * (M ^ (n + 1) * ‖h‖) + ‖h‖ * M ^ (n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left linear (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (operatorPowerBound A (by linarith : ‖A‖ ≤ M) _) (norm_nonneg _))
        _ = (‖A‖ + 1) * (M ^ (n + 1) * ‖h‖) := by ring
        _ ≤ M * (M ^ (n + 1) * ‖h‖) := mul_le_mul_of_nonneg_right larger (by positivity)
        _ = _ := by rw [pow_succ' M (n + 1), mul_assoc]
    · rw [higherIncrements_succ]
      have perturbed := (norm_add_le A h).trans (add_le_add le_rfl nearby)
      calc
        _ ≤ ‖A + h‖ * ‖higherIncrements A h n‖ + ‖h‖ * ‖oneIncrement A h n‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (‖A‖ + 1) * (M ^ (n + 1) * ‖h‖ ^ 2) + ‖h‖ * (M ^ (n + 1) * ‖h‖) :=
          add_le_add (mul_le_mul perturbed error (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left linear (norm_nonneg _))
        _ = M ^ (n + 1 + 1) * ‖h‖ ^ 2 := by
          rw [pow_succ M (n + 1)]
          unfold M
          ring

-- Compare the terms of degree n+1 with the scalar exponential, omitting
-- its constant term. The same factor ‖h‖² bounds the entire error.
private theorem exponentialErrorBound [CompleteSpace X] (A h : EndX) (nearby : ‖h‖ ≤ 1) :
    ‖formula_10_37 (A + h) - formula_10_37 A - exponentialLinearPart A h‖ ≤
      (Real.exp (‖A‖ + 2) - 1) * ‖h‖ ^ 2 := by
  have shifted (B : EndX) : HasSum (fun n : ℕ => exponentialTerm B (n + 1))
      (formula_10_37 B - 1) := by
    simpa only [sum_range_one, exponentialTerm, Nat.factorial_zero, Nat.cast_one, inv_one,
      pow_zero, one_smul] using (hasSum_nat_add_iff' 1).mpr (example_10_3_7 B).2
  have remainder := ((shifted (A + h)).sub (shifted A)).sub ((p085_l54 A).1 h)
  rw [sub_sub_sub_cancel_right] at remainder
  let M := ‖A‖ + 2
  have scalar : HasSum (fun n : ℕ => M ^ (n + 1) / (n + 1).factorial) (Real.exp M - 1) := by
    simpa only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] using
      (hasSum_nat_add_iff' 1).mpr (scalarExponentialMajorant M)
  apply remainder.norm_le_of_bounded (scalar.mul_right (‖h‖ ^ 2))
  intro n
  change ‖exponentialTerm (A + h) (n + 1) - exponentialTerm A (n + 1) -
    exponentialLinearTerm A h n‖ ≤ M ^ (n + 1) / (n + 1).factorial * ‖h‖ ^ 2
  rw [exponentialTerm, exponentialTerm, exponentialLinearTerm, ← smul_sub, ← smul_sub,
    norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (powerErrorBound A h nearby n).2 (by positivity)

-- PDF 85:51–53. The corrected limit for the differential is h → 0.
theorem formula_10_38_corrected [CompleteSpace X] (A : EndX) :
    (fun h => formula_10_37 (A + h) - formula_10_37 A - exponentialLinearPart A h)
      =o[𝓝 0] (fun h => h) := by
  let C := Real.exp (‖A‖ + 2) - 1
  have tends : Tendsto (fun h : EndX => C * ‖h‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      (show Tendsto (fun h : EndX => h) (𝓝 0) (𝓝 0) from tendsto_id).norm.const_mul C
  apply IsLittleO.of_bound
  intro ε pos
  filter_upwards [Metric.ball_mem_nhds (0 : EndX) zero_lt_one, tends.eventually (gt_mem_nhds pos)]
    with h small estimate
  rw [Metric.mem_ball, dist_zero_right] at small
  apply (exponentialErrorBound A h small.le).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right estimate.le (norm_nonneg _)

-- As printed, (10.38) takes h to infinity. It already fails at A = 0
-- on the real line. First compute both series for scalar operators.
local notation "RealOp" => ℝ →L[ℝ] ℝ

private theorem scalarOperatorExponential (t : ℝ) :
    formula_10_37 (t • (1 : RealOp)) = Real.exp t • (1 : RealOp) := by
  apply (example_10_3_7 _).2.unique
  convert (scalarExponentialMajorant t).smul_const (1 : RealOp) using 1
  funext n
  rw [exponentialTerm, smul_pow, one_pow, smul_smul, div_eq_inv_mul]

private theorem linearPartAtZero (h : RealOp) : exponentialLinearPart 0 h = h := by
  rw [← ((p085_l54 (0 : RealOp)).1 h).tsum_eq, tsum_eq_single 0]
  · simp [exponentialLinearTerm]
  intro n nonzero
  change ((n + 1).factorial : ℝ)⁻¹ • oneIncrement 0 h n = 0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  rw [oneIncrement_succ, zero_mul, zero_pow (Nat.succ_ne_zero _), mul_zero, add_zero, smul_zero]

-- Along h = −tE the error has norm at least t−1, exceeding half
-- the norm of h for every t > 2.
theorem formula_10_38_obstruction :
    ¬ (fun h : RealOp => formula_10_37 (0 + h) - formula_10_37 0 -
      exponentialLinearPart 0 h) =o[Bornology.cobounded RealOp] (fun h => h) := by
  let ray := fun t : ℝ => -t • (1 : RealOp)
  have length (t : ℝ) (pos : 0 ≤ t) : ‖ray t‖ = t := by
    unfold ray
    rw [norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_nonneg pos, norm_one, mul_one]
  have escapes : Tendsto ray atTop (Bornology.cobounded RealOp) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    apply (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).congr'
    filter_upwards [eventually_ge_atTop 0] with t pos
    exact (length t pos).symm
  intro small
  obtain ⟨t, large, bound⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (escapes.eventually (small.bound one_half_pos))).exists
  have constant : formula_10_37 (0 : RealOp) = (1 : RealOp) := by
    simpa only [zero_smul, Real.exp_zero, one_smul] using scalarOperatorExponential 0
  have pos : 0 ≤ t := by linarith
  change ‖formula_10_37 (0 + ray t) - formula_10_37 (0 : RealOp) -
    exponentialLinearPart 0 (ray t)‖ ≤ (1 / 2 : ℝ) * ‖ray t‖ at bound
  rw [length t pos, zero_add, constant, linearPartAtZero] at bound
  unfold ray at bound
  rw [scalarOperatorExponential] at bound
  have difference : Real.exp (-t) • (1 : RealOp) - 1 - -t • (1 : RealOp) =
      (Real.exp (-t) - 1 - -t) • (1 : RealOp) := by
    ext
    simp only [sub_apply, smul_apply, sub_smul, one_smul]
  rw [difference, norm_smul, norm_one, mul_one, Real.norm_eq_abs] at bound
  linarith [le_abs_self (Real.exp (-t) - 1 - -t), Real.exp_pos (-t)]

abbrev ExpansionOfOperatorExponential := @formula_10_38_corrected
abbrev ExponentialExpansionFailsAtInfinity := formula_10_38_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
