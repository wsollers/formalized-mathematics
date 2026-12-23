import OSearcoid.MetricSpaces.Chapter09.Uniform
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Filter Real Bornology Metric Chapter07
open scoped Topology

theorem p303_l58 {x : ℝ} (positive : 0 < x) :
    HasSum (fun n : ℕ => x^n / (Nat.factorial (n+1) : ℝ)) ((exp x - 1) / x) ∧
      1 < (exp x - 1) / x := by
  have series : HasSum (fun n : ℕ => x^n / (Nat.factorial n : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  constructor
  · have tail := ((hasSum_nat_add_iff' 1).mpr series).div_const x
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at tail
    refine tail.congr_fun fun n => ?_
    change x^n / (Nat.factorial (n+1) : ℝ) = x^(n+1) / (Nat.factorial (n+1) : ℝ) / x
    rw [pow_succ, div_right_comm, mul_div_cancel_right₀ _ positive.ne']
  exact (lt_div_iff₀ positive).mpr (by linarith [add_one_lt_exp positive.ne'])
abbrev ExponentialIncrementSeriesExceedsOne := @p303_l58

theorem exercise_9_1 {a b : ℝ} (order : a < b) :
    exp a < (exp b - exp a) / (b - a) := by
  apply (lt_div_iff₀ (sub_pos.mpr order)).mpr
  have inequality := mul_lt_mul_of_pos_left (add_one_lt_exp (sub_pos.mpr order).ne') (exp_pos a)
  rw [← exp_add, show a + (b-a) = b by ring] at inequality
  linarith
abbrev ExponentialSecantExceedsLeftEndpointValue := @exercise_9_1

theorem p165_l18 {gap : ℝ} (small : gap ∈ Ioo (0 : ℝ) 1) :
    dist (gap - log gap) (-log gap) = gap ∧
      1 < exp (gap - log gap) - exp (-log gap) := by
  have positive := small.1
  constructor
  · simp [Real.dist_eq, abs_of_pos positive]
  have slope := (lt_div_iff₀ (show 0 < gap - log gap - -log gap by linarith)).mp
    (exercise_9_1 (show -log gap < gap - log gap by linarith))
  rw [exp_neg, exp_log positive, sub_neg_eq_add, sub_add_cancel, inv_mul_cancel₀ positive.ne'] at slope
  rw [exp_neg, exp_log positive]
  exact slope
abbrev LogarithmicBasePointMagnifiesAnArbitrarilySmallGap := @p165_l18

theorem p165_l24 :
    |(-log (1/2)) - 0.693147| < 0.000001 ∧
    |(1/2 - log (1/2)) - 1.193147| < 0.000001 ∧
    exp (-log (1/2)) = 2 ∧ |exp (1/2 - log (1/2)) - 3.29744| < 0.00001 := by
  have base : -log (1/2) = log 2 := by rw [one_div, log_inv, neg_neg]
  have square : exp (1/2) ^ 2 = exp 1 := by rw [sq, ← exp_add]; norm_num
  rw [show 1/2 - log (1/2) = 1/2 + log 2 by linarith, base, exp_add,
    exp_log (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
  · rw [abs_lt]; constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]
  rw [abs_lt]
  constructor <;> nlinarith [exp_pos (1/2), exp_one_gt_d9, exp_one_lt_d9]
abbrev HalfStepCoordinatesAndExponentialHeights := p165_l24

theorem example_9_1_3_exp : Continuous exp ∧ ¬ UniformContinuous exp := by
  refine ⟨continuous_exp, fun uniform => ?_⟩
  obtain ⟨δ, positive, controls⟩ := Metric.uniformContinuous_iff.mp uniform 1 zero_lt_one
  obtain ⟨gap, above, small⟩ := exists_between (lt_min positive zero_lt_one)
  obtain ⟨distance, jump⟩ := p165_l18 ⟨above, small.trans_le (min_le_right _ _)⟩
  have close := controls (distance.trans_lt (small.trans_le (min_le_left _ _)))
  rw [Real.dist_eq] at close
  exact (jump.trans_le (le_abs_self _)).not_ge close.le
abbrev ExponentialIsContinuousButNotUniform := example_9_1_3_exp

theorem example_9_1_3_log :
    ContinuousOn log (Ioi 0) ∧ ¬ UniformContinuousOn log (Ioi 0) := by
  refine ⟨fun x positive => (continuousAt_log (ne_of_gt positive)).continuousWithinAt, ?_⟩
  intro uniform
  obtain ⟨δ, positive, controls⟩ := definition_9_1_1.mp uniform (log 2)
    (log_pos (by norm_num))
  have close := controls δ positive (δ/2) (half_pos positive) (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, log_div positive.ne' (by norm_num), sub_sub_cancel] at close
  exact close.not_ge (le_abs_self _)
abbrev LogarithmFailsUniformContinuityOnThePositiveRay := example_9_1_3_log

theorem gridGrowth {f : ℝ → ℝ} (uniform : UniformContinuous f) :
    ∃ h > 0, ∀ n : ℕ, |f (n * h)| ≤ |f 0| + n := by
  obtain ⟨δ, positive, controls⟩ := Metric.uniformContinuous_iff.mp uniform 1 zero_lt_one
  let h := δ / 2
  refine ⟨h, half_pos positive, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n previous =>
    have near : dist (((n+1 : ℕ) : ℝ) * h) (n * h) < δ := by
      rw [Real.dist_eq, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left,
        abs_of_pos (half_pos positive)]
      exact half_lt_self positive
    have next := controls near
    rw [Real.dist_eq] at next
    rw [Nat.cast_succ] at next ⊢
    linarith [abs_sub_abs_le_abs_sub (f (((n:ℝ)+1)*h)) (f (n*h))]

theorem example_9_1_3_polynomial (polynomial : Polynomial ℝ) (high : 1 < polynomial.degree) :
    Continuous polynomial.eval ∧ ¬ UniformContinuous polynomial.eval := by
  refine ⟨polynomial.continuous, fun uniform => ?_⟩
  obtain ⟨step, positive, growth⟩ := gridGrowth uniform
  have escapes := polynomial.abs_div_tendsto_atTop_atTop_of_degree_gt Polynomial.X
    (by simpa using high) Polynomial.X_ne_zero
  obtain ⟨threshold, above⟩ := eventually_atTop.mp
    (escapes.eventually (eventually_gt_atTop (2 / step)))
  obtain ⟨n, large⟩ := exists_nat_gt (max (threshold / step) |polynomial.eval 0|)
  have index := (max_lt_iff.mp large).2
  have nonzero : 0 < (n : ℝ) := (abs_nonneg _).trans_lt index
  have largeRatio : 2 / step < |polynomial.eval (n * step) / (n * step)| := by
    simpa only [Polynomial.eval_X] using
      above (n * step) ((div_lt_iff₀ positive).mp (max_lt_iff.mp large).1).le
  rw [abs_div, abs_of_pos (mul_pos nonzero positive)] at largeRatio
  have lower := (lt_div_iff₀ (mul_pos nonzero positive)).mp largeRatio
  rw [← mul_assoc, mul_comm (2 / step), mul_assoc, div_mul_cancel₀ _ positive.ne'] at lower
  linarith [growth n]
abbrev HigherDegreePolynomialsCannotBeUniformOnTheWholeLine := example_9_1_3_polynomial

theorem example_9_1_6 {S : Set ℝ} (bounded : IsBounded S) :
    UniformContinuousOn exp S ∧ ∀ p : Polynomial ℝ, UniformContinuousOn p.eval S :=
  ⟨theorem_9_1_5 example_7_11_3 continuous_exp bounded,
    fun p => theorem_9_1_5 example_7_11_3 p.continuous bounded⟩
abbrev BoundedRealSetsRestoreUniformityForExponentialsAndPolynomials := @example_9_1_6

def preservesThree (f : ℝ → ℝ) :=
  (∀ sequence : ℕ → ℝ, CauchySeq sequence → CauchySeq (f ∘ sequence)) ∧
  (∀ S, TotallyBounded S → TotallyBounded (f '' S)) ∧
  (∀ S, IsCompact S → IsCompact (f '' S))

theorem p169_l11 {f : ℝ → ℝ} (continuous : Continuous f) : preservesThree f := by
  refine ⟨fun sequence cauchy => ?_, fun S total =>
    totalImage (theorem_9_1_5 example_7_11_3 continuous total.isBounded) total,
    fun S compact => compact.image continuous⟩
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ((continuous.tendsto limit).comp converges).cauchySeq
abbrev ContinuousRealSelfMapsPreserveAllThreeProperties := @p169_l11

theorem question_9_2_4 : preservesThree exp ∧ ¬ UniformContinuous exp :=
  ⟨p169_l11 continuous_exp, example_9_1_3_exp.2⟩
abbrev AllThreePreservationTestsTogetherAreInsufficient := question_9_2_4

end OSearcoid.MetricSpaces.Chapter09
