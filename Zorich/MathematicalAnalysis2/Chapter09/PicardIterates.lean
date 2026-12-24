import Zorich.MathematicalAnalysis2.Chapter09.ExponentialIteration
import Zorich.MathematicalAnalysis2.Chapter09.FixedPointExercises
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Interval

variable {a b x₀ : ℝ}

-- PDF 57:11–12. Retain the distance to the initial point until
-- the last step. Each integration then contributes a new divisor.
theorem p057_l11 (order : a ≤ b) (center : x₀ ∈ Icc a b) (y₀ : ℝ)
    (y z : SegmentFunction a b) (n : ℕ) (x : Icc a b) :
    let A := exponentialOperator x₀ y₀ order
    |(A^[n] y) x - (A^[n] z) x| ≤ |x.val-x₀|^n * (dist y z / n.factorial) := by
  intro A
  induction n generalizing x with
  | zero =>
    simpa using (show |y x - z x| ≤ dist y z from (p020_l24 order y z).2 ⟨x, rfl⟩)
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply']
    let u := extendCurve order (A^[n] y)
    let v := extendCurve order (A^[n] z)
    let majorant := fun t : ℝ => |t-x₀|^n * (dist y z / n.factorial)
    have continuous : Continuous majorant := by unfold majorant; fun_prop
    have bound (t : ℝ) (ht : t ∈ Ι x₀ x.val) : ‖u t - v t‖ ≤ majorant t := by
      have within := uIcc_subset_Icc center x.property (uIoc_subset_uIcc ht)
      dsimp only [u, v, extendCurve]
      rw [Real.norm_eq_abs, projIcc_of_mem _ within]
      exact previous ⟨t, within⟩
    have first : Continuous u := extendCurveContinuous order _
    have second : Continuous v := extendCurveContinuous order _
    change |(y₀ + ∫ t in x₀..x.val, u t) - (y₀ + ∫ t in x₀..x.val, v t)| ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      (first.intervalIntegrable _ _) (second.intervalIntegrable _ _),
      ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq]
    calc
      _ ≤ ∫ t in Ι x₀ x.val, majorant t := by
        apply MeasureTheory.norm_integral_le_of_norm_le
          (continuous.intervalIntegrable x₀ x.val).def'
        exact (ae_restrict_mem measurableSet_uIoc).mono bound
      _ = _ := by
        unfold majorant
        rw [MeasureTheory.integral_mul_const, integral_pow_abs_sub_uIoc,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, ← div_div]
        ring

-- The interval I of Example 2 contains x₀, as specified on PDF 54:42.
-- Its length can now be arbitrary.
theorem exercise_9_7_2_b (order : a ≤ b) (center : x₀ ∈ Icc a b) (y₀ : ℝ) :
    ∃ n : ℕ, 0 < n ∧ definition_9_7_2 ((exponentialOperator x₀ y₀ order)^[n]) := by
  let A := exponentialOperator x₀ y₀ order
  have decay : Tendsto (fun n : ℕ => (b-a)^n / (n.factorial : ℝ)) atTop (𝓝 0) :=
    (NormedSpace.expSeries_div_hasSum_exp (b-a)).summable.tendsto_atTop_zero
  obtain ⟨n, positive, small⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (decay.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨n, positive, 1/2, by norm_num, by norm_num, fun y z => ?_⟩
  obtain ⟨x, maximum⟩ := (p020_l24 order (A^[n] y) (A^[n] z)).1
  have length : |x.val-x₀| ≤ b-a :=
    abs_le.mpr ⟨by linarith [x.property.1, center.2], by linarith [x.property.2, center.1]⟩
  change dist (A^[n] y) (A^[n] z) ≤ _
  rw [← maximum]
  calc
    _ ≤ |x.val-x₀|^n * (dist y z / n.factorial) := p057_l11 order center y₀ y z n x
    _ ≤ (b-a)^n * (dist y z / n.factorial) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) length _) (by positivity)
    _ = (b-a)^n / n.factorial * dist y z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right small.le dist_nonneg

-- Evaluate the limits of every n-th Picard approximation. Part (a)
-- identifies the limit for the iterate with the fixed point for A.
theorem p057_l13 (order : a ≤ b) (center : x₀ ∈ Icc a b) (y₀ : ℝ) :
    let A := exponentialOperator x₀ y₀ order
    ∃ y : SegmentFunction a b, definition_9_7_1 A y ∧
      (∀ z, definition_9_7_1 A z → z = y) ∧ ∀ x, y x = y₀ * Real.exp (x.val-x₀) := by
  intro A
  letI := example_9_5_4 order
  obtain ⟨n, positive, contracts⟩ := exercise_9_7_2_b order center y₀
  obtain ⟨y, fixed, unique⟩ := exercise_9_7_2_a_corrected contracts
  refine ⟨y, fixed, unique, fun x => ?_⟩
  obtain ⟨q, bound⟩ := contracts
  obtain ⟨w, _, only, limits⟩ := theorem_9_7_corrected bound
  have same : y = w := only y (iterate_fixed (show A y = y from fixed) n)
  have converges : Tendsto (fun k => (A^[n])^[k] 0) atTop (𝓝 y) := by
    rw [same]
    exact (limits 0).1
  have evaluate : Continuous (fun z : SegmentFunction a b => z x) := continuous_eval_const _
  have pointwise : Tendsto (fun k => ((A^[n])^[k] 0) x) atTop (𝓝 (y x)) :=
    (evaluate.tendsto y).comp converges
  simp_rw [← iterate_mul, A, p054_l55 order center] at pointwise
  have subsequence : Tendsto (fun k : ℕ => n*k) atTop atTop :=
    tendsto_atTop_mono (fun k => show id k ≤ n*k from Nat.le_mul_of_pos_left k positive) tendsto_id
  exact tendsto_nhds_unique pointwise ((p055_l16 x₀ y₀ x.val).comp subsequence)

-- PDF 57:13–14. Carry the fixed-point equation to every real x
-- on the segment from x₀ to x. Then differentiate on the whole line.
theorem exercise_9_7_2_c (x₀ y₀ : ℝ) :
    let y := fun t : ℝ => y₀ * Real.exp (t-x₀)
    y x₀ = y₀ ∧ (∀ x, HasDerivAt y (y x) x) ∧
      ∀ z : ℝ → ℝ, z x₀ = y₀ → (∀ x, HasDerivAt z (z x) x) → z = y := by
  intro y
  have field := (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have around : definition_9_2_5 x₀ univ := ⟨isOpen_univ, mem_univ _⟩
  have continuous : Continuous y := by unfold y; fun_prop
  have equation : p053_l40 Prod.snd x₀ y₀ univ y := by
    intro x _
    obtain ⟨w, fixed, _, values⟩ := p057_l13 (show min x₀ x ≤ max x₀ x from min_le_max)
      left_mem_uIcc y₀
    have agrees (t : ℝ) (ht : t ∈ uIcc x₀ x) :
        extendCurve min_le_max w t = y t := by
      rw [extendCurve, projIcc_of_mem _ ht]
      exact values ⟨t, ht⟩
    have identity := p054_l41 field min_le_max fixed x right_mem_uIcc
    rw [agrees x right_mem_uIcc] at identity
    rw [identity]
    congr 1
    exact intervalIntegral.integral_congr agrees
  obtain ⟨initial, derivative⟩ :=
    (p053_l37 field ordConnected_univ around continuous.continuousOn).mpr equation
  refine ⟨initial, fun x => derivative x (mem_univ _), ?_⟩
  intro z atStart solves
  have curve : ContinuousOn z univ := fun x _ => (solves x).continuousAt.continuousWithinAt
  have integral := (p053_l37 field ordConnected_univ around curve).mp
    (show z x₀ = y₀ ∧ ∀ x ∈ univ, HasDerivAt z (z x) x from ⟨atStart, fun x _ => solves x⟩)
  funext x
  obtain ⟨w, _, unique, values⟩ := p057_l13 (show min x₀ x ≤ max x₀ x from min_le_max)
    left_mem_uIcc y₀
  have same := unique _ (p054_l42 field min_le_max left_mem_uIcc (subset_univ _) curve integral)
  exact (DFunLike.congr_fun same ⟨x, right_mem_uIcc⟩).trans (values _)

abbrev PicardIterateFactorialEstimate := @p057_l11
abbrev ContractingIterateOnAnySegment := @exercise_9_7_2_b
abbrev ExponentialFixedCurveOnAnySegment := @p057_l13
abbrev GlobalExponentialByPicardIteration := exercise_9_7_2_c

end
end Zorich.MathematicalAnalysis2.Chapter09
