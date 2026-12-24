import Zorich.MathematicalAnalysis2.Chapter09.Picard
import Zorich.MathematicalAnalysis1.AppendixF.Picard

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Function Topology
open Zorich.MathematicalAnalysis1.AppendixF

-- PDF 54:44–52. The field is now the second projection.
def p054_l50 (x₀ y₀ : ℝ) (y : ℝ → ℝ) (x : ℝ) := y₀ + ∫ t in x₀..x, y t

variable {a b x₀ q : ℝ}

abbrev exponentialOperator (x₀ y₀ : ℝ) (order : a ≤ b) :=
  p054_l03 (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ)) x₀ y₀ order

theorem p054_l52 (positive : 0 < q) (less : q < 1) (order : a ≤ b)
    (size : ∀ x ∈ Icc a b, |x-x₀| ≤ q) (y₀ : ℝ) :
    p051_l26 (exponentialOperator x₀ y₀ order) q := by
  refine ⟨positive, less, fun y z => ?_⟩
  simpa only [one_mul] using p054_l24_corrected
    (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
    (show p053_l26 Prod.snd 1 by intro u v w; simp) zero_le_one size y₀ order y z

-- PDF 54:53–57. Start with the zero curve. Restriction commutes with
-- the iteration because every intermediate point stays in the segment.
def p054_l53 (x₀ y₀ : ℝ) (n : ℕ) := (p054_l50 x₀ y₀)^[n] (fun _ => 0)

theorem p054_l55 (order : a ≤ b) (center : x₀ ∈ Icc a b) (y₀ : ℝ)
    (n : ℕ) (x : Icc a b) :
    ((exponentialOperator x₀ y₀ order)^[n] 0) x = p054_l53 x₀ y₀ n x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n previous =>
    rw [iterate_succ_apply']
    unfold p054_l53
    rw [iterate_succ_apply']
    change y₀ + (∫ t in x₀..x.val, extendCurve order ((exponentialOperator x₀ y₀ order)^[n] 0) t) =
      y₀ + ∫ t in x₀..x.val, p054_l53 x₀ y₀ n t
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [extendCurve]
    rw [projIcc_of_mem _ (uIcc_subset_Icc center x.property ht)]
    exact previous _

-- PDF 55:3–15. Translate the integral and scale the initial value to
-- recover exactly the iteration of Volume I, Appendix F.
theorem p055_l03 (x₀ y₀ : ℝ) (n : ℕ) (x : ℝ) :
    p054_l53 x₀ y₀ n x = y₀ * approxExp n (x-x₀) := by
  induction n generalizing x with
  | zero => simp [p054_l53, approxExp]
  | succ n previous =>
    rw [show p054_l53 x₀ y₀ (n+1) = p054_l50 x₀ y₀ (p054_l53 x₀ y₀ n)
      from iterate_succ_apply' _ _ _]
    rw [show approxExp (n+1) = equation_f_8 (approxExp n) from iterate_succ_apply' _ _ _]
    change y₀ + (∫ t in x₀..x, p054_l53 x₀ y₀ n t) =
      y₀ * (1 + ∫ t in (0 : ℝ)..x-x₀, approxExp n t)
    simp_rw [previous]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right, sub_self]
    ring

theorem p055_l06_corrected (x₀ y₀ x : ℝ) :
    p054_l53 x₀ y₀ 1 x = y₀ ∧
    p054_l53 x₀ y₀ 2 x = y₀ * (1 + (x-x₀)) ∧
    p054_l53 x₀ y₀ 3 x = y₀ * (1 + (x-x₀) + (x-x₀)^2/2) := by
  obtain ⟨_, first, second, third⟩ := p609_l44 (x-x₀)
  simp only [p055_l03, first, second, third, mul_one, and_self]

-- The displayed argument t cannot be independent of x in the polynomial.
theorem p055_l06_obstruction :
    ∃ t x : ℝ, p054_l53 0 1 2 t ≠ 1 * (1 + (x-0)) := by
  refine ⟨0, 1, ?_⟩
  rw [(p055_l06_corrected _ _ _).2.1]
  norm_num

theorem p055_l12 (x₀ y₀ x : ℝ) (n : ℕ) :
    p054_l53 x₀ y₀ (n+1) x =
      y₀ * ∑ i ∈ Finset.range (n+1), (x-x₀)^i / (i.factorial : ℝ) := by
  rw [p055_l03, p610_l04_corrected]

-- PDF 55:16–17. The series identifies the pointwise limit everywhere.
theorem p055_l16 (x₀ y₀ x : ℝ) :
    Tendsto (fun n => p054_l53 x₀ y₀ n x) atTop (𝓝 (y₀ * Real.exp (x-x₀))) := by
  simp_rw [p055_l03]
  exact (p610_l08 (x-x₀)).1.const_mul y₀

theorem p055_l17 (x₀ y₀ : ℝ) :
    y₀ * Real.exp (x₀-x₀) = y₀ ∧
    ∀ x, HasDerivAt (fun u => y₀ * Real.exp (u-x₀)) (y₀ * Real.exp (x-x₀)) x := by
  refine ⟨by simp, fun x => ?_⟩
  simpa using (((hasDerivAt_id' x).sub_const x₀).exp.const_mul y₀)

-- PDF 54:44–55:17. The contraction principle gives convergence in
-- the maximum metric. Evaluate at a point to identify the fixed curve.
theorem example_9_7_2 (positive : 0 < q) (less : q < 1) (order : a ≤ b)
    (center : x₀ ∈ Icc a b) (size : ∀ x ∈ Icc a b, |x-x₀| ≤ q) (y₀ : ℝ) :
    let A := exponentialOperator x₀ y₀ order
    ∃ y : SegmentFunction a b, definition_9_7_1 A y ∧
      (∀ z, definition_9_7_1 A z → z = y) ∧ Tendsto (fun n => A^[n] 0) atTop (𝓝 y) ∧
      ∀ x, y x = y₀ * Real.exp (x.val-x₀) := by
  intro A
  letI := example_9_5_4 order
  obtain ⟨y, fixed, unique, estimates⟩ :=
    theorem_9_7_corrected (p054_l52 positive less order size y₀)
  have limit : Tendsto (fun n => A^[n] 0) atTop (𝓝 y) := (estimates 0).1
  refine ⟨y, fixed, unique, limit, fun x => ?_⟩
  have evaluate : Continuous (fun z : SegmentFunction a b => z x) := continuous_eval_const _
  have pointwise : Tendsto (fun n => (A^[n] 0) x) atTop (𝓝 (y x)) :=
    (evaluate.tendsto y).comp limit
  simp_rw [A, p054_l55 order center] at pointwise
  exact tendsto_nhds_unique pointwise (p055_l16 x₀ y₀ x.val)

abbrev ExponentialIntegralStep := p054_l50
abbrev ExponentialStepContracts := @p054_l52
abbrev ExponentialPicardIterates := p054_l53
abbrev RestrictedPicardIterations := @p054_l55
abbrev TranslationOfPicardSeries := p055_l03
abbrev FirstThreeExponentialApproximations := p055_l06_corrected
abbrev DistinctArgumentsChangeApproximation := p055_l06_obstruction
abbrev ExponentialPicardPolynomial := p055_l12
abbrev PointwisePicardExponentialLimit := p055_l16
abbrev ExponentialSolvesInitialValueProblem := p055_l17
abbrev ExponentialFixedCurve := @example_9_7_2

end
end Zorich.MathematicalAnalysis2.Chapter09
