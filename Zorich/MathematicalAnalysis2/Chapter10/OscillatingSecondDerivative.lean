import Zorich.MathematicalAnalysis2.Chapter10.ContinuousRealDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Asymptotics Filter Topology Real
open scoped Real

-- PDF 103:22–25. The example will depend on x + y alone.
-- All three formulas below have value zero at zero.
def oscillatingQuartic (t : ℝ) : ℝ := t ^ 4 * sin t⁻¹
def oscillatingSlope (t : ℝ) : ℝ := 4 * t ^ 3 * sin t⁻¹ - t ^ 2 * cos t⁻¹
def oscillatingSecond (t : ℝ) : ℝ :=
  12 * t ^ 2 * sin t⁻¹ - 6 * t * cos t⁻¹ - sin t⁻¹

-- Both the function and its first derivative are bounded in
-- absolute value by 5t² near zero. Their derivatives there vanish.
private theorem zeroSlopeOfQuadraticBound {g : ℝ → ℝ} (zero : g 0 = 0)
    (bound : ∀ t : ℝ, |t| ≤ 1 → |g t| ≤ 5 * |t| ^ 2) : HasDerivAt g 0 0 := by
  apply hasDerivAt_iff_isLittleO_nhds_zero.mpr
  simp only [zero_add, zero, sub_zero, smul_zero]
  apply IsLittleO.of_bound
  intro ε positive
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one
    (by positivity : 0 < ε / 5))] with t small
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, lt_min_iff] at small
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (bound t small.1.le).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [small.2]) (abs_nonneg t)

theorem oscillatingQuarticDerivative (t : ℝ) :
    HasDerivAt oscillatingQuartic (oscillatingSlope t) t := by
  by_cases zero : t = 0
  · subst t
    rw [show oscillatingSlope 0 = 0 by simp [oscillatingSlope]]
    apply zeroSlopeOfQuadraticBound (by simp [oscillatingQuartic])
    intro s small
    rw [oscillatingQuartic, abs_mul, abs_pow]
    have fourth : |s| ^ 4 ≤ |s| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg _) small (by decide)
    have estimate := mul_le_mul_of_nonneg_left (abs_sin_le_one s⁻¹) (by positivity : 0 ≤ |s| ^ 4)
    nlinarith [sq_nonneg |s|]
  have variableSlope := hasDerivAt_id' t
  have derivative := (variableSlope.pow 4).mul (variableSlope.inv zero).sin
  convert derivative using 1 <;> try rfl
  unfold oscillatingSlope
  norm_num
  field_simp
  ring

theorem oscillatingSlopeDerivative (t : ℝ) :
    HasDerivAt oscillatingSlope (oscillatingSecond t) t := by
  by_cases zero : t = 0
  · subst t
    rw [show oscillatingSecond 0 = 0 by simp [oscillatingSecond]]
    apply zeroSlopeOfQuadraticBound (by simp [oscillatingSlope])
    intro s small
    unfold oscillatingSlope
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have cube : |s| ^ 3 ≤ |s| ^ 2 :=
      pow_le_pow_of_le_one (abs_nonneg _) small (by decide)
    have first := mul_le_mul_of_nonneg_left (abs_sin_le_one s⁻¹)
      (by positivity : 0 ≤ 4 * |s| ^ 3)
    have second := mul_le_mul_of_nonneg_left (abs_cos_le_one s⁻¹) (sq_nonneg |s|)
    linarith
  have variableSlope := hasDerivAt_id' t
  have inverse := variableSlope.inv zero
  have derivative := (((variableSlope.pow 3).const_mul 4).mul inverse.sin).sub
    ((variableSlope.pow 2).mul inverse.cos)
  convert derivative using 1 <;> try rfl
  unfold oscillatingSecond
  norm_num
  field_simp
  ring

-- Choose the phase π/2 + 2πk. Then the sine is one and the
-- cosine is zero, so the second derivative approaches −1.
theorem oscillatingSecondNotContinuous : ¬ ContinuousAt oscillatingSecond 0 := by
  let step := fun k : ℕ => (π / 2 + (k : ℝ) * (2 * π))⁻¹
  have approaching : Tendsto step atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop_add_const_left
    exact Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
  have along : Tendsto (fun k => oscillatingSecond (step k)) atTop (𝓝 (-1)) := by
    have limit := ((approaching.pow 2).const_mul 12).sub_const 1
    norm_num at limit
    apply limit.congr'
    filter_upwards with k
    simp [oscillatingSecond, step, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]
  intro continuous
  have impossible := tendsto_nhds_unique along (continuous.tendsto.comp approaching)
  norm_num [oscillatingSecond] at impossible

end
end Zorich.MathematicalAnalysis2.Chapter10
