import Zorich.MathematicalAnalysis2.Chapter10.FirstArchEndpoint

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter MeasureTheory

-- PDF 111:28–30. Divide arc length by the speed from (10.83),
-- as in (10.85), now using the parameter of (10.92).
def cycloidTimeDensity (g a t : ℝ) : ℝ :=
  √((deriv (cycloidDepth a) t) ^ 2 + (deriv (cycloidHorizontal a 0) t) ^ 2) /
    √(2 * g * cycloidDepth a t)

def cycloidTransitTime (g a T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cycloidTimeDensity g a t

theorem cycloidDensityAtPositiveDepth {g a t : ℝ} (gravity : 0 < g) (scale : 0 < a)
    (positive : 0 < cycloidDepth a t) : cycloidTimeDensity g a t = √(a / g) := by
  have vertical : HasDerivAt (cycloidDepth a) (a * sin t) t := by
    have derivative := ((hasDerivAt_cos t).const_sub 1).const_mul a
    rw [neg_neg] at derivative
    exact derivative
  have horizontal : HasDerivAt (cycloidHorizontal a 0) (a * (1 - cos t)) t :=
    ((((hasDerivAt_id' t).sub (hasDerivAt_sin t)).const_mul a).add_const 0)
  have square : (a * sin t) ^ 2 + (a * (1 - cos t)) ^ 2 = 2 * a * cycloidDepth a t := by
    unfold cycloidDepth
    linear_combination a ^ 2 * sin_sq_add_cos_sq t
  rw [cycloidTimeDensity, vertical.deriv, horizontal.deriv, square,
    ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

-- The zero-depth parameters form a countable set of cusps.
-- The value of the totalized quotient there does not change
-- the integral, even on an arc containing several cusps.
theorem cycloidTransitTime_eq {g a : ℝ} (gravity : 0 < g) (scale : 0 < a) (T : ℝ) :
    cycloidTransitTime g a T = T * √(a / g) := by
  have cusps : ∀ᵐ t : ℝ, cycloidDepth a t ≠ 0 := by
    apply ae_iff.mpr
    apply measure_mono_null _ ((countable_range (fun k : ℤ => (k : ℝ) * (2 * π))).measure_zero volume)
    intro t member
    obtain ⟨k, value⟩ := (cycloidDepthZero scale.ne' t).mp (not_not.mp member)
    exact ⟨k, value.symm⟩
  calc
    _ = ∫ _ in (0 : ℝ)..T, √(a / g) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [cusps] with t nonzero _
      have nonnegative : 0 ≤ cycloidDepth a t :=
        mul_nonneg scale.le (sub_nonneg.mpr (cos_le_one _))
      exact cycloidDensityAtPositiveDepth gravity scale (lt_of_le_of_ne nonnegative nonzero.symm)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

theorem cycloidTimeSquare {g a : ℝ} (gravity : 0 < g) (scale : 0 < a) (T : ℝ) :
    g * cycloidTransitTime g a T ^ 2 = a * T ^ 2 := by
  rw [cycloidTransitTime_eq gravity scale, mul_pow, sq_sqrt (by positivity)]
  field_simp

end
end Zorich.MathematicalAnalysis2.Chapter10
