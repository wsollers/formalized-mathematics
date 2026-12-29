import Zorich.MathematicalAnalysis2.Chapter10.RisingEndpointTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g B : ℝ}

-- PDF 113:23–24. For fixed positive separation the limiting
-- time is that of a full arch with radius B/(2π).
theorem fullArchTime (gravity : 0 < g) (across : 0 < B) :
    risingArchTime g B (2 * π) = √(2 * π * B / g) := by
  rw [risingArchTime, cycloidTimeFactor, sin_two_pi, sub_zero]
  calc
    _ = √((2 * π) ^ 2) * √(B / (2 * π) / g) := by rw [sqrt_sq (by positivity)]
    _ = _ := by
      rw [← sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp

theorem risingDistanceLimit (gravity : 0 < g) (across : 0 < B) :
    Tendsto (fun X : ℝ => brachistochroneDistance g X B) (𝓝[>] 0)
      (𝓝 (√(2 * π * B / g))) := by
  rw [← fullArchTime gravity across]
  have arrival := (risingTimeDerivatives gravity across).1.continuousAt
  apply (arrival.tendsto.comp ((risingAngleLimit across).mono_right nhdsWithin_le_nhds)).congr'
  filter_upwards [self_mem_nhdsWithin] with X down
  exact (risingTimeFormulas gravity across down).1

-- Divide the secant slopes for elapsed time and √(2X/g).
-- At 2π their derivatives are opposite and nonzero.
theorem risingDistanceCorrection (gravity : 0 < g) (across : 0 < B) :
    Tendsto (fun X : ℝ => (√(2 * π * B / g) - brachistochroneDistance g X B) /
      √(2 * X / g)) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨arrival, drop⟩ := risingTimeDerivatives gravity across
  have positive : 0 < cycloidTimeFactor g B (2 * π) := by
    rw [cycloidTimeFactor, sin_two_pi, sub_zero]
    positivity
  have lower := (neg_ne_zero.mpr positive.ne')
  have ratio := (arrival.tendsto_slope.neg.div drop.tendsto_slope lower).comp
    (risingAngleLimit across)
  rw [div_self lower] at ratio
  apply ratio.congr'
  filter_upwards [self_mem_nhdsWithin] with X down
  obtain ⟨time, depth⟩ := risingTimeFormulas gravity across down
  have different := (risingAngleSpec across down).1.2.ne
  have zero : risingDropTime g B (2 * π) = 0 := by simp [risingDropTime]
  simp only [Function.comp_apply, Pi.div_apply, slope_def_field,
    time, depth, fullArchTime gravity across, zero, sub_zero]
  rw [← neg_div, neg_sub, div_div_div_cancel_right₀ (sub_ne_zero.mpr different)]

end
end Zorich.MathematicalAnalysis2.Chapter10
