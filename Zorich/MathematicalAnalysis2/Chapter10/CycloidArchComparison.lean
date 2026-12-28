import Zorich.MathematicalAnalysis2.Chapter10.CycloidTransitTime

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 111:28–30. If a later arch reaches (x,y), then y ≥ πx.
-- Also its squared time multiplied by g is at least 2πy.
-- Both estimates follow from |sin(u − 2π)| ≤ u − 2π.
theorem laterCycloidBounds {x y b u : ℝ} (scale : 0 < b) (late : 2 * π ≤ u)
    (endpoint : descentCycloid b u = (x, y)) :
    π * x ≤ y ∧ 2 * π * y ≤ b * u ^ 2 := by
  have sine : |sin u| ≤ u - 2 * π := by
    have estimate := abs_sin_le_abs (x := u - 2 * π)
    rwa [sin_sub_two_pi, abs_of_nonneg (sub_nonneg.mpr late)] at estimate
  obtain ⟨lower, upper⟩ := abs_le.mp sine
  have first : π * (1 - cos u) ≤ u - sin u := by
    nlinarith [mul_nonneg pi_pos.le (by linarith [neg_one_le_cos u] : 0 ≤ 1 + cos u)]
  have second : 2 * π * (u - sin u) ≤ u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left lower pi_pos.le, sq_nonneg (u - 2 * π)]
  simp only [descentCycloid, Prod.mk.injEq] at endpoint
  rw [← endpoint.1, ← endpoint.2, mul_left_comm π, mul_left_comm (2 * π)]
  exact ⟨mul_le_mul_of_nonneg_left first scale.le, mul_le_mul_of_nonneg_left second scale.le⟩

-- In that case the first-arch candidate lies past its greatest
-- depth, where sin t < 0. Its squared time times g is strictly
-- less than 2πy, so the first arch takes less time.
theorem firstCycloidBound {x y a t : ℝ} (down : 0 < x) (far : π * x ≤ y)
    (scale : 0 < a) (early : t ∈ Ioo 0 (2 * π))
    (endpoint : descentCycloid a t = (x, y)) :
    a * t ^ 2 < 2 * π * y := by
  have beyond : π < t := by
    by_contra! small
    have compare := cycloidRatioIncreasing.monotoneOn early
      (show π ∈ Ioo 0 (2 * π) by constructor <;> linarith [pi_pos]) small
    rw [cycloidEndpointRatio down endpoint, cycloidRatio, sin_pi, cos_pi] at compare
    have lower := (le_div_iff₀ down).mpr far
    linarith [pi_pos]
  have negative : sin t < 0 := by
    have sign := sin_neg_of_neg_of_neg_pi_lt (x := t - 2 * π)
      (by linarith [early.2]) (by linarith)
    rwa [sin_sub_two_pi] at sign
  have estimate : t ^ 2 < 2 * π * (t - sin t) := by
    nlinarith [mul_lt_mul_of_pos_left early.2 early.1, mul_neg_of_pos_of_neg pi_pos negative]
  have displacement : a * (t - sin t) = y := congrArg Prod.snd endpoint
  rw [← displacement, mul_left_comm (2 * π)]
  exact mul_lt_mul_of_pos_left estimate scale

theorem firstArchFaster {g x y a b t u : ℝ} (gravity : 0 < g) (down : 0 < x)
    (firstScale : 0 < a) (secondScale : 0 < b) (early : t ∈ Ioo 0 (2 * π)) (late : 2 * π ≤ u)
    (first : descentCycloid a t = (x, y)) (second : descentCycloid b u = (x, y)) :
    cycloidTransitTime g a t < cycloidTransitTime g b u := by
  obtain ⟨far, lower⟩ := laterCycloidBounds secondScale late second
  have upper := firstCycloidBound down far firstScale early first
  have comparison := upper.trans_le lower
  rw [← cycloidTimeSquare gravity firstScale, ← cycloidTimeSquare gravity secondScale] at comparison
  have positive : 0 < cycloidTransitTime g b u := by
    rw [cycloidTransitTime_eq gravity secondScale]
    have later : 0 < u := lt_of_lt_of_le (by positivity) late
    positivity
  nlinarith [(mul_lt_mul_iff_right₀ gravity).mp comparison]

end
end Zorich.MathematicalAnalysis2.Chapter10
