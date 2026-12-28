import Zorich.MathematicalAnalysis2.Chapter10.FirstCycloidArch

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 111:28–30. Intersect the ray through P₁ with the unit
-- cycloid. Near zero the secant is steeper than this ray.
-- At the end of the first arch the depth returns to zero.
theorem firstArchCandidate {x y : ℝ} (down : 0 < x) (across : 0 < y) :
    ∃ t ∈ Ioo 0 (2 * π), ∃ a : ℝ, 0 < a ∧ descentCycloid a t = (x, y) := by
  obtain ⟨u, positive, small⟩ := exists_between (lt_min pi_pos (div_pos across down))
  obtain ⟨early, low⟩ := lt_min_iff.mp small
  obtain ⟨depth, _, bound⟩ := cycloidSecantEstimate positive early
  let crossing := fun t => x * (t - sin t) - y * (1 - cos t)
  have continuous : Continuous crossing := by unfold crossing; fun_prop
  have left : crossing u < 0 := by
    have below := (div_lt_div_iff₀ depth down).mp (bound.trans_lt low)
    rw [mul_comm] at below
    exact sub_neg.mpr below
  have right : 0 < crossing (2 * π) := by
    simp only [crossing, sin_two_pi, cos_two_pi, sub_self, sub_zero, mul_zero]
    positivity
  obtain ⟨t, between, equation⟩ := intermediate_value_Ioo
    (by linarith [pi_pos] : u ≤ 2 * π) continuous.continuousOn
    (show 0 ∈ Ioo (crossing u) (crossing (2 * π)) from ⟨left, right⟩)
  have inside : t ∈ Ioo 0 (2 * π) := ⟨positive.trans between.1, between.2⟩
  have nonzero := firstArchDepthPositive inside
  exact ⟨t, inside, x / (1 - cos t), div_pos down nonzero,
    (cycloidEndpointCriterion down).mpr ⟨nonzero.ne', rfl, sub_eq_zero.mp equation⟩⟩

theorem cycloidEndpointRatio {x y a t : ℝ} (down : 0 < x)
    (endpoint : descentCycloid a t = (x, y)) : cycloidRatio t = y / x := by
  obtain ⟨nonzero, _, equation⟩ := (cycloidEndpointCriterion down).mp endpoint
  rw [cycloidRatio, div_eq_div_iff nonzero down.ne', mul_comm]
  exact equation

theorem firstArchUnique {x y a b t u : ℝ} (down : 0 < x)
    (early : t ∈ Ioo 0 (2 * π)) (other : u ∈ Ioo 0 (2 * π))
    (first : descentCycloid a t = (x, y)) (second : descentCycloid b u = (x, y)) :
    a = b ∧ t = u := by
  have same := cycloidRatioIncreasing.injOn early other
    ((cycloidEndpointRatio down first).trans (cycloidEndpointRatio down second).symm)
  have scale := ((cycloidEndpointCriterion down).mp first).2.1
  have scale' := ((cycloidEndpointCriterion down).mp second).2.1
  rw [same] at scale
  exact ⟨scale.trans scale'.symm, same⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
