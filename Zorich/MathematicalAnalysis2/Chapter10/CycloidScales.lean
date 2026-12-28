import Zorich.MathematicalAnalysis2.Chapter10.CycloidEndpoint

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:26–27. Take the ray through (2,3π). On the unit
-- cycloid the signed crossing function is negative at π and
-- positive at 2π. The ray therefore meets the first arch.
theorem cycloidRayCrossing :
    ∃ t ∈ Ioo Real.pi (2 * Real.pi),
      2 * (t - Real.sin t) = 3 * Real.pi * (1 - Real.cos t) := by
  let crossing := fun t => 2 * (t - Real.sin t) - 3 * Real.pi * (1 - Real.cos t)
  have continuous : Continuous crossing := by
    unfold crossing
    fun_prop
  have left : crossing Real.pi < 0 := by
    unfold crossing
    rw [Real.sin_pi, Real.cos_pi]
    linarith [Real.pi_pos]
  have right : 0 < crossing (2 * Real.pi) := by
    unfold crossing
    rw [Real.sin_two_pi, Real.cos_two_pi]
    linarith [Real.pi_pos]
  obtain ⟨t, inside, value⟩ := intermediate_value_Ioo
    (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi) continuous.continuousOn
    (show 0 ∈ Ioo (crossing Real.pi) (crossing (2 * Real.pi)) from ⟨left, right⟩)
  exact ⟨t, inside, sub_eq_zero.mp value⟩

-- Beyond the deepest point of the first arch, the depth on
-- the unit cycloid is strictly between zero and two.
theorem firstArchDepth {t : ℝ} (inside : t ∈ Ioo Real.pi (2 * Real.pi)) :
    0 < 1 - Real.cos t ∧ 1 - Real.cos t < 2 := by
  have offset : t - Real.pi ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨sub_pos.mpr inside.1, by linarith [inside.2]⟩
  have member := Ioo_subset_Icc_self offset
  have upper := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) member offset.1
  have lower := Real.strictAntiOn_cos member (right_mem_Icc.mpr Real.pi_pos.le) offset.2
  rw [Real.cos_zero, Real.cos_sub_pi] at upper
  rw [Real.cos_pi, Real.cos_sub_pi] at lower
  constructor <;> linarith

-- The second arch at unit scale already passes through (2,3π)
-- at t = 3π. Rescale the earlier crossing to reach that same
-- point. Both cycloids start at the origin.
theorem p111_l26 :
    descentCycloid 1 0 = (0, 0) ∧
    descentCycloid 1 (3 * Real.pi) = (2, 3 * Real.pi) ∧
    ∃ a : ℝ, 1 < a ∧ descentCycloid a 0 = (0, 0) ∧
      ∃ t ∈ Ioo Real.pi (2 * Real.pi), descentCycloid a t = (2, 3 * Real.pi) := by
  obtain ⟨t, inside, equation⟩ := cycloidRayCrossing
  obtain ⟨positive, below⟩ := firstArchDepth inside
  let a := 2 / (1 - Real.cos t)
  have larger : 1 < a := (one_lt_div positive).mpr below
  refine ⟨?_, ?_, a, larger, ?_, t, inside, ?_⟩
  · simp [descentCycloid]
  · rw [descentCycloid, show 3 * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]
    norm_num
  · simp [descentCycloid]
  exact (cycloidEndpointCriterion (by norm_num : (0 : ℝ) < 2)).mpr
    ⟨positive.ne', rfl, equation⟩

abbrev NonuniqueCycloidScales := p111_l26

end
end Zorich.MathematicalAnalysis2.Chapter10
