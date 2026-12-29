import Zorich.MathematicalAnalysis2.Chapter10.RisingDistanceCorrection
import Zorich.MathematicalAnalysis2.Chapter10.FreeFallDistance

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

-- PDF 113:23–24. Supplied solution of §10.6.4 Problem 6(b).
-- At a fixed positive horizontal separation B the time is
-- √(2πB/g) − √(2X/g) + o(√X) as the drop X decreases to zero.
-- On the vertical through P₀ the time is exactly √(2X/g).
theorem exercise_10_6_6_b {g B : ℝ} (gravity : 0 < g) (separation : 0 ≤ B) :
    Tendsto (fun X : ℝ => brachistochroneDistance g X B) (𝓝[>] 0)
      (𝓝 (√(2 * π * B / g))) ∧
    (0 < B → Tendsto (fun X : ℝ =>
      (√(2 * π * B / g) - brachistochroneDistance g X B) / √(2 * X / g))
        (𝓝[>] 0) (𝓝 1)) ∧
    (B = 0 → ∀ X : ℝ, 0 < X → brachistochroneDistance g X B = √(2 * X / g)) := by
  refine ⟨?_, risingDistanceCorrection gravity, ?_⟩
  · rcases separation.eq_or_lt with vertical | across
    · subst B
      have continuous : Continuous (fun X : ℝ => √(2 * X / g)) := by fun_prop
      have limit := (continuous.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      simp only [mul_zero, zero_div, sqrt_zero] at limit ⊢
      apply limit.congr'
      filter_upwards [self_mem_nhdsWithin] with X down
      exact (freeFallDistance gravity down).symm
    exact risingDistanceLimit gravity across
  · rintro rfl X down
    exact freeFallDistance gravity down

abbrev BrachistochroneTimeNearEqualHeights := @exercise_10_6_6_b

end
end Zorich.MathematicalAnalysis2.Chapter10
