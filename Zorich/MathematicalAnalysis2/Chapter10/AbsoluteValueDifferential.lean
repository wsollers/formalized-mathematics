import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAtPoint
import Mathlib.Tactic.Linarith

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology

-- PDF 79:27–28. The continuous real function |x| fails Definition 1
-- at zero. Use (10.31) at opposite increments so the linear terms cancel.
theorem p079_l27 :
    Continuous (fun x : ℝ => |x|) ∧
      ¬ definition_10_3_1 Set.univ (fun x : ℝ => |x|) 0 ℝ := by
  refine ⟨continuous_abs, ?_⟩
  rintro ⟨_, L, α, expansion⟩
  have small := eventually_nhdsWithin_iff.mp (expansion.2.bound (half_pos zero_lt_one))
  obtain ⟨δ, positive, bound⟩ := Metric.eventually_nhds_iff.mp small
  let h := δ / 2
  have pos : 0 < h := half_pos positive
  have within : h < δ := half_lt_self positive
  have remainder (u : ℝ) (length : |u| = h) : α u ≤ h / 2 := by
    have nonzero : u ≠ 0 := abs_pos.mp (length ▸ pos)
    have nearby : dist u 0 < δ := by rwa [Real.dist_eq, sub_zero, length]
    have estimate := bound nearby ⟨nonzero, Set.mem_univ _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, length] at estimate
    linarith [le_abs_self (α u)]
  have right := expansion.1 h (Set.mem_univ _)
  have left := expansion.1 (-h) (Set.mem_univ _)
  simp only [zero_add, abs_zero, sub_zero, abs_neg, abs_of_pos pos, map_neg] at right left
  have smallRight := remainder h (abs_of_pos pos)
  have smallLeft := remainder (-h) ((abs_neg _).trans (abs_of_pos pos))
  linarith

abbrev ContinuousAbsoluteValueWithoutDifferential := p079_l27

end Zorich.MathematicalAnalysis2.Chapter10
