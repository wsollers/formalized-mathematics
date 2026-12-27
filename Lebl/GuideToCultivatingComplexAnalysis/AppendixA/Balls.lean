import Mathlib.Topology.MetricSpace.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixA

variable {X : Type*} [MetricSpace X]

/-- Definition A.2.1. Lebl takes positive radii and writes the
center first in each distance. Metric symmetry converts Mathlib's
membership tests to that convention. -/
theorem definition_A_2_1 {radius : ℝ} (center : X) (_positive : 0 < radius) :
    Metric.ball center radius = {y | dist center y < radius} ∧
    Metric.closedBall center radius = {y | dist center y ≤ radius} := by
  constructor
  · ext y
    rw [Metric.mem_ball, Set.mem_setOf_eq, dist_comm y center]
  · ext y
    rw [Metric.mem_closedBall, Set.mem_setOf_eq, dist_comm y center]
abbrev TwoKindsOfBalls := @definition_A_2_1 -- 237:5-15

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
