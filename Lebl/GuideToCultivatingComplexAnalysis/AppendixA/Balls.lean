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

/-- Example A.2.2. Separate the two inequalities for the absolute
difference to obtain the interval endpoints. Lebl uses positive
radii. The same calculation works for all real radii. -/
theorem example_A_2_2 (center radius : ℝ) :
    Metric.ball center radius = Set.Ioo (center - radius) (center + radius) ∧
    Metric.closedBall center radius = Set.Icc (center - radius) (center + radius) := by
  constructor
  · ext y
    rw [Metric.mem_ball, dist_comm, Real.dist_eq, abs_lt, neg_lt_sub_iff_lt_add,
      sub_lt_comm, add_comm radius center, and_comm, Set.mem_Ioo]
  · ext y
    rw [Metric.mem_closedBall, dist_comm, Real.dist_eq, abs_le, neg_le_sub_iff_le_add,
      sub_le_comm, and_comm, Set.mem_Icc]
abbrev SymmetricIntervals := @example_A_2_2 -- 237:16-19

end Lebl.GuideToCultivatingComplexAnalysis.AppendixA
