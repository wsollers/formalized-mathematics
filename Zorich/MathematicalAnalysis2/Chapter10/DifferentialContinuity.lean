import Zorich.MathematicalAnalysis2.Chapter10.DifferentialAtPoint

namespace Zorich.MathematicalAnalysis2.Chapter10
open Filter Topology

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {E : Set X} {f : X → Y} {x : X}

-- In (10.31) the remainder is zero at zero. The estimate for
-- nonzero increments with tolerance one then holds on a whole neighborhood.
private theorem remainderTendsToZero {L : continuousLinearSubspace K X Y} {α : X → Y}
    (inside : x ∈ interior E) (expansion : formula_10_31 E f x L α) :
    Tendsto α (𝓝 0) (𝓝 0) := by
  have zero : α 0 = 0 := by
    have equation := expansion.1 0 (by rw [add_zero]; exact interior_subset inside)
    simpa only [add_zero, sub_self, map_zero, zero_add] using equation.symm
  have translated : Tendsto (fun h => x + h) (𝓝 0) (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
      (show Tendsto (fun h : X => h) (𝓝 0) (𝓝 0) from tendsto_id)
  have nearby := translated.eventually (mem_interior_iff_mem_nhds.mp inside)
  have bound := eventually_nhdsWithin_iff.mp (expansion.2.bound zero_lt_one)
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [nearby, bound, Metric.ball_mem_nhds (0 : X) positive] with h member estimate small
  rw [dist_zero_right]
  by_cases vanishes : h = 0
  · rwa [vanishes, zero, norm_zero]
  have controlled := estimate ⟨vanishes, member⟩
  rw [one_mul] at controlled
  exact controlled.trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using small)

-- PDF 79:24–26. The linear part is continuous at zero. Adding the
-- remainder therefore gives an increment that tends to zero.
theorem p079_l24 (differentiable : definition_10_3_1 E f x K) : ContinuousAt f x := by
  obtain ⟨inside, L, α, expansion⟩ := differentiable
  have linear : Tendsto L.val (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (show Continuous L.val from L.property).tendsto 0
  have increment : Tendsto (fun h => L.val h + α h) (𝓝 0) (𝓝 0) := by
    simpa only [add_zero] using linear.add (remainderTendsToZero inside expansion)
  have difference : Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) := by
    have identity : Tendsto (fun y => y) (𝓝 x) (𝓝 x) := tendsto_id
    simpa only [sub_self] using identity.sub_const x
  have limit := (increment.comp difference).add_const (f x)
  rw [zero_add] at limit
  apply limit.congr'
  filter_upwards [mem_interior_iff_mem_nhds.mp inside] with y member
  have equation := expansion.1 (y - x) (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at equation
  exact (sub_eq_iff_eq_add.mp equation).symm

abbrev DifferentiableImpliesContinuous := @p079_l24

end Zorich.MathematicalAnalysis2.Chapter10
