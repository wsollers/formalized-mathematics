import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy

namespace Zorich.MathematicalAnalysis2.Chapter09
open Set Filter Topology

variable {X : Type*} [MetricSpace X]

-- PDF 38:10–12. Shift the threshold by one for the strict tails.
theorem definition_9_5_1 (x : ℕ → X) :
    CauchySeq x ↔ ∀ ε > 0, ∃ N, ∀ m > N, ∀ n > N, dist (x m) (x n) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro cauchy ε positive
    obtain ⟨N,small⟩ := cauchy ε positive
    exact ⟨N,fun m hm n hn => small m hm.le n hn.le⟩
  intro cauchy ε positive
  obtain ⟨N,small⟩ := cauchy ε positive
  exact ⟨N+1,fun m hm n hn => small m hm n hn⟩

-- PDF 38:13–17. The book places the proposed limit first.
theorem definition_9_5_2 (x : ℕ → X) (a : X) :
    Tendsto x atTop (𝓝 a) ↔ Tendsto (fun n => dist a (x n)) atTop (𝓝 0) := by
  simp_rw [dist_comm a]
  exact tendsto_iff_dist_tendsto_zero

def p038_l17 (x : ℕ → X) := ∃ a, Tendsto x atTop (𝓝 a)

-- PDF 38:19–20. Definition 3 is sequential. To relate it to
-- CompleteSpace, choose one point from each of a Cauchy filter's
-- sets of successively smaller diameter. Two such sets intersect,
-- so their chosen points are eventually close to one another.
theorem definition_9_5_3 (X : Type*) [MetricSpace X] :
    CompleteSpace X ↔ ∀ x : ℕ → X, CauchySeq x → p038_l17 x := by
  constructor
  · intro complete x fundamental
    exact complete.complete fundamental
  intro sequential
  constructor
  intro filter cauchy
  obtain ⟨nonempty, smallSets⟩ := Metric.cauchy_iff.mp cauchy
  let radius := fun n : ℕ => (1 : ℝ) / (n + 1)
  have shrinking : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have positive (n : ℕ) : 0 < radius n := by
    unfold radius
    positivity
  choose S frequent diameter using fun n => smallSets (radius n) (positive n)
  choose x member using fun n => Filter.nonempty_of_mem (frequent n)
  have fundamental : CauchySeq x := by
    apply (definition_9_5_1 x).mpr
    intro ε tolerance
    obtain ⟨N, tail⟩ := eventually_atTop.1 (shrinking.eventually (gt_mem_nhds (half_pos tolerance)))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨z, left, right⟩ := Filter.nonempty_of_mem (inter_mem (frequent m) (frequent n))
    have first := (diameter m _ (member m) z left).trans (tail m hm.le)
    have second := (diameter n z right _ (member n)).trans (tail n hn.le)
    have close := add_lt_add first second
    rw [add_halves] at close
    exact (dist_triangle _ z _).trans_lt close
  -- A sufficiently small set lies in the prescribed ball about
  -- the limit because its chosen point is already in the half ball.
  obtain ⟨a, limit⟩ := sequential x fundamental
  refine ⟨a, ?_⟩
  intro U neighborhood
  obtain ⟨ε, tolerance, inside⟩ := Metric.mem_nhds_iff.mp neighborhood
  obtain ⟨n, small, close⟩ := ((shrinking.eventually (gt_mem_nhds (half_pos tolerance))).and
    (limit.eventually (Metric.ball_mem_nhds a (half_pos tolerance)))).exists
  apply mem_of_superset (frequent n)
  intro z hz
  apply inside
  have bound := add_lt_add ((diameter n z hz _ (member n)).trans small) (Metric.mem_ball.mp close)
  rw [add_halves] at bound
  exact (dist_triangle z (x n) a).trans_lt bound

abbrev FundamentalMetricSequence := @definition_9_5_1
abbrev DistanceFromLimit := @definition_9_5_2
abbrev ConvergentMetricSequence := @p038_l17
abbrev CompleteMetricSpace := @definition_9_5_3

end Zorich.MathematicalAnalysis2.Chapter09
