import Zorich.MathematicalAnalysis2.Chapter10.PartialDifferential
import Zorich.MathematicalAnalysis2.Chapter10.ConstantDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology
local notation "Plane" => PiLp 2 (fun _ : Fin 2 => ℝ)

-- PDF 88:36–38. The numerical example takes value zero on both
-- coordinate axes and value one at every other point.
def offAxes (x : Plane) : ℝ := if x 0 * x 1 = 0 then 0 else 1

private theorem constantOnAxis (i : Fin 2) (u : ℝ) :
    definition_10_3_3 offAxes 0 i u = 0 := by
  fin_cases i <;> simp [definition_10_3_3, coordinateSlice, offAxes]

-- On the diagonal, every nonzero point has value one. At the origin
-- the value is zero, so continuity would give two different limits.
private theorem discontinuousAtOrigin : ¬ ContinuousAt offAxes 0 := by
  let direction : Plane := WithLp.toLp 2 ![1, 1]
  have diagonal : Tendsto (fun t : ℝ => t • direction) (𝓝[≠] 0) (𝓝 0) := by
    have continuous : Continuous (fun t : ℝ => t • direction) :=
      continuous_id.smul continuous_const
    simpa only [zero_smul] using (continuous.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  intro continuous
  have limit := continuous.tendsto.comp diagonal
  have constant : Tendsto (offAxes ∘ fun t : ℝ => t • direction) (𝓝[≠] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t nonzero
    have ne : t ≠ 0 := nonzero
    simp [offAxes, direction, ne]
  have impossible := tendsto_nhds_unique limit constant
  simp [offAxes] at impossible

theorem p088_l36 :
    (∀ i, ∃ part : definition_10_3_1 (partialDomain Set.univ (0 : Plane) i)
        (definition_10_3_3 offAxes 0 i) 0 ℝ, definition_10_3_4 part = 0) ∧
    ¬ definition_10_3_1 Set.univ offAxes 0 ℝ := by
  constructor
  · intro i
    exact example_10_3_1 ℝ (f := definition_10_3_3 offAxes 0 i) (y₀ := 0)
      (by simp [partialDomain]) (fun u _ => constantOnAxis i u)
  exact fun d => discontinuousAtOrigin (p079_l24 d)

abbrev PartialDerivativesDoNotSuffice := p088_l36

end
end Zorich.MathematicalAnalysis2.Chapter10
