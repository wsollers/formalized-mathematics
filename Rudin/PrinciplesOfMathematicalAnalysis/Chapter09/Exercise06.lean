import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.PartialExamples

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

def exercise_9_6_ratio (p : ℝ × ℝ) := p.1 * p.2 / (p.1 ^ 2 + p.2 ^ 2)
noncomputable abbrev ProductRatio := @exercise_9_6_ratio

theorem exercise_9_6 :
    (¬ ContinuousAt exercise_9_6_ratio (0,0)) ∧
    ∀ x y : ℝ, DifferentiableAt ℝ (fun t => exercise_9_6_ratio (t,y)) x ∧
      DifferentiableAt ℝ (fun t => exercise_9_6_ratio (x,t)) y := by
  constructor
  · intro h
    have c : Tendsto (fun t : ℝ => (t,t)) (𝓝[≠] 0) (𝓝 (0,0)) :=
      (continuous_id.prodMk continuous_id).continuousAt.mono_left nhdsWithin_le_nhds
    have e : (fun t => exercise_9_6_ratio (t,t)) =ᶠ[𝓝[≠] (0:ℝ)] fun _ => 1/2 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      change t*t/(t^2+t^2) = 1/2
      have hn : 0 < t^2+t^2 := by positivity
      field_simp
      <;> ring
    have bad := tendsto_nhds_unique ((h.tendsto.comp c).congr' e) tendsto_const_nhds
    norm_num [exercise_9_6_ratio] at bad
  intro x y
  constructor
  · by_cases h : y = 0
    · simp [h, exercise_9_6_ratio]
    have p : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    unfold exercise_9_6_ratio
    fun_prop
  · by_cases h : x = 0
    · simp [h, exercise_9_6_ratio]
    have p : x ^ 2 + y ^ 2 ≠ 0 := by positivity
    unfold exercise_9_6_ratio
    fun_prop
noncomputable abbrev DiscontinuousRatio := @exercise_9_6

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
