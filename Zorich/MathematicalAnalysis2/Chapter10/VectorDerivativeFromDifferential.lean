import Zorich.MathematicalAnalysis2.Chapter10.ScaledVectorDerivative

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set X} {f : X → Y} {x : X}

-- PDF 98:35–40. Supplied verification of (10.62). In (10.31)
-- take the increment th. Its remainder divided by t tends to
-- zero because the ratio of §10.3 is multiplied by the fixed ‖h‖.
theorem formula_10_62 (domain : IsOpen U) (d : definition_10_3_1 U f x ℝ) (h : X) :
    definition_10_5_2 U f x h ((differentialAt d).val h) := by
  obtain ⟨inside, α, expansion, small⟩ := differentialAt_spec d
  have member : x ∈ U := interior_subset inside
  by_cases zero : h = 0
  · rw [zero, map_zero]
    exact zeroVectorDerivative domain member
  have steps := smallVectorStepsInDomain domain member h
  have along : Tendsto (fun t : ℝ => t • h) (𝓝[≠] 0) (𝓝[admissibleIncrements U x] 0) := by
    have parameter : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa only [zero_smul] using parameter.smul_const h, ?_⟩
    filter_upwards [self_mem_nhdsWithin, steps] with t away admissible
    exact ⟨smul_ne_zero (show t ≠ 0 from away) zero, admissible⟩
  have ratio := ((p078_l49 U x α).mp small).comp along
  have error : Tendsto (fun t : ℝ => ‖α (t • h)‖ * ‖t • h‖⁻¹ * ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using ratio.mul_const ‖h‖
  refine ⟨domain, member, tendsto_iff_dist_tendsto_zero.mpr (error.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin, steps] with t away admissible
  have scalar : t ≠ 0 := away
  have direction : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr zero
  rw [expansion _ admissible, map_smul, smul_add, inv_smul_smul₀ scalar,
    dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul, norm_inv]
  field_simp

abbrev VectorDerivativeByEvaluation := @formula_10_62

end
end Zorich.MathematicalAnalysis2.Chapter10
