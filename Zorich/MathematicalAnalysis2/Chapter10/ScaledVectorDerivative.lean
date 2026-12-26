import Zorich.MathematicalAnalysis2.Chapter10.DerivativeWithRespectToVector

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set X} {f : X → Y} {x h : X} {v : Y}

-- For the zero vector the numerator vanishes identically.
theorem zeroVectorDerivative (domain : IsOpen U) (member : x ∈ U) :
    definition_10_5_2 U f x 0 0 := by
  refine ⟨domain, member, ?_⟩
  simp only [smul_zero, add_zero, sub_self]
  exact tendsto_const_nhds

-- PDF 98:31–34. Supplied verification of (10.61). For a nonzero c
-- use the parameter s = tc, which still approaches zero through
-- nonzero real numbers, including when c reverses the direction.
theorem formula_10_61 (derivative : definition_10_5_2 U f x h v) (c : ℝ) :
    definition_10_5_2 U f x (c • h) (c • v) := by
  obtain ⟨domain, member, limit⟩ := derivative
  by_cases zero : c = 0
  · rw [zero, zero_smul, zero_smul]
    exact zeroVectorDerivative domain member
  have parameter : Tendsto (fun t : ℝ => t * c) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have approaches : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa only [zero_mul] using approaches.mul_const c, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t nonzero
    exact mul_ne_zero nonzero zero
  refine ⟨domain, member, ((limit.comp parameter).const_smul c).congr' ?_⟩
  filter_upwards with t
  change c • ((t * c)⁻¹ • (f (x + (t * c) • h) - f x)) = _
  rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ zero, one_mul, mul_smul]

theorem scaledVectorDerivativeValue (existsLimit : ∃ v, definition_10_5_2 U f x h v)
    (c : ℝ) :
    ∃ scaled : ∃ w, definition_10_5_2 U f x (c • h) w,
      vectorDerivative scaled = c • vectorDerivative existsLimit := by
  have scaled := formula_10_61 (vectorDerivative_spec existsLimit) c
  exact ⟨⟨_, scaled⟩, uniqueVectorDerivative (vectorDerivative_spec _) scaled⟩

abbrev DerivativeWithRespectToScaledVector := @formula_10_61

end
end Zorich.MathematicalAnalysis2.Chapter10
