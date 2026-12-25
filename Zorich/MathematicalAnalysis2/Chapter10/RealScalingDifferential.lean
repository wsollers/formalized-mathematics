import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 81:22–24. Multiplication by a takes x to ax. Its tangent map
-- takes the displacement h based at x to ah based at ax.
theorem p081_l22 (a x : ℝ) :
    ∃ d : definition_10_3_1 Set.univ (fun t => a * t) x ℝ, ∀ h : ℝ,
      (attachedLinearMap x (a * x) (differentialAt d)).val (attachVector ℝ ℝ x h) =
        attachVector ℝ ℝ (a * x) (a * h) := by
  let scaling : continuousLinearSubspace ℝ ℝ ℝ :=
    ⟨a • LinearMap.id, show Continuous (fun t : ℝ => a * t) from
      continuous_const.mul continuous_id⟩
  obtain ⟨d, linearPart⟩ := example_10_3_2 scaling x
  refine ⟨d, fun h => ?_⟩
  have tangent := p081_l07 d h
  rw [linearPart] at tangent ⊢
  exact tangent

abbrev TangentMappingOfRealScaling := @p081_l22

end Zorich.MathematicalAnalysis2.Chapter10
