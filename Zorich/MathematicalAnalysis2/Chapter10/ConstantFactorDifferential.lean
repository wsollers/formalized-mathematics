import Zorich.MathematicalAnalysis2.Chapter10.LinearPostcomposition

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 81:35–36. In Example 3 take the outer linear transformation
-- on the real line to be multiplication by the constant c.
theorem p081_l35 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {f : X → ℝ} {x : X} (openU : IsOpen U)
    (first : definition_10_3_1 U f x ℝ) (c : ℝ) :
    ∃ d : definition_10_3_1 U (fun u => c * f u) x ℝ,
      differentialAt d = c • differentialAt first := by
  let scaling : continuousLinearSubspace ℝ ℝ ℝ :=
    ⟨c • LinearMap.id, show Continuous (fun t : ℝ => c * t) from
      continuous_const.mul continuous_id⟩
  obtain ⟨d, linearPart⟩ := example_10_3_3 openU first scaling
  exact ⟨d, linearPart⟩

abbrev DifferentialOfConstantMultiple := @p081_l35

end Zorich.MathematicalAnalysis2.Chapter10
