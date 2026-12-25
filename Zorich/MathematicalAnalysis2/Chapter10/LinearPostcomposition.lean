import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- PDF 81:30–34. Example 2 identifies the differential of A at f(x)
-- with A itself. Substitute it into the chain rule.
theorem example_10_3_3 {U : Set X} {f : X → Y} {x : X}
    (openU : IsOpen U) (first : definition_10_3_1 U f x K)
    (A : continuousLinearSubspace K Y Z) :
    ∃ d : definition_10_3_1 U (A.val ∘ f) x K,
      differentialAt d = composeContinuousLinear A (differentialAt first) := by
  obtain ⟨second, linearPart⟩ := example_10_3_2 A (f x)
  have image : Set.MapsTo f U Set.univ := fun _ _ => Set.mem_univ _
  obtain ⟨d, chain⟩ :=
    p080_l10 openU isOpen_univ image (interior_subset first.1) first second
  rw [linearPart] at chain
  exact ⟨d, chain⟩

abbrev DifferentialOfLinearPostcomposition := @example_10_3_3

end Zorich.MathematicalAnalysis2.Chapter10
