import Zorich.MathematicalAnalysis2.Chapter10.DerivativeWithRespectToVector
import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U : Set X} {f : X → Y} {x h : X} {v : Y}

-- PDF 98:47–50. As in §10.3 the result is a vector based at f(x).
-- Differentiate along h with that base point held fixed.
theorem attachedVectorDerivative (derivative : definition_10_5_2 U f x h v) :
    Tendsto (fun t : ℝ => attachVector ℝ Y (f x) (t⁻¹ • (f (x + t • h) - f x)))
      (𝓝[≠] 0) (𝓝 (attachVector ℝ Y (f x) v)) :=
  ((attachVector ℝ Y (f x)).continuous.tendsto v).comp derivative.2.2

-- PDF 98:50–54. In (10.64), (L ∘ Dₕf)(x) means applying L to
-- the vector at x. Continuity passes L through the limit, while
-- linearity carries each quotient to the quotient of L ∘ f.
theorem formula_10_64 (L : continuousLinearSubspace ℝ Y Z)
    (derivative : definition_10_5_2 U f x h v) :
    definition_10_5_2 U (L.val ∘ f) x h (L.val v) := by
  obtain ⟨domain, member, limit⟩ := derivative
  have continuous : Continuous L.val := L.property
  refine ⟨domain, member, ((continuous.tendsto v).comp limit).congr' ?_⟩
  filter_upwards with t
  simp only [Function.comp_apply, map_smul, map_sub]

-- Form the composition on precisely the domain where Dₕf exists.
def directionalMapping (U : Set X) (f : X → Y) (h : X) :
    {z : X // ∃ y, definition_10_5_2 U f z h y} → Y :=
  fun z => vectorDerivative z.property

theorem composeDirectionalValues (L : continuousLinearSubspace ℝ Y Z)
    (point : {z : X // ∃ y, definition_10_5_2 U f z h y}) :
    definition_10_5_2 U (L.val ∘ f) point.val h ((L.val ∘ directionalMapping U f h) point) :=
  formula_10_64 L (vectorDerivative_spec point.property)

abbrev DirectionalDerivativeOfLinearComposition := @formula_10_64

end
end Zorich.MathematicalAnalysis2.Chapter10
