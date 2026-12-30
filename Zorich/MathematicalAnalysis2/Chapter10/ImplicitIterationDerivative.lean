import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFixedPoint
import Zorich.MathematicalAnalysis2.Chapter10.LinearPostcomposition

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

-- PDF 115:7–14. Keep x fixed. Differentiate the slice of F
-- from (10.93), then apply the chain rule with the continuous
-- linear inverse at the origin. This inverse is independent of y.
theorem implicitCorrectionDerivative (data : ImplicitIterationData α β F D)
    {x : X} (first : x ∈ ball (0 : X) α) {y : Y} (second : y ∈ ball (0 : Y) β) :
    definition_10_3_2 (ball (0 : Y) β) (fun u => implicitInverse data (F (x,u))) y
      (textbookOperator ((implicitInverse data).comp (secondPartialOperator (D (x,y))))) := by
  obtain ⟨inside, _, expansion⟩ := data.secondPartial first second
  obtain ⟨slice, value⟩ := differentialOfExpansion inside expansion
  obtain ⟨correction, chain⟩ := example_10_3_3 isOpen_ball slice
    (textbookOperator (implicitInverse data))
  rw [value] at chain
  have derivative := differentialAt_spec correction
  rw [chain] at derivative
  exact derivative

def implicitIterationDerivative (data : ImplicitIterationData α β F D) (x : X) (y : Y) :
    Y →L[K] Y :=
  ContinuousLinearMap.id K Y - (implicitInverse data).comp (secondPartialOperator (D (x,y)))

-- PDF 115:7–14. Subtract the correction from the identity.
-- Then replace the identity by the inverse times F′ᵧ(0,0).
-- Factoring out the inverse leaves a difference of partials.
theorem formula_10_95 (data : ImplicitIterationData α β F D)
    {x : X} (first : x ∈ ball (0 : X) α) {y : Y} (second : y ∈ ball (0 : Y) β) :
    definition_10_3_2 (ball (0 : Y) β) (implicitIteration data x) y
      (textbookOperator (implicitIterationDerivative data x y)) ∧
    implicitIterationDerivative data x y =
      (implicitInverse data).comp (secondPartialOperator (D 0) - secondPartialOperator (D (x,y))) := by
  constructor
  · obtain ⟨inside, remainder, expansion, small⟩ := implicitCorrectionDerivative data first second
    refine ⟨inside, -remainder, ?_, small.neg_left⟩
    intro h member
    have increment := expansion h member
    change implicitInverse data (F (x,y + h)) - implicitInverse data (F (x,y)) =
      implicitInverse data (secondPartialOperator (D (x,y)) h) + remainder h at increment
    change y + h - implicitInverse data (F (x,y + h)) - (y - implicitInverse data (F (x,y))) =
      h - implicitInverse data (secondPartialOperator (D (x,y)) h) + -remainder h
    rw [sub_sub_sub_comm, add_sub_cancel_left, increment]
    abel
  · ext h
    change h - implicitInverse data (secondPartialOperator (D (x,y)) h) =
      implicitInverse data (secondPartialOperator (D 0) h - secondPartialOperator (D (x,y)) h)
    rw [map_sub, (implicitInverseLaws data).1 h]

abbrev DerivativeOfImplicitIteration := @formula_10_95

end
end Zorich.MathematicalAnalysis2.Chapter10
