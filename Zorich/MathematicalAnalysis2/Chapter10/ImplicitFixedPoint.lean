import Zorich.MathematicalAnalysis2.Chapter09.FixedPoint
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitIteration

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric Filter Topology

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]
variable {α β : ℝ} {F : X × Y → Z} {D : X × Y → (X × Y) →L[K] Z}

open Chapter09

-- PDF 114:50–61. If gₓ fixes y, its correction is zero.
-- Applying F′ᵧ(0,0) to the correction recovers F(x,y) by
-- (10.93). Conversely, the inverse sends a zero residual
-- to the zero correction.
theorem formula_10_94 (data : ImplicitIterationData α β F D)
    {x : X} (first : x ∈ ball (0 : X) α) {y : Y} (second : y ∈ ball (0 : Y) β) :
    definition_9_7_1 (implicitIteration data x) y ↔ F (x,y) = 0 := by
  constructor
  · intro fixed
    have residual := (formula_10_93 data).2.2.1 ⟨x, first⟩ ⟨y, second⟩
    change secondPartialOperator (D 0) (y - implicitIteration data x y) = F (x,y) at residual
    change implicitIteration data x y = y at fixed
    rw [fixed, sub_self, map_zero] at residual
    exact residual.symm
  intro zero
  change implicitIteration data x y = y
  rw [implicitIteration, zero, map_zero, sub_zero]

-- On a subset V mapped into itself, §9.7 applies to the
-- restriction V → V. Its fixed points are exactly the zeros
-- in V, with the same values of the parameter x.
theorem restrictedImplicitFixedPoint (data : ImplicitIterationData α β F D)
    {x : X} (first : x ∈ ball (0 : X) α)
    {V : Set Y} (inside : V ⊆ ball (0 : Y) β)
    (invariant : MapsTo (implicitIteration data x) V V) (y : V) :
    definition_9_7_1 (invariant.restrict (implicitIteration data x) V V) y ↔
      F (x,y) = 0 := by
  rw [← formula_10_94 data first (inside y.property)]
  exact ⟨fun fixed => congrArg Subtype.val fixed, fun fixed => Subtype.ext fixed⟩

abbrev FixedPointIffImplicitEquation := @formula_10_94

end
end Zorich.MathematicalAnalysis2.Chapter10
