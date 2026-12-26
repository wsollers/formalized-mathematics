import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentials
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

-- PDF 97:29–33. With Y₁ = L(X;Y) as in line 14, the printed
-- L(X;Yₙ) at order n puts one operator too many in the range.
-- In the plane every linear transformation is continuous, and
-- it is determined by two independent images.
private theorem planeOperatorDimension (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] :
    Module.finrank ℝ (continuousLinearSubspace ℝ (ℝ × ℝ) Z) = 2 * Module.finrank ℝ Z := by
  let allLinear : continuousLinearSubspace ℝ (ℝ × ℝ) Z ≃ₗ[ℝ] ((ℝ × ℝ) →ₗ[ℝ] Z) :=
    { toFun := Subtype.val
      invFun := fun A => ⟨A, A.continuous_of_finiteDimensional⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [allLinear.finrank_eq, Module.finrank_linearMap, Module.finrank_prod, Module.finrank_self]

-- Already for the first derivative of a scalar function of two
-- variables, the two proposed ranges have different dimensions.
theorem p097_l29_obstruction :
    let first := continuousLinearSubspace ℝ (ℝ × ℝ) ℝ
    Module.finrank ℝ first = 2 ∧
      Module.finrank ℝ (continuousLinearSubspace ℝ (ℝ × ℝ) first) = 4 := by
  dsimp only
  rw [planeOperatorDimension, planeOperatorDimension, planeOperatorDimension,
    Module.finrank_self]
  exact ⟨rfl, rfl⟩

universe u

-- Supplied correction. At order n + 1 the tangent is a continuous
-- linear map into Yₙ. Repeating this rule ends at Y₀ = Y.
theorem p097_l29_corrected {K : Type*} [RCLike K] {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
    {U : Set X} {f : X → Y} (n : ℕ) {x : X}
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    (derivativeRange K X Y (n + 1)).carrier =
      ↥(continuousLinearSubspace K X (derivativeRange K X Y n).carrier) ∧
    ∃ A : continuousLinearSubspace K X (derivativeRange K X Y n).carrier,
      definition_10_3_2 (definition_10_5_1 K U f n).domain
        (definition_10_5_1 K U f n).representative x A ∧
      (definition_10_5_1 K U f (n + 1)).representative x = A := by
  exact ⟨rfl, _, (formula_10_60 K U f n member).1, rfl⟩

abbrev FirstAndSecondOperatorDimensions := p097_l29_obstruction
abbrev CorrectDifferentialRange := @p097_l29_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
