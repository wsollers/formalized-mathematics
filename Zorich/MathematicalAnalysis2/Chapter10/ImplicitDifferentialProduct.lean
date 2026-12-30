import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set

universe u
variable {K : Type*} [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z] [CompleteSpace Y]

-- Use the differential of inversion computed in §10.3 Example 6.
private theorem inverseDerivativeForImplicitProduct {A : Y →L[K] Z}
    (regular : A ∈ invertibleOperators K Y Z) :
    HasFDerivAt operatorInverse (inverseLinearPart (operatorInverse A)) A := by
  obtain ⟨d, value⟩ := p085_l16 regular
  have same : differentialAt d = textbookOperator (inverseLinearPart (operatorInverse A)) := by
    apply Subtype.ext
    exact LinearMap.ext value
  apply operatorDerivativeOfExpansion (U := invertibleOperators K Y Z)
  rw [← same]
  exact differentialAt_spec d

-- PDF 118:37–48. Differentiate the operator identity (10.101)
-- along the graph in direction h₂, then evaluate at h₁. The
-- product rule gives two terms. The minus sign in the derivative
-- of inversion cancels the leading minus sign in the first term.
theorem implicitDifferentialProduct {f : X → Y} {x : X}
    {D : X × Y → (X × Y) →L[K] Z} {H : (X × Y) →L[K] (X × Y) →L[K] Z}
    (first : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t)
    (second : HasFDerivAt D H (x,f x))
    (regular : secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z) :
    let A := D (x,f x)
    let B := operatorInverse (secondPartialOperator A)
    let L := implicitDifferential A
    DifferentiableAt K (fderiv K f) x ∧
      ∀ h₁ h₂ : X, fderiv K (fderiv K f) x h₂ h₁ =
        B (H (h₂,L h₂) (0,B (firstPartialOperator A h₁))) -
        B (H (h₂,L h₂) (h₁,0)) := by
  intro A B L
  have atPoint : HasFDerivAt f L x := first.self_of_nhds
  have path := (hasFDerivAt_id (𝕜 := K) x).prodMk atPoint
  have along := second.comp x path
  let restrictX := (ContinuousLinearMap.compL K X (X × Y) Z).flip
    (ContinuousLinearMap.inl K X Y)
  let restrictY := (ContinuousLinearMap.compL K Y (X × Y) Z).flip
    (ContinuousLinearMap.inr K X Y)
  have left := restrictX.hasFDerivAt.comp x along
  have right := restrictY.hasFDerivAt.comp x along
  have inverted := (inverseDerivativeForImplicitProduct regular).comp x right
  have product := (inverted.clm_comp left).neg
  have actual := product.congr_of_eventuallyEq (f₁ := fderiv K f)
    (first.mono fun _ tangent => tangent.fderiv)
  refine ⟨actual.differentiableAt, ?_⟩
  intro h₁ h₂
  rw [actual.fderiv]
  change -(B (H (h₂,L h₂) (h₁,0)) +
      -B (H (h₂,L h₂) (0,B (firstPartialOperator A h₁)))) = _
  abel

end
end Zorich.MathematicalAnalysis2.Chapter10
