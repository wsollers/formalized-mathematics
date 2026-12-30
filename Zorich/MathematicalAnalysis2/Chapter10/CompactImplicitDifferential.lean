import Zorich.MathematicalAnalysis2.Chapter10.ImplicitSecondDerivativeObstruction

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology

universe u
variable {K : Type*} [RCLike K] {X Y Z : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- Restrict the inner argument of the total second derivative
-- to the axis of the partial being differentiated. The outer
-- argument still varies the base point in the full product.
def variationOfFirstPartial (H : (X × Y) →L[K] (X × Y) →L[K] Z) :
    (X × Y) →L[K] X →L[K] Z :=
  ((ContinuousLinearMap.compL K X (X × Y) Z).flip (ContinuousLinearMap.inl K X Y)).comp H

def variationOfSecondPartial (H : (X × Y) →L[K] (X × Y) →L[K] Z) :
    (X × Y) →L[K] Y →L[K] Z :=
  ((ContinuousLinearMap.compL K Y (X × Y) Z).flip (ContinuousLinearMap.inr K X Y)).comp H

-- PDF 119:3–9. Factor out B = (F′ᵧ)⁻¹ from the two terms
-- of the expanded calculation. Both partials vary in direction
-- (h₂,Lh₂). In the last term flip fixes h₁ as the argument of
-- the first partial before taking the variation in direction h₂.
theorem formula_10_102_corrected [CompleteSpace Y]
    {f : X → Y} {x : X} {D : X × Y → (X × Y) →L[K] Z}
    (first : ∀ᶠ t in 𝓝 x, HasFDerivAt f (implicitDifferential (D (t,f t))) t)
    (second : DifferentiableAt K D (x,f x))
    (regular : secondPartialOperator (D (x,f x)) ∈ invertibleOperators K Y Z) :
    let A := D (x,f x)
    let B := operatorInverse (secondPartialOperator A)
    let L := fderiv K f x
    let H := fderiv K D (x,f x)
    let xx := firstPartialOperator (variationOfFirstPartial H)
    let xy := secondPartialOperator (variationOfFirstPartial H)
    let yx := firstPartialOperator (variationOfSecondPartial H)
    let yy := secondPartialOperator (variationOfSecondPartial H)
    ∀ h₁ h₂ : X, fderiv K (fderiv K f) x h₂ h₁ =
      B ((yx + yy.comp L) h₂ (B (firstPartialOperator A h₁)) -
        (xx + xy.comp L).flip h₁ h₂) := by
  intro A B L H xx xy yx yy h₁ h₂
  have derivative : L = implicitDifferential A := first.self_of_nhds.fderiv
  have expanded := (p118_l37_corrected first second regular).2 h₁ h₂
  rw [derivative, map_sub]
  exact expanded

-- PDF 119:3–9. At the origin for F(x,y) = (1+x)(y−x)
-- with h₁ = h₂ = 1, (10.102) again substitutes F″ᵧᵧ for F″ₓᵧ.
-- Factoring the inverse out of the subtraction preserves the
-- two unequal values computed on the preceding page.
theorem formula_10_102_obstruction :
    let f := fun t : ℝ => t
    let B := (diagonalSecondPartial 0 0)⁻¹
    let A := diagonalFirstPartial 0 0
    let xx := deriv (fun t => diagonalFirstPartial t 0) 0
    let xy := deriv (diagonalFirstPartial 0) 0
    let yx := deriv (fun t => diagonalSecondPartial t 0) 0
    let yy := deriv (diagonalSecondPartial 0) 0
    let L := deriv f 0
    let printed := B * ((yx + yy * L) * B * A - (xx + yy * L))
    let corrected := B * ((yx + yy * L) * B * A - (xx + xy * L))
    printed = 1 ∧ corrected = 0 ∧ deriv (deriv f) 0 ≠ printed ∧ deriv (deriv f) 0 = corrected := by
  intro f B A xx xy yx yy L printed corrected
  obtain ⟨actual, faulty, _, valid⟩ := p118_l37_obstruction
  have wrong : printed = 1 := by
    unfold printed
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    exact faulty
  have right : corrected = 0 := by
    unfold corrected
    rw [mul_sub, ← mul_assoc, ← mul_assoc]
    exact valid
  refine ⟨wrong, right, ?_, actual.trans right.symm⟩
  rw [wrong, show deriv (deriv f) 0 = 0 from actual]
  exact zero_ne_one

abbrev SecondImplicitDifferentialInPartialDerivatives := @formula_10_102_corrected
abbrev WrongPurePartialInImplicitFormula := formula_10_102_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
