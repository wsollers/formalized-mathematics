import Zorich.MathematicalAnalysis2.Chapter10.DescentExtremum

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ g A B : ℝ}

-- PDF 110:10–14. The denominator in the displayed derivative
-- includes both the depth and the square of the graph speed.
def descentRatio (f : differentiableCurves 0 x₁) (x : ℝ) : ℝ :=
  curveIntegrand f.val.2 x / Real.sqrt (x * (1 + curveIntegrand f.val.2 x ^ 2))

theorem weightedSlope_eq_descentRatio (f : differentiableCurves 0 x₁) :
    weightedSlope f = descentRatio f := by
  funext x
  rw [weightedSlope_eq, slopeCoefficient, Function.comp_apply, (graphLengthPartials _).2]
  change (Real.sqrt x)⁻¹ * graphSpeedSlope (curveIntegrand f.val.2 x) = _
  rw [descentRatio, graphSpeedSlope, graphSpeed, Real.sqrt_mul' _ (by positivity),
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

-- Substitute the partial derivatives in (10.80). Using a
-- derivative predicate retains the assertion of differentiability.
theorem descentEulerReduction (f : differentiableCurves 0 x₁) (x : ℝ) :
    HasDerivWithinAt (velocityPartial descentLagrangian ∘ trajectory f)
      (lagrangianPartial descentLagrangian (trajectory f x) 1) (Icc 0 x₁) x ↔
    HasDerivWithinAt (descentRatio f) 0 (Icc 0 x₁) x := by
  rw [(descentPartials _).1, ← weightedSlope_eq_descentRatio]
  rfl

-- At positive depth the endpoint singularity is handled by
-- Problem 5(a). No second derivative at release is assumed.
theorem p110_l10 (gravity : 0 < g) (down : 0 < x₁)
    {f : differentiableCurves 0 x₁} (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∀ x ∈ Ioc 0 x₁, HasDerivWithinAt (descentRatio f) 0 (Icc 0 x₁) x := by
  have normalized := (p110_l05 gravity down (fixedEndpointCurves down.le A B) f).mp extremum
  intro x inside
  apply (descentEulerReduction f x).mp
  rw [(descentPartials _).1]
  exact descentEulerAtExtremum down fixed normalized x inside

abbrev EulerEquationForDescent := @p110_l10

end
end Zorich.MathematicalAnalysis2.Chapter10
