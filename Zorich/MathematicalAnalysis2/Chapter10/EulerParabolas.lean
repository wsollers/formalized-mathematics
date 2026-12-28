import Zorich.MathematicalAnalysis2.Chapter10.EulerTestPolynomial

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:27–28. For this L the velocity partial vanishes
-- identically. The position partial vanishes on both tracks.
theorem eulerTestVelocity (z : LagrangianPoint) :
    velocityPartial eulerTestPolynomial z = 0 := by
  have constant : definition_10_3_3 eulerTestPolynomial z 2 =
      fun _ => eulerTestPolynomial z := by
    funext v
    rw [formula_10_44]
    simp [evaluateOnComponents, eulerTestPolynomial]
  rw [velocityPartial, lagrangianPartial, constant, deriv_const]

theorem eulerTestPosition {z : LagrangianPoint}
    (root : z 1 = 0 ∨ z 1 = z 0 ^ 2 - z 0) :
    lagrangianPartial eulerTestPolynomial z 1 = 0 := by
  let q := z 0 ^ 2 - z 0
  have position : definition_10_3_3 eulerTestPolynomial z 1 =
      fun u => u ^ 3 * (u - q) ^ 2 := by
    funext u
    rw [formula_10_44]
    simp [evaluateOnComponents, eulerTestPolynomial, q]
  have derivative := (hasDerivAt_pow 3 (z 1)).mul (((hasDerivAt_id' (z 1)).sub_const q).pow 2)
  rw [lagrangianPartial, position]
  change deriv ((fun u : ℝ => u ^ 3) * ((fun u => u - q) ^ 2)) (z 1) = _
  rw [derivative.deriv]
  rcases root with zero | parabola
  · norm_num [zero]
  norm_num [parabola, q]

def solvesFixedEuler (L : LagrangianPoint → ℝ) (f : differentiableCurves 0 1) : Prop :=
  twiceContinuouslyDifferentiableCurve f ∧ f ∈ fixedEndpointCurves zero_le_one 0 0 ∧
    ∀ x ∈ Icc (0 : ℝ) 1, lagrangianPartial L (trajectory f x) 1 -
      derivWithin (velocityPartial L ∘ trajectory f) (Icc (0 : ℝ) 1) x = 0

theorem eulerParabolaSolves {c : ℝ} (root : c = 0 ∨ c = 1) :
    solvesFixedEuler eulerTestPolynomial (parabolicPath c) := by
  refine ⟨parabolicPathRegular _, parabolicPathFixed _, fun x inside => ?_⟩
  have constant : velocityPartial eulerTestPolynomial ∘ trajectory (parabolicPath c) =
      Function.const ℝ 0 := funext fun _ => eulerTestVelocity _
  rw [constant, derivWithin_const, Pi.zero_apply, sub_zero]
  apply eulerTestPosition
  change curveIntegrand (parabolicPath c).val.1 x = 0 ∨
    curveIntegrand (parabolicPath c).val.1 x = x ^ 2 - x
  rw [curveIntegrandAt _ inside]
  change c * (x ^ 2 - x) = 0 ∨ c * (x ^ 2 - x) = x ^ 2 - x
  rcases root with rfl | rfl <;> simp

end
end Zorich.MathematicalAnalysis2.Chapter10
