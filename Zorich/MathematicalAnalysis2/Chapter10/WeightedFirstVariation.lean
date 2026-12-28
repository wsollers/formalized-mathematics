import Zorich.MathematicalAnalysis2.Chapter10.WeightedDescentIntegral

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 112:43–46. Differentiation in the last two coordinates
-- leaves the weight fixed. At depth zero the totalized expression
-- is used only as a representative for integration.
theorem descentPartials (z : LagrangianPoint) :
    lagrangianPartial descentLagrangian z 1 = 0 ∧
    velocityPartial descentLagrangian z =
      depthWeight (z 0) * velocityPartial graphLengthIntegrand z := by
  have position : definition_10_3_3 descentLagrangian z 1 =
      fun _ => descentLagrangian z := by
    funext u
    rw [formula_10_44]
    change Real.sqrt ((1 + Function.update z.ofLp 1 u 2 ^ 2) / Function.update z.ofLp 1 u 0) = _
    rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    rfl
  have velocity : definition_10_3_3 descentLagrangian z 2 =
      fun v => depthWeight (z 0) * graphSpeed v := by
    funext v
    rw [formula_10_44]
    change Real.sqrt ((1 + Function.update z.ofLp 2 v 2 ^ 2) / Function.update z.ofLp 2 v 0) = _
    rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Real.sqrt_div (by positivity), depthWeight, graphSpeed, div_eq_mul_inv, mul_comm]
  constructor
  · rw [lagrangianPartial, position, deriv_const]
  rw [(graphLengthPartials z).2, velocityPartial, lagrangianPartial, velocity]
  exact ((graphSpeed_derivative (z 2)).const_mul _).deriv

variable {b : ℝ}

def slopeCoefficient (f : differentiableCurves 0 b) : ℝ → ℝ :=
  velocityPartial graphLengthIntegrand ∘ trajectory f

def weightedSlope (f : differentiableCurves 0 b) : ℝ → ℝ :=
  velocityPartial descentLagrangian ∘ trajectory f

theorem weightedSlope_eq (f : differentiableCurves 0 b) (x : ℝ) :
    weightedSlope f x = depthWeight x * slopeCoefficient f x :=
  (descentPartials (trajectory f x)).2

theorem slopeCoefficientContinuous (f : differentiableCurves 0 b) :
    ContinuousOn (slopeCoefficient f) (Icc 0 b) :=
  (lagrangianPartial_continuous (velocityPartialRegular graphLengthRegularity).1 2).comp_continuousOn
    (trajectoryContinuous f)

-- Repeat (10.78) with the continuous weighted integration operator.
theorem weightedFirstVariation (ordered : 0 < b) (f : differentiableCurves 0 b) :
    ∃ d : definition_10_3_1 univ (formula_10_71 0 b descentLagrangian) f ℝ,
      ∀ h : differentiableCurves 0 b, (differentialAt d).val h =
        ∫ x in (0 : ℝ)..b, weightedSlope f x * curveIntegrand h.val.2 x := by
  rw [weightedFactorization ordered]
  have smooth := (velocityPartialRegular graphLengthRegularity).1
  obtain ⟨first, _, evaluate⟩ := formula_10_76_corrected smooth f
  obtain ⟨second, linear⟩ := example_10_3_2 (weightedIntegral ordered) (formula_10_73 smooth f)
  obtain ⟨d, derivative⟩ := p080_l10 isOpen_univ isOpen_univ
    (fun _ _ => mem_univ _) (mem_univ f) first second
  refine ⟨d, fun h => ?_⟩
  rw [derivative, linear]
  change (∫ x in (0 : ℝ)..b, depthWeight x * curveIntegrand ((differentialAt first).val h) x) = _
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le ordered.le] at inside
  simp only [curveIntegrandAt _ inside, evaluate, (graphLengthPartials _).1,
    zero_mul, zero_add, weightedSlope_eq, mul_assoc]
  rfl

end
end Zorich.MathematicalAnalysis2.Chapter10
