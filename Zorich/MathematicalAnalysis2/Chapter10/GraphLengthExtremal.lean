import Zorich.MathematicalAnalysis2.Chapter10.GraphLengthRegularity
import Zorich.MathematicalAnalysis2.Chapter10.EulerLagrangeEquation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 109:7–11. The graph length integrand is independent of
-- position. As a function of the last variable it is √(1+v²).
theorem graphLengthPartials (z : LagrangianPoint) :
    lagrangianPartial graphLengthIntegrand z 1 = 0 ∧
    velocityPartial graphLengthIntegrand z = graphSpeedSlope (z 2) := by
  have position : definition_10_3_3 graphLengthIntegrand z 1 = fun _ => graphSpeed (z 2) := by
    funext u
    rw [formula_10_44]
    change graphSpeed (Function.update z.ofLp 1 u 2) = graphSpeed (z 2)
    rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have velocity : definition_10_3_3 graphLengthIntegrand z 2 = graphSpeed := by
    funext v
    rw [formula_10_44]
    change graphSpeed (Function.update z.ofLp 2 v 2) = graphSpeed v
    rw [Function.update_self]
  constructor
  · rw [lagrangianPartial, position, deriv_const]
  rw [velocityPartial, lagrangianPartial, velocity, (graphSpeed_derivative (z 2)).deriv]

-- Integrate a constant derivative from zero to each x on the
-- segment. This comparison includes both endpoints.
theorem constantDerivativeOnUnitInterval {g : ℝ → ℝ} {c : ℝ}
    (derivative : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g c (Icc (0 : ℝ) 1) t)
    {x : ℝ} (inside : x ∈ Icc (0 : ℝ) 1) : g x - g 0 = x * c := by
  have continuous : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t member => (derivative t member).continuousWithinAt
  have slope (t : ℝ) (member : t ∈ Ioo (0 : ℝ) x) : HasDerivAt g c t := by
    have upper := member.2.trans_le inside.2
    exact (derivative t ⟨member.1.le, upper.le⟩).hasDerivAt (Icc_mem_nhds member.1 upper)
  have difference := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun _ => c) inside.1 (continuous.mono (Icc_subset_Icc_right inside.2))
    slope intervalIntegrable_const
  rw [← difference, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

def graphLength (f : differentiableCurves 0 1) : ℝ := smoothPathLength (planeGraph f)

-- PDF 109:7–18. Substitute the two partials in (10.80) and
-- apply the zero derivative test to the normalized slope.
theorem formula_10_82 {f : differentiableCurves 0 1}
    (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves zero_le_one 0 0)
    (extremum : affineExtremum graphLength (fixedEndpointCurves zero_le_one 0 0) f) :
    let ratio := fun x => curveIntegrand f.val.2 x /
      Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2)
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ratio 0 (Icc (0 : ℝ) 1) x) ∧
    ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, ratio x = c := by
  intro ratio
  have functional : graphLength = formula_10_71 0 1 graphLengthIntegrand :=
    funext fun g => (formula_10_81 g).2.2
  rw [functional] at extremum
  have equation := formula_10_80 zero_lt_one graphLengthRegularity regular fixed extremum
  obtain ⟨D, _, derivative⟩ := velocityAlongTrajectory graphLengthRegularity regular
  have normalized : velocityPartial graphLengthIntegrand ∘ trajectory f = ratio :=
    funext fun t => (graphLengthPartials (trajectory f t)).2
  have zero (x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt ratio 0 (Icc (0 : ℝ) 1) x := by
    have value := equation x inside
    rw [(graphLengthPartials _).1,
      (derivative x inside).derivWithin (uniqueDiffOn_Icc zero_lt_one x inside)] at value
    have vanishes : D x = 0 := (sub_eq_zero.mp value).symm
    have slope := derivative x inside
    rwa [normalized, vanishes] at slope
  refine ⟨zero, ratio 0, fun x inside => ?_⟩
  exact sub_eq_zero.mp ((constantDerivativeOnUnitInterval zero inside).trans (mul_zero x))

abbrev ConstantNormalizedSlope := @formula_10_82

end
end Zorich.MathematicalAnalysis2.Chapter10
