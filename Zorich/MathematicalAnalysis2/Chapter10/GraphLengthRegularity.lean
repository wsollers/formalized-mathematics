import Zorich.MathematicalAnalysis2.Chapter10.GraphArcLength
import Zorich.MathematicalAnalysis2.Chapter10.VelocityPartial
import Zorich.MathematicalAnalysis2.Chapter10.WrongIncrementSegment
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set DifferentialTarget

-- PDF 109:3–6. A scalar function of velocity alone has
-- differential equal to its derivative times the last projection.
private theorem velocityFunctionTangent {g : ℝ → ℝ} {z : LagrangianPoint} {s : ℝ}
    (slope : HasDerivAt g s (z 2)) :
    definition_10_3_2 univ (fun u : LagrangianPoint => g (u 2)) z
      (s • variationalCoordinate 2) := by
  have expansion : formula_10_31 univ g (z 2) (velocityOperator s)
      (fun t => g (z 2 + t) - g (z 2) - t • s) :=
    ⟨fun _ _ => (add_sub_cancel _ _).symm,
      (hasDerivAt_iff_isLittleO_nhds_zero.mp slope).mono nhdsWithin_le_nhds⟩
  obtain ⟨second, derivative⟩ := differentialOfExpansion (by simp) expansion
  obtain ⟨first, linear⟩ := example_10_3_2 (variationalCoordinate 2) z
  have maps : MapsTo (variationalCoordinate 2).val univ univ := fun _ _ => mem_univ _
  obtain ⟨d, chain⟩ := p080_l10 isOpen_univ isOpen_univ maps (mem_univ z) first second
  have value : differentialAt d = s • variationalCoordinate 2 := by
    refine chain.trans ((congrArg₂ composeContinuousLinear derivative linear).trans ?_)
    exact Subtype.ext (LinearMap.ext fun h => mul_comm (h 2) s)
  have tangent := differentialAt_spec d
  rw [value] at tangent
  exact tangent

def graphSpeed (v : ℝ) := Real.sqrt (1 + v ^ 2)
def graphSpeedSlope (v : ℝ) := v / graphSpeed v

theorem graphSpeed_positive (v : ℝ) : 0 < graphSpeed v :=
  Real.sqrt_pos.mpr (by positivity)

theorem graphSpeed_derivative (v : ℝ) : HasDerivAt graphSpeed (graphSpeedSlope v) v := by
  have square : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add 1
  have slope := square.sqrt (show 1 + v ^ 2 ≠ 0 by positivity)
  rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)] at slope
  exact slope

-- The derivative of v/√(1+v²) has no singularity. Thus the
-- differential of the integrand is itself continuously differentiable.
theorem graphLengthRegularity : continuousOrder ℝ univ graphLengthIntegrand 2 := by
  let projection := variationalCoordinate 2
  let scale : continuousLinearSubspace ℝ ℝ (continuousLinearSubspace ℝ LagrangianPoint ℝ) :=
    velocityOperator projection
  let slope := fun v => (1 * graphSpeed v - v * graphSpeedSlope v) / graphSpeed v ^ 2
  have derivative (v : ℝ) : HasDerivAt graphSpeedSlope (slope v) v :=
    (hasDerivAt_id' v).div (graphSpeed_derivative v) (graphSpeed_positive v).ne'
  have speedContinuous : Continuous graphSpeed :=
    continuous_iff_continuousAt.mpr fun v => (graphSpeed_derivative v).continuousAt
  have firstContinuous : Continuous graphSpeedSlope :=
    continuous_iff_continuousAt.mpr fun v => (derivative v).continuousAt
  have secondContinuous : Continuous slope :=
    ((continuous_const.mul speedContinuous).sub (continuous_id.mul firstContinuous)).div
      (speedContinuous.pow 2) (fun v => pow_ne_zero 2 (graphSpeed_positive v).ne')
  have regular : continuousStages ℝ univ 1 (fun z : LagrangianPoint => graphSpeedSlope (z 2)) := by
    simp only [continuousStages]
    refine ⟨fun z => slope (z 2) • projection,
      fun z _ => velocityFunctionTangent (derivative (z 2)), ?_⟩
    exact ((secondContinuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).smul
      continuous_const).continuousOn
  apply (continuousOrder_iff_stages isOpen_univ 2).mpr
  rw [continuousStages]
  exact ⟨fun z => graphSpeedSlope (z 2) • projection,
    fun z _ => velocityFunctionTangent (graphSpeed_derivative (z 2)),
    regular.postcompose isOpen_univ scale⟩

-- PDF 108:47–109:6. Thus the length in (10.81) is a functional
-- of the type considered in Example 1.
theorem formula_10_81 (f : differentiableCurves 0 1) :
    continuousOrder ℝ univ graphLengthIntegrand 2 ∧
    smoothPathLength (planeGraph f) =
      (∫ x in (0 : ℝ)..1, Real.sqrt (1 + curveIntegrand f.val.2 x ^ 2)) ∧
    smoothPathLength (planeGraph f) = formula_10_71 0 1 graphLengthIntegrand f :=
  ⟨graphLengthRegularity, (graphArcLength f).2⟩

abbrev LengthOfPlaneGraph := formula_10_81

end
end Zorich.MathematicalAnalysis2.Chapter10
