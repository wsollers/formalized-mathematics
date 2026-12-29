import Zorich.MathematicalAnalysis2.Chapter10.RestrictedEulerLagrange
import Zorich.MathematicalAnalysis2.Chapter10.GraphLengthRegularity
import Zorich.MathematicalAnalysis2.Chapter10.SmoothOperatorInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

variable {a b A B : ℝ}

-- PDF 112:39–42. Use the radius as ordinate. A regular surface
-- of revolution parametrized by x and angle has positive radius.
def regularMeridians (ordered : a ≤ b) (A B : ℝ) : Set (differentiableCurves a b) :=
  {g | g ∈ fixedEndpointCurves ordered A B ∧ ∀ x : Icc a b, 0 < g.val.1 x}

def meridianIntegrand (z : LagrangianPoint) := z 1 * graphSpeed (z 2)

-- Multiply the meridian arc element by the circumference of
-- the parallel. Keep the constant 2π outside the integral.
def revolutionArea (f : differentiableCurves a b) :=
  2 * Real.pi * formula_10_71 a b meridianIntegrand f

theorem meridianIntegrandRegular : definition_10_4_1 ℝ univ meridianIntegrand := by
  have projection (j : Fin 3) : ContDiff ℝ 1 (fun z : LagrangianPoint => z j) :=
    (⟨(variationalCoordinate j).val, (variationalCoordinate j).property⟩ :
      LagrangianPoint →L[ℝ] ℝ).contDiff
  have speed : ContDiff ℝ 1 (fun z : LagrangianPoint => graphSpeed (z 2)) :=
    (contDiff_const.add ((projection 2).pow 2)).sqrt (fun z => by positivity)
  apply (firstContinuousStage isOpen_univ).mp
  apply stagesOfSmooth isOpen_univ
  have smooth : ContDiff ℝ 1 meridianIntegrand := (projection 1).mul speed
  rw [Nat.cast_one]
  exact smooth.contDiffOn

theorem meridianPartials (z : LagrangianPoint) :
    lagrangianPartial meridianIntegrand z 1 = graphSpeed (z 2) ∧
    velocityPartial meridianIntegrand z = z 1 * graphSpeedSlope (z 2) := by
  have position : definition_10_3_3 meridianIntegrand z 1 =
      fun u => u * graphSpeed (z 2) := by
    funext u
    rw [formula_10_44]
    change Function.update z.ofLp 1 u 1 * graphSpeed (Function.update z.ofLp 1 u 2) = _
    rw [Function.update_self, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have velocity : definition_10_3_3 meridianIntegrand z 2 =
      fun v => z 1 * graphSpeed v := by
    funext v
    rw [formula_10_44]
    change Function.update z.ofLp 2 v 1 * graphSpeed (Function.update z.ofLp 2 v 2) = _
    rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  constructor
  · rw [lagrangianPartial, position, ((hasDerivAt_id' (z 1)).mul_const _).deriv, one_mul]
  rw [velocityPartial, lagrangianPartial, velocity,
    ((graphSpeed_derivative (z 2)).const_mul _).deriv]

-- Positivity is open in the uniform norm on the compact segment.
-- The fixed-endpoint variations of Example 1 therefore still apply.
theorem meridianMomentumDerivative (ordered : a < b) {f : differentiableCurves a b}
    (regular : f ∈ regularMeridians ordered.le A B)
    (minimum : IsMinOn revolutionArea (regularMeridians ordered.le A B) f) :
    ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun t => curveIntegrand f.val.1 t * graphSpeedSlope (curveIntegrand f.val.2 t))
      (graphSpeed (curveIntegrand f.val.2 x)) (Icc a b) x := by
  have positive : ∀ᶠ g : differentiableCurves a b in 𝓝 f, ∀ x, 0 < g.val.1 x := by
    have nearby := ContinuousMap.eventually_mapsTo (f := f.val.1)
      isCompact_univ (isOpen_Ioi (a := (0 : ℝ))) (fun x _ => regular.2 x)
    have projection : Continuous (fun g : differentiableCurves a b => g.val.1) :=
      continuous_subtype_val.fst
    filter_upwards [(projection.tendsto f).eventually nearby] with g hg x
    exact hg (mem_univ x)
  have extremum : affineExtremum (formula_10_71 a b meridianIntegrand)
      (fixedEndpointCurves ordered.le A B) f := by
    left
    filter_upwards [self_mem_nhdsWithin, positive.filter_mono nhdsWithin_le_nhds] with g endpoints pos
    exact le_of_mul_le_mul_left (minimum (show g ∈ regularMeridians ordered.le A B from
      ⟨endpoints, pos⟩)) (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
  obtain ⟨d, stationary⟩ := p108_l26 meridianIntegrandRegular regular.1 extremum
  obtain ⟨_, variation⟩ := formula_10_78_corrected ordered.le meridianIntegrandRegular f
  have equation := eulerLagrangeOfStationaryTests ordered meridianIntegrandRegular
    (f := f) (fun h _ left right => (variation h).symm.trans (stationary h left right))
  intro x member
  have derivative := (equation x member).1
  rw [(meridianPartials _).1] at derivative
  exact derivative.congr_of_mem (fun t _ => (meridianPartials (trajectory f t)).2.symm) member

end
end Zorich.MathematicalAnalysis2.Chapter10
