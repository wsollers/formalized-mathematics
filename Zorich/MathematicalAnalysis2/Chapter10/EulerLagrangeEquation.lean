import Zorich.MathematicalAnalysis2.Chapter10.StationaryVariation
import Zorich.MathematicalAnalysis2.Chapter10.VariationByParts
import Zorich.MathematicalAnalysis2.Chapter10.VanishingAgainstVariations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b A B : ℝ} {L : LagrangianPoint → ℝ} {f : differentiableCurves a b}

-- PDF 108:29–34. By (10.79), stationarity tests a continuous
-- coefficient against variations vanishing at both endpoints.
-- Problem 3(a) requires only the C² members of this test class.
theorem eulerLagrangeOfStationary (ordered : a < b)
    (smooth : continuousOrder ℝ univ L 2) (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (d : definition_10_3_1 univ (formula_10_71 a b L) f ℝ)
    (stationary : ∀ h : differentiableCurves a b, twiceContinuouslyDifferentiableCurve h →
      curveIntegrand h.val.1 a = 0 → curveIntegrand h.val.1 b = 0 → (differentialAt d).val h = 0) :
    ∀ x ∈ Icc a b, lagrangianPartial L (trajectory f x) 1 -
      derivWithin (velocityPartial L ∘ trajectory f) (Icc a b) x = 0 := by
  obtain ⟨_, D, continuousD, derivative, variation⟩ := formula_10_79_corrected smooth regular fixed
  let P := fun x => lagrangianPartial L (trajectory f x) 1
  have continuousP : ContinuousOn P (Icc a b) :=
    (lagrangianPartial_continuous (velocityPartialRegular smooth).1 1).comp_continuousOn
      (trajectoryContinuous f)
  have zero : ∀ x ∈ Icc a b, P x - D x = 0 := by
    apply exercise_10_6_3_a ordered (φ := fun x => P x - D x) (continuousP.sub continuousD)
    intro h admissible left right
    have tangent := (p108_l12 fixed h).mpr ⟨left, right⟩
    exact (variation h tangent).symm.trans (stationary h admissible left right)
  intro x inside
  rw [(derivative x inside).derivWithin (uniqueDiffOn_Icc ordered x inside)]
  exact zero x inside

-- PDF 108:29–36. At an extremum among C¹ curves with fixed
-- endpoints the differential vanishes on every tangent vector.
-- The extra regularity of f and L permits integration by parts.
theorem formula_10_80 (ordered : a < b)
    (smooth : continuousOrder ℝ univ L 2) (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves ordered.le A B)
    (extremum : affineExtremum (formula_10_71 a b L) (fixedEndpointCurves ordered.le A B) f) :
    ∀ x ∈ Icc a b, lagrangianPartial L (trajectory f x) 1 -
      derivWithin (velocityPartial L ∘ trajectory f) (Icc a b) x = 0 := by
  obtain ⟨d, stationary⟩ := p108_l26 (velocityPartialRegular smooth).1 fixed extremum
  exact eulerLagrangeOfStationary ordered smooth regular fixed d (fun h _ => stationary h)

abbrev EulerLagrangeEquation := @formula_10_80

end
end Zorich.MathematicalAnalysis2.Chapter10
