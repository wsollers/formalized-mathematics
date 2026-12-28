import Zorich.MathematicalAnalysis2.Chapter10.DescentHorizontalCoordinate

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:3–10. The common factor is determined by the depth
-- identity (10.89) and 1 − cos(2φ) = 2 sin² φ.
def cycloidScale (c : ℝ) := 1 / (2 * c ^ 2)

def cycloidDepth (a t : ℝ) := a * (1 - Real.cos t)

def cycloidHorizontal (a b t : ℝ) := a * (t - Real.sin t) + b

theorem descentCycloidCoordinates (c b φ : ℝ) :
    depthByAngle c φ = cycloidDepth (cycloidScale c) (2 * φ) ∧
    descentPrimitive c φ + b = cycloidHorizontal (cycloidScale c) b (2 * φ) := by
  refine ⟨?_, rfl⟩
  rw [depthByAngle, cycloidDepth, cycloidScale, Real.cos_two_mul_eq_one_sub]
  simp only [div_eq_mul_inv, mul_inv]
  ring

-- Substitute the doubled tangent angle throughout the given
-- trajectory. The translation is the constant of (10.90).
theorem formula_10_91_corrected {x₁ g A B : ℝ} {f : differentiableCurves 0 x₁}
    (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ 0 < cycloidScale c ∧ ∀ s ∈ arcInterval f,
      Real.sin (descentAngle f s) = c * Real.sqrt (depthByArc f s) ∧
      depthByArc f s = cycloidDepth (cycloidScale c) (2 * descentAngle f s) ∧
      horizontalByArc f s = cycloidHorizontal (cycloidScale c) A (2 * descentAngle f s) := by
  obtain ⟨c, nonzero, coordinates⟩ := formula_10_90_corrected gravity down separate fixed extremum
  have positive : 0 < cycloidScale c := by
    unfold cycloidScale
    positivity
  refine ⟨c, nonzero, positive, fun s inside => ?_⟩
  obtain ⟨sine, depth, horizontal⟩ := coordinates s inside
  obtain ⟨first, second⟩ := descentCycloidCoordinates c A (descentAngle f s)
  exact ⟨sine, depth.trans first, horizontal.trans second⟩

abbrev CorrectedCycloidCoordinates := @formula_10_91_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
