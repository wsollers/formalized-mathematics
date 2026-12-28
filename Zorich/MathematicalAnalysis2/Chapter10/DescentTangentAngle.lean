import Zorich.MathematicalAnalysis2.Chapter10.DescentArcDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ : ℝ}

-- PDF 110:26–35. The tangent in the direction of increasing
-- depth is (1,f′(x)). Its signed angle from the positive x-axis
-- lies between −π/2 and π/2, with tangent equal to f′(x).
def descentAngle (f : differentiableCurves 0 x₁) (s : ℝ) : ℝ :=
  Real.arctan (curveIntegrand f.val.2 (depthByArc f s))

theorem descentAngleDirection (f : differentiableCurves 0 x₁) (s : ℝ) :
    descentAngle f s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    Real.tan (descentAngle f s) = curveIntegrand f.val.2 (depthByArc f s) :=
  ⟨Real.arctan_mem_Ioo _, Real.tan_arctan _⟩

-- The two derivatives with respect to s are precisely the
-- components of the unit tangent, also at the ends of the arc.
theorem formula_10_88 (down : 0 < x₁) (f : differentiableCurves 0 x₁)
    {s : ℝ} (inside : s ∈ arcInterval f) :
    HasDerivWithinAt (depthByArc f) (Real.cos (descentAngle f s)) (arcInterval f) s ∧
    HasDerivWithinAt (horizontalByArc f) (Real.sin (descentAngle f s)) (arcInterval f) s := by
  rw [descentAngle, Real.cos_arctan, Real.sin_arctan, one_div]
  exact ⟨depthByArcDerivative down.le inside, horizontalByArcDerivative down.le inside⟩

abbrev DescentUnitTangentComponents := @formula_10_88

end
end Zorich.MathematicalAnalysis2.Chapter10
