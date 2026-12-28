import Zorich.MathematicalAnalysis2.Chapter10.DescentPrimitive

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ g A B : ℝ} {f : differentiableCurves 0 x₁}

-- PDF 110:55–59. At release sin φ = 0 and the chosen angle
-- belongs to (−π/2,π/2). Thus φ = 0 there and the integration
-- constant is the initial horizontal coordinate A.
theorem formula_10_90_corrected (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ s ∈ arcInterval f,
      Real.sin (descentAngle f s) = c * Real.sqrt (depthByArc f s) ∧
      depthByArc f s = depthByAngle c (descentAngle f s) ∧
      horizontalByArc f s = descentPrimitive c (descentAngle f s) + A := by
  obtain ⟨c, nonzero, coordinates, derivative⟩ := p110_l40 gravity down separate fixed extremum
  let remainder := fun φ => horizontalByAngle f c φ - descentPrimitive c φ
  have flat (φ : ℝ) (inside : φ ∈ descentAngles f) :
      HasDerivWithinAt remainder 0 (descentAngles f) φ := by
    have difference := (derivative φ inside).sub
      (descentPrimitiveDerivative c φ).hasDerivWithinAt
    rw [sub_self] at difference
    exact difference
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  have left : (0 : ℝ) ∈ Icc 0 x₁ := left_mem_Icc.mpr down.le
  have positive := descentArcStrict f left (right_mem_Icc.mpr down.le) down
  rw [start] at positive
  have release : (0 : ℝ) ∈ arcInterval f := left_mem_Icc.mpr positive.le
  have depthZero := depthByArcLeft f left
  rw [start] at depthZero
  have angleZero : descentAngle f 0 = 0 := by
    have sine := (coordinates 0 release).1
    rw [depthZero, Real.sqrt_zero, mul_zero] at sine
    have range := (descentAngleDirection f 0).1
    rw [← Real.arcsin_sin range.1.le range.2.le, sine, Real.arcsin_zero]
  have initial : remainder (descentAngle f 0) = A := by
    dsimp only [remainder]
    rw [(coordinates 0 release).2.2,
      horizontalByArc, Function.comp_apply, depthZero, curveIntegrandAt _ left,
      fixed.1, angleZero]
    simp [descentPrimitive]
  refine ⟨c, nonzero, fun s inside => ?_⟩
  obtain ⟨sine, depth, horizontal⟩ := coordinates s inside
  refine ⟨sine, depth.symm, ?_⟩
  have constant := (constantOnDescentAngles down flat
    (mem_image_of_mem (descentAngle f) inside) (mem_image_of_mem (descentAngle f) release)).trans initial
  dsimp only [remainder] at constant
  rw [horizontal] at constant
  exact (sub_eq_iff_eq_add.mp constant).trans (add_comm _ _)

abbrev CorrectedHorizontalDescentCoordinate := @formula_10_90_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
