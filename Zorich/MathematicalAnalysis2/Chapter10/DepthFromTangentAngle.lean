import Zorich.MathematicalAnalysis2.Chapter10.DescentTangentAngle

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ g A B : ℝ} {f : differentiableCurves 0 x₁}

-- PDF 110:36–39. The two expressions for dy/ds in (10.87)
-- and (10.88) agree by uniqueness, including at the endpoints.
theorem descentAngleSine (down : 0 < x₁) {s c : ℝ} (inside : s ∈ arcInterval f)
    (equation : HasDerivWithinAt (horizontalByArc f) (c * Real.sqrt (depthByArc f s))
      (arcInterval f) s) :
    Real.sin (descentAngle f s) = c * Real.sqrt (depthByArc f s) := by
  have positive := descentArcStrict f (left_mem_Icc.mpr down.le) (right_mem_Icc.mpr down.le) down
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  rw [start] at positive
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc positive s inside)
    (formula_10_88 down f inside).2 equation

-- Keep the signed identity alongside the squared equation so the
-- sign of the integration constant remains available.
theorem formula_10_89 (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ s ∈ arcInterval f,
      Real.sin (descentAngle f s) = c * Real.sqrt (depthByArc f s) ∧
      depthByArc f s = 1 / c ^ 2 * Real.sin (descentAngle f s) ^ 2 := by
  obtain ⟨c, nonzero, equation⟩ := formula_10_87 gravity down separate fixed extremum
  refine ⟨c, nonzero, fun s inside => ?_⟩
  have sine := descentAngleSine down inside (equation s inside)
  have depth : depthByArc f s ∈ Icc 0 x₁ :=
    (descentArcSurjective down.le f).mapsTo_invFunOn inside
  refine ⟨sine, ?_⟩
  rw [sine, mul_pow, Real.sq_sqrt depth.1, ← mul_assoc, one_div,
    inv_mul_cancel₀ (pow_ne_zero 2 nonzero), one_mul]

abbrev DescentDepthFromTangentAngle := @formula_10_89

end
end Zorich.MathematicalAnalysis2.Chapter10
