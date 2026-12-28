import Zorich.MathematicalAnalysis2.Chapter10.CycloidCusp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:24–25. The same scale a multiplies both coordinates.
theorem cycloidScales (a t : ℝ) : descentCycloid a t = a • descentCycloid 1 t := by
  simp [descentCycloid, Prod.smul_mk]

-- For a prescribed endpoint P₁ = (x₁,B) of positive depth,
-- eliminate the scale between the two equations. Conversely,
-- any solution of the resulting parameter equation with the
-- indicated scale gives the required endpoint.
theorem cycloidEndpointCriterion {x₁ B a t : ℝ} (down : 0 < x₁) :
    descentCycloid a t = (x₁, B) ↔
      1 - Real.cos t ≠ 0 ∧ a = x₁ / (1 - Real.cos t) ∧
      x₁ * (t - Real.sin t) = B * (1 - Real.cos t) := by
  simp only [descentCycloid, Prod.mk.injEq]
  constructor
  · rintro ⟨depth, horizontal⟩
    have nonzero : 1 - Real.cos t ≠ 0 := by
      intro zero
      rw [zero, mul_zero] at depth
      exact down.ne depth
    refine ⟨nonzero, (eq_div_iff nonzero).mpr depth, ?_⟩
    rw [← depth, ← horizontal]
    ring
  rintro ⟨nonzero, scale, parameter⟩
  rw [scale]
  exact ⟨div_mul_cancel₀ x₁ nonzero, by
    rw [div_mul_eq_mul_div, parameter, mul_div_cancel_right₀ _ nonzero]⟩

-- The value of the parameter at the end of the actual descent
-- supplies such a solution for the scale from (10.92).
theorem p111_l24 {x₁ g B : ℝ} {f : differentiableCurves 0 x₁}
    (gravity : 0 < g) (down : 0 < x₁) (separate : 0 ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le 0 B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le 0 B) f) :
    let t := 2 * descentAngle f (descentArc f x₁)
    ∃ a : ℝ, 0 < a ∧
      (∀ s ∈ arcInterval f,
        (depthByArc f s, horizontalByArc f s) = descentCycloid a (2 * descentAngle f s)) ∧
      descentCycloid a t = (x₁, B) ∧ a = x₁ / (1 - Real.cos t) ∧
      x₁ * (t - Real.sin t) = B * (1 - Real.cos t) := by
  intro t
  obtain ⟨a, scale, _, _, coordinates⟩ := p111_l23 gravity down separate fixed extremum
  have right : x₁ ∈ Icc 0 x₁ := right_mem_Icc.mpr down.le
  have length := descentArcStrict f (left_mem_Icc.mpr down.le) right down
  rw [show descentArc f 0 = 0 from intervalIntegral.integral_same] at length
  have endpoint : descentCycloid a t = (x₁, B) := by
    have value := coordinates (descentArc f x₁) (right_mem_Icc.mpr length.le)
    rw [horizontalByArc, Function.comp_apply, depthByArcLeft f right,
      curveIntegrandAt _ right, fixed.2] at value
    exact value.symm
  exact ⟨a, scale, coordinates, endpoint, ((cycloidEndpointCriterion down).mp endpoint).2⟩

abbrev CycloidScaleAtPrescribedEndpoint := @p111_l24

end
end Zorich.MathematicalAnalysis2.Chapter10
