import Zorich.MathematicalAnalysis2.Chapter10.DepthFromTangentAngle

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {x₁ g A B c : ℝ} {f : differentiableCurves 0 x₁}

-- PDF 110:40–54. Use φ itself as the parameter. Its range
-- may run in either direction from zero.
def descentAngles (f : differentiableCurves 0 x₁) : Set ℝ :=
  descentAngle f '' arcInterval f

def depthByAngle (c φ : ℝ) : ℝ := Real.sin φ ^ 2 / c ^ 2

def horizontalByAngle (f : differentiableCurves 0 x₁) (c : ℝ) : ℝ → ℝ :=
  curveIntegrand f.val.1 ∘ depthByAngle c

theorem descentAngleContinuous (down : 0 < x₁) (f : differentiableCurves 0 x₁) :
    ContinuousOn (descentAngle f) (arcInterval f) :=
  Real.continuous_arctan.comp_continuousOn ((curveIntegrandContinuous f.val.2).comp
    (depthByArcContinuous down.le f) (descentArcSurjective down.le f).mapsTo_invFunOn)

theorem depthByAngleDerivative (c φ : ℝ) :
    HasDerivAt (depthByAngle c) (2 * Real.sin φ * Real.cos φ / c ^ 2) φ := by
  have square := (Real.hasDerivAt_sin φ).pow 2
  norm_num at square
  exact square.div_const _

-- The image of the angle parameter lies in the original depth
-- interval, so the chain rule applies even at its endpoints.
theorem descentAngleChainRule (down : 0 < x₁)
    (depth : ∀ s ∈ arcInterval f, depthByAngle c (descentAngle f s) = depthByArc f s)
    (φ : ℝ) (inside : φ ∈ descentAngles f) :
    HasDerivWithinAt (horizontalByAngle f c)
      (2 * Real.sin φ ^ 2 / c ^ 2) (descentAngles f) φ := by
  have maps : MapsTo (depthByAngle c) (descentAngles f) (Icc 0 x₁) := by
    rintro _ ⟨s, member, rfl⟩
    rw [depth s member]
    exact (descentArcSurjective down.le f).mapsTo_invFunOn member
  have slope : HasDerivWithinAt (curveIntegrand f.val.1) (Real.tan φ)
      (Icc 0 x₁) (depthByAngle c φ) := by
    obtain ⟨s, member, rfl⟩ := inside
    have along := maps (mem_image_of_mem (descentAngle f) member)
    rw [(descentAngleDirection f s).2, ← depth s member, curveIntegrandAt _ along]
    exact f.property ⟨_, along⟩
  have chain := slope.comp φ (depthByAngleDerivative c φ).hasDerivWithinAt maps
  have positive : 0 < Real.cos φ := by
    obtain ⟨s, _, rfl⟩ := inside
    exact Real.cos_arctan_pos _
  have simplify : Real.tan φ * (2 * Real.sin φ * Real.cos φ / c ^ 2) =
      2 * Real.sin φ ^ 2 / c ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, ← mul_assoc, div_mul_eq_mul_div,
      div_mul_cancel₀ _ positive.ne']
    ring
  rw [simplify] at chain
  exact chain

-- Keep both parameterizations of the same points in the result.
theorem p110_l40 (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧
      (∀ s ∈ arcInterval f, Real.sin (descentAngle f s) = c * Real.sqrt (depthByArc f s) ∧
        depthByAngle c (descentAngle f s) = depthByArc f s ∧
        horizontalByAngle f c (descentAngle f s) = horizontalByArc f s) ∧
      ∀ φ ∈ descentAngles f, HasDerivWithinAt (horizontalByAngle f c)
        (2 * Real.sin φ ^ 2 / c ^ 2) (descentAngles f) φ := by
  obtain ⟨c, nonzero, position⟩ := formula_10_89 gravity down separate fixed extremum
  have depth (s : ℝ) (inside : s ∈ arcInterval f) :
      depthByAngle c (descentAngle f s) = depthByArc f s := by
    rw [(position s inside).2, depthByAngle, one_div, div_eq_mul_inv, mul_comm]
  refine ⟨c, nonzero, ?_, descentAngleChainRule down depth⟩
  intro s inside
  exact ⟨(position s inside).1, depth s inside,
    congrArg (curveIntegrand f.val.1) (depth s inside)⟩

abbrev HorizontalDescentDerivativeByAngle := @p110_l40

end
end Zorich.MathematicalAnalysis2.Chapter10
