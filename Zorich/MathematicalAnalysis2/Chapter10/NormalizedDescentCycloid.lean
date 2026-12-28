import Zorich.MathematicalAnalysis2.Chapter10.CycloidParameterOrigin

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 111:13–22. First translate the parameter so that t = 0
-- corresponds to the origin. The horizontal coordinate there is
-- exactly the remaining additive constant, hence that constant is zero.
def descentCycloid (a t : ℝ) : ℝ × ℝ :=
  (a * (1 - Real.cos t), a * (t - Real.sin t))

theorem cycloidTranslationZero {a b : ℝ} (origin : cycloidHorizontal a b 0 = 0) :
    b = 0 := by
  simpa [cycloidHorizontal] using origin

theorem normalizedCycloid {a b t₀ : ℝ} (nonzero : a ≠ 0) (release : cycloidDepth a t₀ = 0)
    (origin : cycloidHorizontal a b t₀ = 0) (t : ℝ) :
    (cycloidDepth a (t + t₀), cycloidHorizontal a b (t + t₀)) = descentCycloid a t := by
  obtain ⟨_, shift, _, initial, coordinates⟩ := p111_l11 nonzero release origin
  have zero := cycloidTranslationZero initial
  obtain ⟨depth, horizontal⟩ := coordinates t
  rw [depth, horizontal, zero, cycloidHorizontal, add_zero]
  rfl

-- For a graph released at P₀ = (0,0) the original signed
-- angle already vanishes at release. Thus t = 2φ itself
-- gives the normalized parameter on the entire arc.
theorem formula_10_92 {x₁ g B : ℝ} {f : differentiableCurves 0 x₁}
    (gravity : 0 < g) (down : 0 < x₁) (separate : 0 ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le 0 B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le 0 B) f) :
    ∃ a : ℝ, 0 < a ∧ 2 * descentAngle f 0 = 0 ∧
      ∀ s ∈ arcInterval f,
        (depthByArc f s, horizontalByArc f s) = descentCycloid a (2 * descentAngle f s) := by
  obtain ⟨c, _, positive, coordinates⟩ := formula_10_91_corrected gravity down separate fixed extremum
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  have left := left_mem_Icc.mpr down.le
  have length := descentArcStrict f left (right_mem_Icc.mpr down.le) down
  rw [start] at length
  have release : (0 : ℝ) ∈ arcInterval f := left_mem_Icc.mpr length.le
  have depthZero := depthByArcLeft f left
  rw [start] at depthZero
  have horizontalZero : horizontalByArc f 0 = 0 := by
    rw [horizontalByArc, Function.comp_apply, depthZero, curveIntegrandAt _ left, fixed.1]
  have angleZero : 2 * descentAngle f 0 = 0 := by
    have sine := (coordinates 0 release).1
    rw [depthZero, Real.sqrt_zero, mul_zero] at sine
    have range := (descentAngleDirection f 0).1
    rw [← Real.arcsin_sin range.1.le range.2.le, sine, Real.arcsin_zero, mul_zero]
  obtain ⟨_, first, second⟩ := coordinates 0 release
  rw [depthZero, angleZero] at first
  rw [horizontalZero, angleZero] at second
  refine ⟨cycloidScale c, positive, angleZero, fun s inside => ?_⟩
  obtain ⟨_, depth, horizontal⟩ := coordinates s inside
  rw [depth, horizontal]
  simpa only [add_zero] using
    normalizedCycloid positive.ne' first.symm second.symm (2 * descentAngle f s)

abbrev NormalizedDescentCycloid := @formula_10_92

end
end Zorich.MathematicalAnalysis2.Chapter10
