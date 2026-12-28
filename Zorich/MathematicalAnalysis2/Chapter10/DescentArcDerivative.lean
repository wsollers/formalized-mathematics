import Zorich.MathematicalAnalysis2.Chapter10.DepthByArcLength
import Zorich.MathematicalAnalysis2.Chapter10.DescentFirstIntegral

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology

variable {x₁ g A B : ℝ} {f : differentiableCurves 0 x₁}

-- PDF 110:21–25. The difference quotients for x(s) are
-- reciprocals of those for s(x), whose limit is strictly positive
-- by (10.84). The same argument handles the one-sided limits.
theorem depthByArcDerivative (ordered : 0 ≤ x₁)
    {s : ℝ} (inside : s ∈ arcInterval f) :
    HasDerivWithinAt (depthByArc f) (graphSpeed (curveIntegrand f.val.2 (depthByArc f s)))⁻¹
      (arcInterval f) s := by
  have maps : MapsTo (depthByArc f) (arcInterval f) (Icc 0 x₁) :=
    (descentArcSurjective ordered f).mapsTo_invFunOn
  have inverse : RightInvOn (depthByArc f) (descentArc f) (arcInterval f) :=
    (descentArcSurjective ordered f).rightInvOn_invFunOn
  have approach : Tendsto (depthByArc f) (𝓝[arcInterval f \ {s}] s)
      (𝓝[Icc 0 x₁ \ {depthByArc f s}] (depthByArc f s)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(depthByArcContinuous ordered f s inside).mono
      sdiff_subset, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t member
    refine ⟨maps member.1, fun same => member.2 ?_⟩
    exact (inverse member.1).symm.trans ((congrArg (descentArc f) same).trans (inverse inside))
  have direct := hasDerivWithinAt_iff_tendsto_slope.mp (descentArcDerivative f (maps inside))
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine ((direct.comp approach).inv₀ (graphSpeed_positive _).ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t member
  simp only [Function.comp_apply, slope_def_field, inverse member.1, inverse inside, inv_div]

def horizontalByArc (f : differentiableCurves 0 x₁) : ℝ → ℝ :=
  curveIntegrand f.val.1 ∘ depthByArc f

-- Differentiate y(s) = f(x(s)) using the arc element.
theorem horizontalByArcDerivative (ordered : 0 ≤ x₁)
    {s : ℝ} (inside : s ∈ arcInterval f) :
    HasDerivWithinAt (horizontalByArc f) (graphSpeedSlope (curveIntegrand f.val.2 (depthByArc f s)))
      (arcInterval f) s := by
  have maps : MapsTo (depthByArc f) (arcInterval f) (Icc 0 x₁) :=
    (descentArcSurjective ordered f).mapsTo_invFunOn
  have horizontal : HasDerivWithinAt (curveIntegrand f.val.1) (curveIntegrand f.val.2 (depthByArc f s))
      (Icc 0 x₁) (depthByArc f s) := by
    rw [curveIntegrandAt _ (maps inside)]
    exact f.property ⟨_, maps inside⟩
  rw [graphSpeedSlope, div_eq_mul_inv]
  exact horizontal.comp s (depthByArcDerivative ordered inside) maps

-- The change of parameter preserves the integration constant.
theorem descentEquationByArc (down : 0 < x₁) (f : differentiableCurves 0 x₁) (c : ℝ) :
    (∀ x ∈ Icc 0 x₁, graphSpeedSlope (curveIntegrand f.val.2 x) = c * Real.sqrt x) ↔
    ∀ s ∈ arcInterval f, HasDerivWithinAt (horizontalByArc f)
      (c * Real.sqrt (depthByArc f s)) (arcInterval f) s := by
  constructor
  · intro identity s inside
    have member : depthByArc f s ∈ Icc 0 x₁ :=
      (descentArcSurjective down.le f).mapsTo_invFunOn inside
    rw [← identity _ member]
    exact horizontalByArcDerivative down.le inside
  intro equation x inside
  have start : descentArc f 0 = 0 := intervalIntegral.integral_same
  have left : (0 : ℝ) ∈ Icc 0 x₁ := left_mem_Icc.mpr down.le
  have right : x₁ ∈ Icc 0 x₁ := right_mem_Icc.mpr down.le
  have positive := descentArcStrict f left right down
  rw [start] at positive
  have increasing := (descentArcStrict f).monotoneOn
  have member : descentArc f x ∈ arcInterval f :=
    ⟨start ▸ increasing left inside inside.1, increasing inside right inside.2⟩
  have unique := uniqueDiffOn_Icc positive _ member
  have same := UniqueDiffWithinAt.eq_deriv _ unique (horizontalByArcDerivative down.le member)
    (equation _ member)
  rwa [depthByArcLeft f inside] at same

theorem formula_10_87 (gravity : 0 < g) (down : 0 < x₁) (separate : A ≠ B)
    (fixed : f ∈ fixedEndpointCurves down.le A B)
    (extremum : affineExtremum (travelTime g) (fixedEndpointCurves down.le A B) f) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ s ∈ arcInterval f,
      HasDerivWithinAt (horizontalByArc f) (c * Real.sqrt (depthByArc f s)) (arcInterval f) s := by
  obtain ⟨c, nonzero, identity⟩ := formula_10_86 gravity down separate fixed extremum
  exact ⟨c, nonzero, (descentEquationByArc down f c).mp identity⟩

abbrev HorizontalDescentDerivativeByArcLength := @formula_10_87

end
end Zorich.MathematicalAnalysis2.Chapter10
