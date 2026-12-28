import Zorich.MathematicalAnalysis2.Chapter10.GraphLengthExtremal
import Mathlib.Topology.Order.IntermediateValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 109:19–22. Constancy of u/√(1+u²) forces constancy
-- of the square of u. On a nontrivial interval compare the
-- endpoints with their midpoint.
theorem normalizedSlopeNotConstant {u v : ℝ} (ordered : u < v) (c : ℝ) :
    ¬ ∀ t ∈ Icc u v, graphSpeedSlope t = c := by
  intro same
  have squares (t : ℝ) (inside : t ∈ Icc u v) : u ^ 2 = t ^ 2 := by
    have equal := (same u (left_mem_Icc.mpr ordered.le)).trans (same t inside).symm
    have square := congrArg (fun s => s ^ 2) equal
    change (u / graphSpeed u) ^ 2 = (t / graphSpeed t) ^ 2 at square
    rw [div_pow, div_pow, graphSpeed, graphSpeed, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), div_eq_div_iff (by positivity) (by positivity)] at square
    nlinarith
  have endpoints := squares v (right_mem_Icc.mpr ordered.le)
  have midpoint := squares ((u + v) / 2) ⟨by linarith, by linarith⟩
  nlinarith [sq_pos_of_pos (sub_pos.mpr ordered)]

-- All intermediate values of f′ would also satisfy (10.82).
theorem slopeConstantOfNormalized {g : ℝ → ℝ} (continuous : ContinuousOn g (Icc (0 : ℝ) 1))
    {c : ℝ} (normalized : ∀ x ∈ Icc (0 : ℝ) 1, graphSpeedSlope (g x) = c) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x = g 0 := by
  have impossible (x y : ℝ) (first : x ∈ Icc (0 : ℝ) 1) (last : y ∈ Icc (0 : ℝ) 1)
      (different : g x < g y) : False := by
    apply normalizedSlopeNotConstant different c
    intro t inside
    obtain ⟨s, member, rfl⟩ :=
      isPreconnected_Icc.intermediate_value first last continuous inside
    exact normalized s member
  intro x inside
  have left : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  exact le_antisymm (le_of_not_gt (impossible 0 x left inside))
    (le_of_not_gt (impossible x 0 inside left))

-- PDF 109:22–25. With constant slope the graph is a line.
-- The two zero endpoint values force its slope and intercept
-- to vanish.
theorem graphZeroOfConstantSlope {f : differentiableCurves 0 1}
    (fixed : f ∈ fixedEndpointCurves zero_le_one 0 0) {c : ℝ}
    (constant : ∀ x ∈ Icc (0 : ℝ) 1, curveIntegrand f.val.2 x = c) : f = 0 := by
  have slope (x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (curveIntegrand f.val.1) c (Icc (0 : ℝ) 1) x := by
    rw [← constant x inside, curveIntegrandAt _ inside]
    exact f.property ⟨x, inside⟩
  have left : curveIntegrand f.val.1 0 = 0 :=
    (curveIntegrandAt _ (left_mem_Icc.mpr zero_le_one)).trans fixed.1
  have right : curveIntegrand f.val.1 1 = 0 :=
    (curveIntegrandAt _ (right_mem_Icc.mpr zero_le_one)).trans fixed.2
  have value := constantDerivativeOnUnitInterval slope (right_mem_Icc.mpr zero_le_one)
  rw [left, right, sub_zero, one_mul] at value
  apply differentiableCurves_ext zero_lt_one
  apply ContinuousMap.ext
  intro x
  have line := constantDerivativeOnUnitInterval slope x.property
  rw [left, sub_zero, ← value, mul_zero, curveIntegrandAt _ x.property] at line
  exact line

theorem straightExtremal {f : differentiableCurves 0 1}
    (regular : twiceContinuouslyDifferentiableCurve f)
    (fixed : f ∈ fixedEndpointCurves zero_le_one 0 0)
    (extremum : affineExtremum graphLength (fixedEndpointCurves zero_le_one 0 0) f) :
    f = 0 := by
  obtain ⟨c, normalized⟩ := (formula_10_82 regular fixed extremum).2
  have constant := slopeConstantOfNormalized (c := c) (curveIntegrandContinuous f.val.2) normalized
  exact graphZeroOfConstantSlope fixed constant

end
end Zorich.MathematicalAnalysis2.Chapter10
