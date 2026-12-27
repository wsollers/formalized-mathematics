import Zorich.MathematicalAnalysis2.Chapter10.ParabolicVariations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 108:21. Along c(x²−x) the third partial of v² is 2c(2x−1).
-- Its derivative is 4c everywhere, including at both endpoints.
private theorem velocityDerivativeOnParabola (c x : ℝ) (inside : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (velocityPartial (coordinateSquare 2) ∘ trajectory (parabolicPath c))
      (4 * c) (Icc (0 : ℝ) 1) x := by
  have slope : HasDerivAt (fun t => 2 * (c * (2 * t - 1))) (4 * c) x := by
    rw [show 4 * c = 2 * (c * (2 * 1)) by ring]
    exact ((((hasDerivAt_id' x).const_mul 2).sub_const 1).const_mul c).const_mul 2
  apply slope.hasDerivWithinAt.congr_of_mem _ inside
  intro t member
  rw [Function.comp_apply, velocityPartial, coordinateSquarePartial, trajectory,
    curveIntegrandAt _ member, curveIntegrandAt _ member]
  rfl

-- Replacing (f,f′) by the single argument ff′ loses information
-- even about the derivative of the third partial. The entire
-- product functions agree on the segment for the two signs.
theorem formula_10_79_obstruction :
    ∃ (L : LagrangianPoint → ℝ) (f g : differentiableCurves 0 1),
      continuousOrder ℝ univ L 2 ∧
      twiceContinuouslyDifferentiableCurve f ∧ twiceContinuouslyDifferentiableCurve g ∧
      f ∈ fixedEndpointCurves zero_le_one 0 0 ∧ g ∈ fixedEndpointCurves zero_le_one 0 0 ∧
      (∀ x : Icc (0 : ℝ) 1, f.val.1 x * f.val.2 x = g.val.1 x * g.val.2 x) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin (velocityPartial L ∘ trajectory f) (Icc (0 : ℝ) 1) x = 4 ∧
        derivWithin (velocityPartial L ∘ trajectory g) (Icc (0 : ℝ) 1) x = -4 := by
  refine ⟨coordinateSquare 2, parabolicPath 1, parabolicPath (-1), velocitySquareTwiceRegular,
    parabolicPathRegular _, parabolicPathRegular _, parabolicPathFixed _, parabolicPathFixed _,
    ?_, ?_⟩
  · intro x
    change 1 * (x.val ^ 2 - x.val) * (1 * (2 * x.val - 1)) =
      -1 * (x.val ^ 2 - x.val) * (-1 * (2 * x.val - 1))
    ring
  intro x inside
  have unique := uniqueDiffOn_Icc zero_lt_one x inside
  rw [(velocityDerivativeOnParabola 1 x inside).derivWithin unique,
    (velocityDerivativeOnParabola (-1) x inside).derivWithin unique]
  norm_num

abbrev ProductLosesVelocityDerivative := formula_10_79_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
