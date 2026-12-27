import Zorich.MathematicalAnalysis2.Chapter10.WrongIncrementSegment

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

-- PDF 107:26 and 61. For L(x,u,v) = v² the third numerical
-- partial is 2v. Holding the other two arguments fixed leaves
-- the ordinary derivative of the square function.
private theorem velocitySquarePartial (z : LagrangianPoint) :
    lagrangianPartial (coordinateSquare 2) z 2 = 2 * z 2 := by
  have slice : definition_10_3_3 (coordinateSquare 2) z 2 = fun t : ℝ => t ^ 2 := by
    funext t
    rw [formula_10_44]
    change (Function.update z.ofLp 2 t 2) ^ 2 = t ^ 2
    rw [Function.update_self]
  rw [lagrangianPartial, slice, (hasDerivAt_pow 2 (z 2)).deriv]
  norm_num

private def straightPath (c : ℝ) : differentiableCurves 0 1 := by
  let f : ScalarCurve ℝ 0 1 := ⟨fun t => c * t.val, continuous_const.mul continuous_subtype_val⟩
  refine ⟨(f, ContinuousMap.const _ c), fun x => ?_⟩
  have slope : HasDerivAt (fun t => c * t) c x.val := by
    simpa using (hasDerivAt_id' x.val).const_mul c
  exact slope.hasDerivWithinAt.congr_of_mem (fun _ member => curveIntegrandAt f member) x.property

-- The two paths t ↦ 0 and t ↦ t start together, so their
-- products f(0)f′(0) agree although the third partial differs.
theorem formula_10_76_obstruction :
    ∃ L : LagrangianPoint → ℝ, definition_10_4_1 ℝ univ L ∧
      ¬ ∃ G : ℝ → ℝ → ℝ, ∀ (f : differentiableCurves 0 1) (x : Icc (0 : ℝ) 1),
        lagrangianPartial L (trajectory f x.val) 2 = G x (f.val.1 x * f.val.2 x) := by
  refine ⟨coordinateSquare 2, coordinateSquareSmooth 2, ?_⟩
  rintro ⟨G, factors⟩
  let x : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have test (c : ℝ) : 2 * c = G 0 0 := by
    have value := factors (straightPath c) x
    rw [velocitySquarePartial, trajectory, curveIntegrandAt _ x.property,
      curveIntegrandAt _ x.property] at value
    change 2 * c = G 0 (c * 0 * c) at value
    simpa using value
  linarith [test 0, test 1]

abbrev ProductLosesVelocity := formula_10_76_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
