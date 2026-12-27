import Zorich.MathematicalAnalysis2.Chapter10.VariationByParts
import Zorich.MathematicalAnalysis2.Chapter10.VelocityLoss

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set DifferentialTarget

-- PDF 108:21,24–25. The test L(x,u,v) = v² satisfies even the
-- stronger regularity in (10.79). Its first derivative depends
-- linearly on the point, so the next derivative is constant.
theorem velocitySquareTwiceRegular : continuousOrder ℝ univ (coordinateSquare 2) 2 := by
  let projection := variationalCoordinate 2
  let D : continuousLinearSubspace ℝ LagrangianPoint
      (continuousLinearSubspace ℝ LagrangianPoint ℝ) :=
    ⟨{ toFun := fun z => (2 * z 2) • projection
       map_add' := by
         intro z w
         change (2 * (z 2 + w 2)) • projection = _
         rw [mul_add, add_smul]
       map_smul' := by
         intro c z
         change (2 * (c * z 2)) • projection = c • (2 * z 2) • projection
         rw [mul_left_comm, mul_smul] },
      (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)).smul
        continuous_const⟩
  apply (continuousOrder_iff_stages isOpen_univ 2).mpr
  simp only [continuousStages]
  refine ⟨D.val, ?_, fun _ => D, ?_, continuousOn_const⟩
  · intro z _
    obtain ⟨d, value⟩ := coordinateSquareDerivative 2 z
    have tangent := differentialAt_spec d
    rw [value] at tangent
    exact tangent
  intro z _
  obtain ⟨d, value⟩ := example_10_3_2 D z
  have tangent := differentialAt_spec d
  rwa [value] at tangent

-- The curves c(x²−x) have the same fixed endpoints for every c.
def parabolicPath (c : ℝ) : differentiableCurves 0 1 := by
  let f : ScalarCurve ℝ 0 1 := ⟨fun x => c * (x.val ^ 2 - x.val), by fun_prop⟩
  let v : ScalarCurve ℝ 0 1 := ⟨fun x => c * (2 * x.val - 1), by fun_prop⟩
  refine ⟨(f, v), fun x => ?_⟩
  have slope : HasDerivAt (fun t => c * (t ^ 2 - t)) (c * (2 * x.val - 1)) x.val := by
    simpa using ((hasDerivAt_pow 2 x.val).sub (hasDerivAt_id' x.val)).const_mul c
  exact slope.hasDerivWithinAt.congr_of_mem (fun _ member => curveIntegrandAt f member) x.property

theorem parabolicPathRegular (c : ℝ) : twiceContinuouslyDifferentiableCurve (parabolicPath c) := by
  refine ⟨⟨((parabolicPath c).val.2, ContinuousMap.const _ (c * 2)), fun x => ?_⟩, rfl⟩
  have slope : HasDerivAt (fun t => c * (2 * t - 1)) (c * 2) x.val := by
    simpa using (((hasDerivAt_id' x.val).const_mul 2).sub_const 1).const_mul c
  exact slope.hasDerivWithinAt.congr_of_mem
    (fun _ member => curveIntegrandAt (parabolicPath c).val.2 member) x.property

theorem parabolicPathFixed (c : ℝ) :
    parabolicPath c ∈ fixedEndpointCurves zero_le_one 0 0 := by
  change c * (0 ^ 2 - 0) = 0 ∧ c * (1 ^ 2 - 1) = 0
  norm_num

end
end Zorich.MathematicalAnalysis2.Chapter10
