import Zorich.MathematicalAnalysis2.Chapter10.ParabolicVariations
import Zorich.MathematicalAnalysis2.Chapter10.EulerLagrangeEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter DifferentialTarget

-- PDF 111:27–28. Compare two solutions of the same boundary
-- value problem. The two stationary positions are u = 0 and
-- u = x² − x, and both give zero endpoint values.
def eulerTestPolynomial (z : LagrangianPoint) : ℝ :=
  z 1 ^ 3 * (z 1 - (z 0 ^ 2 - z 0)) ^ 2

-- Repackage a derivative in the operator space of §10.2.
private def bookOperator {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    (LagrangianPoint →L[ℝ] Y) →ₗ[ℝ] continuousLinearSubspace ℝ LagrangianPoint Y where
  toFun D := ⟨D.toLinearMap, D.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bookTangent {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : LagrangianPoint → Y} {z : LagrangianPoint} (d : DifferentiableAt ℝ F z) :
    definition_10_3_2 univ F z (bookOperator (fderiv ℝ F z)) :=
  ⟨by simp, fun h => F (z + h) - F z - fderiv ℝ F z h,
    fun _ _ => (add_sub_cancel _ _).symm,
    (hasFDerivAt_iff_isLittleO_nhds_zero.mp d.hasFDerivAt).mono nhdsWithin_le_nhds⟩

-- Check both stages of the book's C² hypothesis, including
-- continuity of the second derivative in the operator norm.
theorem eulerTestPolynomialRegular : continuousOrder ℝ univ eulerTestPolynomial 2 := by
  have projection (j : Fin 3) : ContDiff ℝ 2 (fun z : LagrangianPoint => z j) :=
    (⟨(variationalCoordinate j).val, (variationalCoordinate j).property⟩ :
      LagrangianPoint →L[ℝ] ℝ).contDiff
  have smooth : ContDiff ℝ 2 eulerTestPolynomial :=
    ((projection 1).pow 3).mul (((projection 1).sub
      (((projection 0).pow 2).sub (projection 0))).pow 2)
  let D := fun z => bookOperator (fderiv ℝ eulerTestPolynomial z)
  have first : ContDiff ℝ 1 D :=
    (bookOperator.toContinuousLinearMap.contDiff).comp
      (smooth.fderiv_right (by norm_num))
  apply (continuousOrder_iff_stages isOpen_univ 2).mpr
  simp only [continuousStages]
  refine ⟨D, fun z _ => bookTangent (smooth.differentiable (by norm_num) z),
    fun z => bookOperator (fderiv ℝ D z),
    fun z _ => bookTangent (first.differentiable one_ne_zero z), ?_⟩
  exact (bookOperator.continuous_of_finiteDimensional.comp
    (first.continuous_fderiv one_ne_zero)).continuousOn

end
end Zorich.MathematicalAnalysis2.Chapter10
