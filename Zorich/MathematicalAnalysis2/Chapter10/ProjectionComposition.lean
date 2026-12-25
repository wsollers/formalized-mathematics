import Zorich.MathematicalAnalysis2.Chapter10.CompositionNorm
import Zorich.MathematicalAnalysis2.Chapter10.EllipsoidAxes

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

abbrev PlaneOperator := continuousLinearSubspace ℝ (EuclideanCoordinates 2) (EuclideanCoordinates 2)

-- Retain only the component on the indicated coordinate axis.
def axisProjection (i : Fin 2) : PlaneOperator := by
  let P : Module.End ℝ (EuclideanCoordinates 2) :=
    { toFun := fun x => x i • EuclideanSpace.basisFun (Fin 2) ℝ i
      map_add' := by
        intro x y
        simp [add_smul]
      map_smul' := by
        intro c x
        simp [mul_smul] }
  exact ⟨P, (finiteLinearNorm_iff_continuous P).mp (finiteLinearTransformationNorm P)⟩

theorem axisProjection_apply (i : Fin 2) (x : EuclideanCoordinates 2) :
    (axisProjection i).val x = x i • EuclideanSpace.basisFun (Fin 2) ℝ i := rfl

theorem axisProjection_idempotent (i : Fin 2) :
    composeContinuousLinear (axisProjection i) (axisProjection i) = axisProjection i := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (axisProjection i).val ((axisProjection i).val x) = _
  simp [axisProjection_apply, EuclideanSpace.basisFun_apply]

-- Formula (10.26). Projection does not increase length and fixes
-- the corresponding unit vector.
theorem axisProjection_norm (i : Fin 2) :
    continuousLinearNorm ℝ _ _ (axisProjection i) = 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have unit : ‖e i‖ = 1 := e.orthonormal.1 i
  have fixed : (axisProjection i).val (e i) = e i := by
    simp [axisProjection_apply, e, EuclideanSpace.basisFun_apply]
  have norm : linearTransformationNorm (axisProjection i).val = 1 := by
    rw [(formula_10_26 _).1.trans (formula_10_26 _).2]
    apply le_antisymm
    · apply iSup₂_le
      intro x length
      change ENNReal.ofReal ‖x i • e i‖ ≤ 1
      rw [norm_smul, unit, mul_one]
      exact (ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le x i).trans_eq length)).trans_eq
        ENNReal.ofReal_one
    refine le_iSup₂_of_le (e i) unit ?_
    rw [fixed, unit, ENNReal.ofReal_one]
  rw [continuousLinearNorm, norm, ENNReal.toReal_one]

-- PDF 77:50–51. The second projection annihilates every vector
-- on the first axis. Hence the strict inequality reads 0 < 1 · 1.
theorem exercise_10_2_6 :
    ∃ A B : PlaneOperator, composeContinuousLinear A A = A ∧ composeContinuousLinear B B = B ∧
      continuousLinearNorm ℝ _ _ (composeContinuousLinear B A) <
        continuousLinearNorm ℝ _ _ B * continuousLinearNorm ℝ _ _ A := by
  refine ⟨axisProjection 0, axisProjection 1, axisProjection_idempotent 0,
    axisProjection_idempotent 1, ?_⟩
  have zero : composeContinuousLinear (axisProjection 1) (axisProjection 0) = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (axisProjection 1).val ((axisProjection 0).val x) = 0
    simp [axisProjection_apply, EuclideanSpace.basisFun_apply]
  rw [zero, axisProjection_norm, axisProjection_norm, one_mul]
  unfold continuousLinearNorm
  rw [(formula_10_26 _).1]
  simp

abbrev StrictNormBoundForCoordinateProjections := exercise_10_2_6

end
end Zorich.MathematicalAnalysis2.Chapter10
