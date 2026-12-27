import Zorich.MathematicalAnalysis2.Chapter10.LagrangianRemainder

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set

variable {a b : ℝ} {L : LagrangianPoint → ℝ}

-- PDF 107:50–54. The independent variable stays fixed. Only
-- the position and velocity acquire increments.
def trajectoryVariation (h : differentiableCurves a b) (x : Icc a b) : LagrangianPoint :=
  WithLp.toLp 2 ![0, h.val.1 x, h.val.2 x]

theorem trajectory_add (f h : differentiableCurves a b) (x : Icc a b) :
    trajectory (f + h) x.val = trajectory f x.val + trajectoryVariation h x := by
  unfold trajectory
  rw [curveIntegrandAt _ x.property, curveIntegrandAt _ x.property,
    curveIntegrandAt _ x.property, curveIntegrandAt _ x.property]
  ext i
  fin_cases i
  · exact (add_zero x.val).symm
  · rfl
  rfl

theorem trajectoryVariation_bound (h : differentiableCurves a b) (x : Icc a b) :
    ‖(trajectoryVariation h x).ofLp‖ ≤ ‖h‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg h)).mpr
  rw [differentiableCurves_norm]
  intro i
  fin_cases i
  · exact (norm_zero : ‖(0 : ℝ)‖ = 0).le.trans (le_max_of_le_left (norm_nonneg _))
  · exact (h.val.1.norm_coe_le_norm x).trans (le_max_left _ _)
  exact (h.val.2.norm_coe_le_norm x).trans (le_max_right _ _)

-- The coefficients of the linear part are fixed continuous
-- functions of x once the base curve f is fixed.
def partialAlongCurve (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) (i : Fin 3) : ScalarCurve ℝ a b :=
  ⟨fun x => lagrangianPartial L (trajectory f x.val) i,
    (lagrangianPartial_continuous smooth i).comp
      (continuousOn_iff_continuous_restrict.mp (trajectoryContinuous f))⟩

def integrandDifferential (smooth : definition_10_4_1 ℝ univ L)
    (f : differentiableCurves a b) :
    continuousLinearSubspace ℝ (differentiableCurves a b) (ScalarCurve ℝ a b) := by
  let A := partialAlongCurve smooth f 1
  let B := partialAlongCurve smooth f 2
  refine ⟨{ toFun := fun h => A * h.val.1 + B * h.val.2
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro h k
    change A * (h.val.1 + k.val.1) + B * (h.val.2 + k.val.2) = _
    rw [mul_add, mul_add, add_add_add_comm]
  · intro c h
    change A * (c • h.val.1) + B * (c • h.val.2) = c • (A * h.val.1 + B * h.val.2)
    rw [smul_add, mul_smul_comm, mul_smul_comm]
  exact (continuous_const.mul (continuous_fst.comp continuous_subtype_val)).add
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))

theorem integrandDifferential_sum (smooth : definition_10_4_1 ℝ univ L)
    (f h : differentiableCurves a b) (x : Icc a b) :
    (integrandDifferential smooth f).val h x =
      ∑ i, lagrangianPartial L (trajectory f x.val) i * trajectoryVariation h x i := by
  rw [Fin.sum_univ_three]
  change _ = _ * (0 : ℝ) + _ + _
  rw [mul_zero, zero_add]
  rfl

end
end Zorich.MathematicalAnalysis2.Chapter10
