import Zorich.MathematicalAnalysis2.Chapter10.DescentLagrangian
import Zorich.MathematicalAnalysis2.Chapter10.GraphLengthExtremal

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

-- PDF 112:43–46. Separate x⁻¹ᐟ² from the smooth graph speed
-- before applying the chain rule. This changes the linear
-- integration factor of Example 1.
def depthWeight (x : ℝ) := (Real.sqrt x)⁻¹

variable {b : ℝ}

theorem depthWeightIntegrable (ordered : 0 < b) :
    IntervalIntegrable depthWeight volume 0 b := by
  apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := b)
    (r := -(1 / 2 : ℝ)) (by norm_num)).congr_uIoo
  intro x member
  rw [uIoo_of_le ordered.le] at member
  simp only [depthWeight, Real.rpow_neg member.1.le, Real.sqrt_eq_rpow]

theorem weightedIntegrable (ordered : 0 < b) {g : ℝ → ℝ}
    (regular : ContinuousOn g (Icc 0 b)) :
    IntervalIntegrable (fun x => depthWeight x * g x) volume 0 b := by
  rw [← uIcc_of_le ordered.le] at regular
  exact (depthWeightIntegrable ordered).mul_continuousOn regular

private def weightedLinear (ordered : 0 < b) : ScalarCurve ℝ 0 b →ₗ[ℝ] ℝ where
  toFun g := ∫ x in (0 : ℝ)..b, depthWeight x * curveIntegrand g x
  map_add' f g := by
    rw [← intervalIntegral.integral_add
      (weightedIntegrable ordered (curveIntegrandContinuous f))
      (weightedIntegrable ordered (curveIntegrandContinuous g))]
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    simp only [curveIntegrandAt _ inside, ContinuousMap.add_apply, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x inside
    rw [uIcc_of_le ordered.le] at inside
    simp only [curveIntegrandAt _ inside, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm]

-- The integral of the weight bounds the norm of the operator.
def weightedIntegral (ordered : 0 < b) :
    continuousLinearSubspace ℝ (ScalarCurve ℝ 0 b) ℝ := by
  refine ⟨weightedLinear ordered,
    ((weightedLinear ordered).mkContinuous (∫ x in (0 : ℝ)..b, depthWeight x) ?_).continuous⟩
  intro g
  apply (intervalIntegral.norm_integral_le_integral_norm ordered.le).trans
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on ordered.le
    (weightedIntegrable ordered (curveIntegrandContinuous g)).norm
    ((depthWeightIntegrable ordered).mul_const ‖g‖)
  intro x inside
  have nonnegative : 0 ≤ depthWeight x := by unfold depthWeight; positivity
  rw [norm_mul, Real.norm_eq_abs (depthWeight x), abs_of_nonneg nonnegative,
    curveIntegrandAt _ inside]
  exact mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) nonnegative

theorem weightedFactorization (ordered : 0 < b) :
    formula_10_71 0 b descentLagrangian =
      (weightedIntegral ordered).val ∘ formula_10_73 (velocityPartialRegular graphLengthRegularity).1 := by
  funext f
  change (∫ x in (0 : ℝ)..b, descentIntegrand f x) =
    ∫ x in (0 : ℝ)..b, depthWeight x * curveIntegrand
      (formula_10_73 (velocityPartialRegular graphLengthRegularity).1 f) x
  apply intervalIntegral.integral_congr
  intro x inside
  rw [uIcc_of_le ordered.le] at inside
  simp only [curveIntegrandAt _ inside]
  change descentIntegrand f x = depthWeight x * graphSpeed (curveIntegrand f.val.2 x)
  rw [descentIntegrand, Real.sqrt_div' _ inside.1, depthWeight, graphSpeed, div_eq_mul_inv, mul_comm]

end
end Zorich.MathematicalAnalysis2.Chapter10
