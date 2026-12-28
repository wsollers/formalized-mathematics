import Zorich.MathematicalAnalysis2.Chapter10.DescentArcElement
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {x₁ g : ℝ}

-- PDF 109:49–110:4. The factor 1/√(2g) is independent of depth.
-- The remaining integrand has an integrable singularity at release.
def descentIntegrand (f : differentiableCurves 0 x₁) (x : ℝ) : ℝ :=
  Real.sqrt ((1 + curveIntegrand f.val.2 x ^ 2) / x)

def descentTime (g : ℝ) (f : differentiableCurves 0 x₁) (x : ℝ) : ℝ :=
  1 / Real.sqrt (2 * g) * ∫ s in (0 : ℝ)..x, descentIntegrand f s

theorem descentIntegrable (f : differentiableCurves 0 x₁) {x : ℝ} (inside : x ∈ Icc 0 x₁) :
    IntervalIntegrable (descentIntegrand f) volume 0 x := by
  have speed : ContinuousOn (fun s => graphSpeed (curveIntegrand f.val.2 s)) (uIcc 0 x) := by
    rw [uIcc_of_le inside.1]
    have slope := (curveIntegrandContinuous f.val.2).mono (Icc_subset_Icc_right inside.2)
    exact (continuousOn_const.add (slope.pow 2)).sqrt
  have singular : IntervalIntegrable (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  apply (singular.continuousOn_mul speed).congr_uIoo
  intro s member
  rw [uIoo_of_le inside.1] at member
  change graphSpeed (curveIntegrand f.val.2 s) * s ^ (-(1 / 2 : ℝ)) = descentIntegrand f s
  rw [Real.rpow_neg member.1.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    descentIntegrand, Real.sqrt_div' _ member.1.le]
  rfl

theorem descentTimeContinuous (down : 0 < x₁) (g : ℝ) (f : differentiableCurves 0 x₁) :
    ContinuousOn (descentTime g f) (Icc 0 x₁) := by
  have primitive := intervalIntegral.continuousOn_primitive_interval'
    (descentIntegrable f (right_mem_Icc.mpr down.le)) left_mem_uIcc
  rw [uIcc_of_le down.le] at primitive
  exact continuousOn_const.mul primitive

-- Away from release the integrand is continuous, so ordinary
-- differentiation recovers the ratio of arc element to speed.
theorem descentTimeDerivative (gravity : 0 < g) (f : differentiableCurves 0 x₁)
    {x : ℝ} (inside : x ∈ Ioo 0 x₁) : HasDerivAt (descentTime g f)
      (graphSpeed (curveIntegrand f.val.2 x) / Real.sqrt (2 * g * x)) x := by
  have continuous : ContinuousOn (descentIntegrand f) (Ioo 0 x₁) := by
    have slope := (curveIntegrandContinuous f.val.2).mono Ioo_subset_Icc_self
    exact ((continuousOn_const.add (slope.pow 2)).div continuousOn_id
      (fun _ member => member.1.ne')).sqrt
  have primitive := intervalIntegral.integral_hasDerivAt_right
    (descentIntegrable f (Ioo_subset_Icc_self inside))
    (continuous.stronglyMeasurableAtFilter isOpen_Ioo x inside)
    (continuous.continuousAt (isOpen_Ioo.mem_nhds inside))
  have scale : graphSpeed (curveIntegrand f.val.2 x) / Real.sqrt (2 * g * x) =
      1 / Real.sqrt (2 * g) * descentIntegrand f x := by
    rw [Real.sqrt_mul (by positivity), descentIntegrand, Real.sqrt_div' _ inside.1.le, graphSpeed]
    ring
  rw [scale]
  exact primitive.const_mul _

end
end Zorich.MathematicalAnalysis2.Chapter10
