import Zorich.MathematicalAnalysis2.Chapter10.ScalarCurves
import Zorich.MathematicalAnalysis2.Chapter10.FunctionalsAndOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b : ℝ}

-- PDF 67:3–6. Extend f by zero to use interval integrals. Only the
-- given values on the closed segment enter the integral.
def curveIntegrand (f : ScalarCurve ℝ a b) : ℝ → ℝ :=
  Function.extend Subtype.val f 0

theorem curveIntegrandAt (f : ScalarCurve ℝ a b) {t : ℝ} (inside : t ∈ Icc a b) :
    curveIntegrand f t = f ⟨t,inside⟩ :=
  Subtype.val_injective.extend_apply f 0 ⟨t,inside⟩

theorem curveIntegrandContinuous (f : ScalarCurve ℝ a b) :
    ContinuousOn (curveIntegrand f) (Icc a b) := by
  rw [continuousOn_iff_continuous_restrict]
  have restriction : (Icc a b).restrict (curveIntegrand f) = f :=
    funext fun x => curveIntegrandAt f x.property
  rw [restriction]
  exact f.continuous

-- Additivity uses the integrability of both continuous functions.
-- A constant factor passes through the integral by homogeneity.
theorem integralIsLinear {x : ℝ} (inside : x ∈ Icc a b) :
    definition_10_2_1 ℝ (fun f : ScalarCurve ℝ a b => ∫ t in a..x, curveIntegrand f t) := by
  have segment : uIcc a x ⊆ Icc a b := by
    rw [uIcc_of_le inside.1]
    exact Icc_subset_Icc_right inside.2
  have integrable (f : ScalarCurve ℝ a b) :
      IntervalIntegrable (curveIntegrand f) volume a x :=
    ((curveIntegrandContinuous f).mono segment).intervalIntegrable
  constructor
  · intro f g
    rw [← intervalIntegral.integral_add (integrable f) (integrable g)]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [curveIntegrandAt _ (segment ht), ContinuousMap.add_apply]
  intro c f
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [curveIntegrandAt _ (segment ht), ContinuousMap.smul_apply, smul_eq_mul]

theorem example_10_2_3 (ab : a ≤ b) :
    ∃! A : linearFunctionals ℝ (ScalarCurve ℝ a b),
      ∀ f, A f = ∫ t in a..b, curveIntegrand f t := by
  obtain ⟨A,formula,unique⟩ := linearTransformation_iff_unique_map.mp
    (integralIsLinear (right_mem_Icc.mpr ab))
  exact ⟨A, fun f => congrFun formula f, fun B agrees => unique B (funext agrees)⟩

abbrev DefiniteIntegralFunctional := @example_10_2_3

end
end Zorich.MathematicalAnalysis2.Chapter10
