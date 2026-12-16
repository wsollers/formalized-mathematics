import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Rectangle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real MeasureTheory

theorem example_9_43_identity (a h : ℝ) (p : h ≠ 0) :
    (cos (a+h) - cos a) / h + sin a =
      h⁻¹ * ∫ t in a..a+h, sin a - sin t := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    (continuous_sin.intervalIntegrable _ _), integral_sin, intervalIntegral.integral_const,
    smul_eq_mul, add_sub_cancel_left]
  field_simp
  ring
noncomputable abbrev CosineQuotientIntegral := @example_9_43_identity

theorem example_9_43_error (a h : ℝ) :
    |cos (a+h) - cos a + h * sin a| ≤ h^2 := by
  by_cases p : h = 0
  · simp [p]
  obtain ⟨t,ht,e⟩ := helper_segment_mean (u := cos) (v := fun t => -sin t)
    (a := a) (b := a+h) (by simpa [eq_comm] using p) (fun x _ => hasDerivAt_cos x)
  have l := abs_sin_sub_sin_le a t
  have q := Real.dist_left_le_of_mem_uIcc (uIoo_subset_uIcc_self ht)
  rw [Real.dist_eq, Real.dist_eq, abs_sub_comm a (a+h), add_sub_cancel_left] at q
  rw [e, add_sub_cancel_left, show h * -sin t + h * sin a = h * (sin a - sin t) by ring,
    abs_mul, ← sq_abs h, sq]
  exact mul_le_mul_of_nonneg_left (l.trans q) (abs_nonneg _)
noncomputable abbrev CosineRemainderBound := @example_9_43_error

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
