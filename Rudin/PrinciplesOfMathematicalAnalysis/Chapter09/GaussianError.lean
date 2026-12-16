import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Gaussian
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.CosineError

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real MeasureTheory

theorem example_9_43_integral_error (t h : ℝ) :
    |example_9_43_cos (t+h) - example_9_43_cos t - h * example_9_43_sin t| ≤
      h^2 * ∫ x : ℝ, x^2 * exp (-x^2) := by
  obtain ⟨a,b,_⟩ := example_9_43_derivative t
  have c := (example_9_43_derivative (t+h)).1
  have d : Integrable (fun x : ℝ => x^2 * exp (-x^2)) := by
    simpa [Real.rpow_two] using integrable_rpow_mul_exp_neg_mul_sq
      (by norm_num : (0:ℝ) < 1) (by norm_num : (-1:ℝ) < 2)
  unfold example_9_43_cos example_9_43_sin
  have S := integral_sub (c.sub a) (b.const_mul h)
  simp only [Pi.sub_apply] at S
  rw [← integral_sub c a, ← integral_const_mul, ← S,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((c.sub a).sub (b.const_mul h)).norm (d.const_mul _) ?_)
  intro x
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  have q := mul_le_mul_of_nonneg_left (example_9_43_error (x*t) (x*h)) (exp_pos (-x^2)).le
  rw [← abs_of_pos (exp_pos (-x^2)), ← abs_mul] at q
  rw [abs_of_pos (exp_pos (-x^2))] at q
  convert! q using 1
  · congr 1
    rw [mul_add x t h]
    ring
  · ring
noncomputable abbrev GaussianQuotientError := @example_9_43_integral_error

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
