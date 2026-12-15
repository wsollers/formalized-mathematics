import Zorich.MathematicalAnalysis1.AppendixB.Tangents
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Real

namespace Zorich.MathematicalAnalysis1.AppendixB
noncomputable section
open Set

-- B.3. Apply the mean value bound to the function minus its tangent's linear part.
theorem p588_l41_corrected {f : ℝ → ℝ} {r x L μ : ℝ}
    (hr : f r = 0) (hL : 0 ≤ L) (hμ : 0 < μ) (lower : μ ≤ |deriv f x|)
    (hd : ∀ y ∈ uIcc x r, DifferentiableAt ℝ f y)
    (lip : ∀ y ∈ uIcc x r, |deriv f y - deriv f x| ≤ L * |y-x|) :
    |NewtonStep f x - r| ≤ L / μ * |x-r|^2 := by
  let g := fun y => f y - deriv f x * y
  have dg (y) (hy : y ∈ uIcc x r) :
      HasDerivWithinAt g (deriv f y - deriv f x) (uIcc x r) y := by
    simpa [g, Pi.sub_def] using ((hd y hy).hasDerivAt.sub
      ((hasDerivAt_id' y).const_mul (deriv f x))).hasDerivWithinAt (s := uIcc x r)
  have b (y) (hy : y ∈ uIcc x r) : ‖deriv f y - deriv f x‖ ≤ L * |x-r| := by
    rw [Real.norm_eq_abs]
    exact (lip y hy).trans (mul_le_mul_of_nonneg_left
      ((abs_sub_left_of_mem_uIcc hy).trans_eq (abs_sub_comm r x)) hL)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    dg b (convex_Icc _ _) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm r x] at h
  have den := hμ.trans_le lower
  have ne := abs_pos.mp den
  have ident : NewtonStep f x - r = (g r - g x) / deriv f x := by
    unfold NewtonStep p588_l45 g
    rw [hr]
    field_simp
    <;> ring
  rw [ident, abs_div]
  calc
    _ ≤ L * |x-r| * |x-r| / μ := div_le_div₀ (by positivity) h hμ lower
    _ = _ := by ring
abbrev NewtonQuadraticError := @p588_l41_corrected

-- Count guaranteed decimal places by an error threshold, not a string prefix.
theorem p588_l40_corrected {e e' C : ℝ} (hC : 0 < C) (he : 0 ≤ e)
    (h : e' ≤ C * e^2) (k : ℕ) (hk : C * e < (1/10:ℝ)^k) :
    C * e' < (1/10:ℝ)^(2*k) := by
  calc
    C * e' ≤ C * (C * e^2) := mul_le_mul_of_nonneg_left h hC.le
    _ = (C * e)^2 := by ring
    _ < ((1/10:ℝ)^k)^2 := pow_lt_pow_left₀ hk (mul_nonneg hC.le he) (by decide)
    _ = _ := by rw [← pow_mul, Nat.mul_comm k 2]
abbrev ScaledDecimalAccuracyDoubles := @p588_l40_corrected

end
end Zorich.MathematicalAnalysis1.AppendixB
