import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem exercise_8_4 {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => (b^x-1)/x) (𝓝[≠] 0) (𝓝 (log b)) ∧
    Tendsto (fun x : ℝ => log (1+x)/x) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun x : ℝ => (1+x)^(1/x)) (𝓝[≠] 0) (𝓝 (exp 1)) ∧
    ∀ t : ℝ, Tendsto (fun n : ℕ => (1+t/n)^n) atTop (𝓝 (exp t)) := by
  have L : Tendsto (fun x : ℝ => log (1+x)/x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_log one_ne_zero))
  refine ⟨?_, L, ?_, tendsto_one_add_div_pow_exp⟩
  · simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp ((hasDerivAt_id' (0:ℝ)).const_rpow hb))
  · apply L.rexp.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))]
      with x hx
    rw [rpow_def_of_pos (by linarith : 0 < 1+x),one_div,div_eq_mul_inv]
noncomputable abbrev BasicLimits := @exercise_8_4

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
