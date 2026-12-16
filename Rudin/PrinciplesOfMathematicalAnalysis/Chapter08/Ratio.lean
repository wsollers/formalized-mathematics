import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section

open Real

theorem exercise_8_30 (c : ℝ) :
    Tendsto (fun x : ℝ => Gamma (x + c) / (x ^ c * Gamma x)) atTop (𝓝 1) := by
  have U : Tendsto (fun x : ℝ => 1 + c / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds (x := c) |>.div_atTop tendsto_id)
  have T := (((((theorem_8_22.comp (tendsto_atTop_add_const_right atTop c tendsto_id)).div
    theorem_8_22 one_ne_zero).mul (tendsto_one_add_div_rpow_exp c)).mul
    (U.rpow_const (p := c) (Or.inl one_ne_zero))).div_const (exp c)).div U.sqrt (by simp)
  simp only [div_one, one_mul, Real.one_rpow, mul_one, div_self (exp_pos c).ne', sqrt_one] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_gt_atTop (-c)] with x hx h
  have y : 0 < x + c := by linarith
  simp only [Pi.div_apply, Function.comp_apply, id_eq, Gamma_add_one hx.ne', Gamma_add_one y.ne']
  rw [show 1 + c / x = (x + c) / x by field_simp,
    Real.rpow_add (by positivity : 0 < (x+c)/exp 1),
    div_rpow y.le (exp_pos 1).le, div_rpow y.le (exp_pos 1).le,
    div_rpow hx.le (exp_pos 1).le, div_rpow y.le hx.le, div_rpow y.le hx.le,
    ← exp_mul, ← exp_mul, one_mul, one_mul, Real.sqrt_div y.le,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * π), Real.sqrt_mul (by positivity : 0 ≤ 2 * π)]
  have gx := Gamma_pos_of_pos hx
  have gy := Gamma_pos_of_pos y
  field_simp
  <;> simp [sq_sqrt hx.le, sq_sqrt y.le, mul_comm]
noncomputable abbrev GammaRatio := @exercise_8_30

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
