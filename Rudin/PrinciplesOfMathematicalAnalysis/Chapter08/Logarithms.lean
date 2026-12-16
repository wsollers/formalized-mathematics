import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem theorem_8_6 : Continuous exp ∧ (∀ x, HasDerivAt exp (exp x) x) ∧
    StrictMono exp ∧ (∀ x, 0 < exp x) ∧ (∀ x y, exp (x+y) = exp x * exp y) ∧
    Tendsto exp atTop atTop ∧ Tendsto exp atBot (𝓝 0) ∧
    ∀ n : ℕ, Tendsto (fun x : ℝ => x^n * exp (-x)) atTop (𝓝 0) :=
  ⟨continuous_exp,hasDerivAt_exp,exp_strictMono,exp_pos,exp_add,
    tendsto_exp_atTop,tendsto_exp_atBot,tendsto_pow_mul_exp_neg_atTop_nhds_zero⟩
noncomputable abbrev RealExponentialProperties := @theorem_8_6

theorem log_inverse : StrictMonoOn log (Ioi 0) ∧ (∀ y, 0 < y → exp (log y) = y) ∧
    (∀ x, log (exp x) = x) ∧ (∀ y, 0 < y → HasDerivAt log (1/y) y) ∧ log 1 = 0 :=
  ⟨strictMonoOn_log,fun _ => exp_log,log_exp,fun _ h => by
    rw [one_div]; exact hasDerivAt_log h.ne',log_one⟩
noncomputable abbrev NaturalLogarithm := @log_inverse

theorem log_integral {y : ℝ} (h : 0 < y) : log y = ∫ x : ℝ in 1..y, 1/x := by
  rw [integral_one_div_of_pos zero_lt_one h,div_one]
noncomputable abbrev LogarithmIntegral := @log_integral

theorem log_laws : (∀ u v : ℝ, 0 < u → 0 < v → log (u*v) = log u + log v) ∧
    Tendsto log atTop atTop ∧ Tendsto log (𝓝[>] 0) atBot :=
  ⟨fun _ _ p q => log_mul p.ne' q.ne',tendsto_log_atTop,tendsto_log_nhdsGT_zero⟩
noncomputable abbrev LogarithmProductAndLimits := @log_laws

theorem power_formula {x : ℝ} (p : 0 < x) :
    (∀ n : ℤ, x^n = exp (n*log x)) ∧
    (∀ a : ℝ, x^a = exp (a*log x)) ∧
    (∀ a : ℝ, HasDerivAt (fun t : ℝ => t^a) (a*x^(a-1)) x) := by
  refine ⟨fun n => ?_,fun a => by rw [rpow_def_of_pos p,mul_comm],fun a =>
    hasDerivAt_rpow_const (.inl p.ne')⟩
  rw [← rpow_intCast,rpow_def_of_pos p,mul_comm]
noncomputable abbrev PowerViaLogarithm := @power_formula

theorem power_integral {a b r : ℝ} (p : 0 < a) (q : 0 < b) (h : r ≠ -1) :
    (∫ x : ℝ in a..b, x^r) = (b^(r+1)-a^(r+1))/(r+1) :=
  integral_rpow (.inr ⟨h,fun H => (lt_min p q).not_ge H.1⟩)
noncomputable abbrev IntegralOfRealPower := @power_integral

theorem log_growth {a : ℝ} (p : 0 < a) :
    Tendsto (fun x : ℝ => x^(-a)*log x) atTop (𝓝 0) := by
  apply (isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [rpow_neg hx.le,div_eq_mul_inv,mul_comm]
noncomputable abbrev LogSlowerThanPowers := @log_growth
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
