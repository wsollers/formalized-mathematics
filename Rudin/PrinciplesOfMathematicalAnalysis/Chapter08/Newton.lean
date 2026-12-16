import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Gamma
import Mathlib.Analysis.Analytic.Binomial

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

def exercise_8_22_coefficient (a : ℝ) (n : ℕ) :=
  (∏ j ∈ Finset.range n, (a-j)) / n.factorial
noncomputable abbrev NewtonCoefficient := @exercise_8_22_coefficient

theorem helper_choose_product (a : ℝ) (n : ℕ) :
    Ring.choose a n = NewtonCoefficient a n := by
  rw [Ring.choose_eq_smul,Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval,smul_eq_mul,NewtonCoefficient,
    exercise_8_22_coefficient,← descPochhammer_eval_eq_prod_range,
    descPochhammer_eval_eq_ascPochhammer]
  ring
noncomputable abbrev BinomialProduct := @helper_choose_product

theorem exercise_8_22 (a : ℝ) {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ => NewtonCoefficient a n * x^n) ((1+x)^a) := by
  have H : x ∈ Metric.eball (0:ℝ) 1 := by
    simpa [Metric.mem_eball,edist_dist,Real.dist_eq] using h
  have T := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum_sub H
  simpa only [sub_zero,binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,
    helper_choose_product,smul_eq_mul] using T
noncomputable abbrev NewtonBinomial := @exercise_8_22

theorem exercise_8_22_ode (a : ℝ) {x : ℝ} (h : |x| < 1) :
    let f := fun t => ∑' n : ℕ, NewtonCoefficient a n * t^n
    DifferentiableAt ℝ f x ∧ (1+x)*deriv f x = a*f x := by
  intro f
  have X : 0 < 1+x := by linarith [(abs_lt.mp h).1]
  have E : f =ᶠ[𝓝 x] (fun t => (1+t)^a) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)]
      with t ht using (exercise_8_22 a ht).tsum_eq
  have D := (((hasDerivAt_id' x).const_add 1).rpow_const (p := a)
    (Or.inl X.ne')).congr_of_eventuallyEq E
  refine ⟨D.differentiableAt,?_⟩
  rw [D.deriv,E.eq_of_nhds,rpow_sub X,rpow_one]
  field_simp
noncomputable abbrev BinomialDifferentialEquation := @exercise_8_22_ode

theorem helper_rising {a : ℝ} (p : 0 < a) (n : ℕ) :
    (∏ j ∈ Finset.range n, (-a-j)) * Gamma a = (-1:ℝ)^n * Gamma (n+a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,Nat.cast_succ,show (n:ℝ)+1+a = n+a+1 by ring,
      Gamma_add_one (by positivity),pow_succ,mul_right_comm _ _ (Gamma a),ih]
    ring
noncomputable abbrev GammaRisingFactors := @helper_rising

theorem exercise_8_22_gamma {a x : ℝ} (p : 0 < a) (h : |x| < 1) :
    HasSum (fun n : ℕ => Gamma (n+a) / (n.factorial * Gamma a) * x^n) ((1-x)^(-a)) := by
  rw [sub_eq_add_neg]
  apply (exercise_8_22 (-a) (x := -x) (by rwa [abs_neg])).congr_fun
  intro n
  unfold NewtonCoefficient exercise_8_22_coefficient
  rw [neg_pow]
  have G := Gamma_pos_of_pos p
  field_simp
  have H := helper_rising p n
  have A : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul,mul_comm n,pow_mul];norm_num
  linear_combination -((-1:ℝ)^n * x^n) * H - Gamma (n+a) * x^n * A
noncomputable abbrev BinomialGammaExpansion := @exercise_8_22_gamma

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
