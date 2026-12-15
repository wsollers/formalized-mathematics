import Bridger.RealAnalysisConstructive.Chapter03.FunctionLimits
import Bridger.RealAnalysisConstructive.Chapter02.Euler
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Real
open scoped Topology
variable {a t x k : ℝ}

theorem p148_l08 (h : 0 < x) :
    1+x ≤ exp x ∧ (x < 1 → exp x ≤ 1+x/(1-x)) := by
  refine ⟨by linarith [add_one_le_exp x],fun p => ?_⟩
  have u := add_one_le_exp (-x)
  rw [exp_neg] at u
  have q : 0 < 1-x := by linarith
  rw [show 1+x/(1-x) = 1/(1-x) by field_simp; ring,le_div_iff₀ q]
  have v : 1-x ≤ (exp x)⁻¹ := by linarith
  rw [← one_div,le_div_iff₀ (exp_pos _)] at v
  simpa only [mul_comm] using v

theorem p148_l23 (h : 0 < x) :
    (1+x)^(1/x) ≤ exp 1 ∧ (x < 1 → exp 1 ≤ (1+x/(1-x))^(1/x)) := by
  have w : (exp x)^(1/x) = exp 1 := by rw [← exp_mul,mul_one_div_cancel h.ne']
  exact ⟨(rpow_le_rpow (by positivity) (p148_l08 h).1 (by positivity : 0 ≤ 1/x)).trans_eq w,
    fun p => w.ge.trans (rpow_le_rpow (exp_pos x).le ((p148_l08 h).2 p) (by positivity))⟩

theorem p148_l33 (n : ℕ) (p : 0 < n) :
    (1+1/(n:ℝ))^n ≤ exp 1 ∧ exp 1 ≤ (1+1/(n:ℝ))^(n+1) := by
  have u := (p148_l23 (by positivity : 0 < 1/(n:ℝ))).1
  have q : 1/((n:ℝ)+1) < 1 := (div_lt_one (by positivity)).mpr (by simp [p])
  have v := (p148_l23 (by positivity : 0 < 1/((n:ℝ)+1))).2 q
  rw [show 1/((n:ℝ)+1)/(1-1/((n:ℝ)+1)) = 1/n by
    field_simp [show 1-1/((n:ℝ)+1) ≠ 0 by linarith, (by positivity : (n:ℝ) ≠ 0)] <;> ring] at v
  constructor
  · simpa using u
  · rw [← rpow_natCast]; simpa using v

theorem p148_l65 (n : ℕ) (p : 0 < n) :
    |(1+1/(n:ℝ))^n-exp 1| ≤ exp 1/n ∧ exp 1/n < 4/n := by
  obtain ⟨u,v⟩ := p148_l33 n p
  rw [pow_succ] at v
  rw [abs_of_nonpos (sub_nonpos.mpr u)]
  constructor
  · rw [div_eq_mul_one_div (exp 1)]; nlinarith [mul_le_mul_of_nonneg_right u
      (by positivity : (0:ℝ) ≤ 1/n)]
  · exact div_lt_div_of_pos_right (by linarith [exp_one_lt_three]) (by positivity)

theorem proposition_3_2_11 : Lim (fun n => (1+1/(n:ℝ))^n) (exp 1) := by
  apply Metric.tendsto_atTop.mpr
  intro e p
  obtain ⟨N,u⟩ := exists_nat_gt (4/e)
  have t : 0 < N := by exact_mod_cast (show (0:ℝ) < N from lt_trans (by positivity) u)
  refine ⟨N,fun i l => ?_⟩
  have h := t.trans_le l
  rw [Real.dist_eq]
  apply (p148_l65 i h).1.trans_lt
  apply (p148_l65 i h).2.trans
  rw [div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ p).mp (u.trans_le (by exact_mod_cast l))

theorem exercise_3_2_5 : Lim (fun n => (1+1/(n:ℝ))^n) Chapter02.definition_2_4_7 := by
  rw [Chapter02.eulerBridge]; exact proposition_3_2_11
theorem exercise_3_2_6 (x : ℝ) : Lim (fun n => (1+x/n)^n) (exp x) :=
  tendsto_one_add_div_pow_exp x

theorem p148_l77 (p : 0 < x) : exp 1 ≤ (1+x)^(1+1/x) := by
  have q : x/(1+x) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have t := (p148_l23 (by positivity : 0 < x/(1+x))).2 q
  rwa [show x/(1+x)/(1-x/(1+x)) = x by field_simp [show 1-x/(1+x) ≠ 0 by linarith]; ring,
    show 1/(x/(1+x)) = 1+1/x by field_simp; ring] at t

theorem proposition_3_2_12 (p : 0 < x) : x/(1+x) ≤ log (1+x) ∧ log (1+x) ≤ x := by
  have u := log_le_log (exp_pos _) (p148_l77 p)
  rw [log_exp,log_rpow (by positivity)] at u
  constructor
  · rw [div_le_iff₀ (by positivity)]
    field_simp at u; linarith
  · linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+x)]

theorem exercise_3_2_9_a (p : 1 < a) (k : ℝ) :
    Tendsto (fun z : ℝ => a^z/z^k) atTop atTop ∧
    Tendsto (fun z : ℝ => z^k/a^z) atTop (𝓝 0) := by
  have h : Tendsto (fun z : ℝ => a^z/z^k) atTop atTop := by
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans p)]
    exact tendsto_exp_mul_div_rpow_atTop k _ (log_pos p)
  exact ⟨h,by simpa [inv_div,Pi.inv_def] using h.inv_tendsto_atTop⟩

theorem proposition_3_2_13 (p : 0 < t) (k : ℝ) :
    Tendsto (fun n : ℕ => (1+t)^n/(n:ℝ)^k) atTop atTop := by
  simpa [Function.comp_def] using
    (exercise_3_2_9_a (by linarith : 1 < 1+t) k).1.comp tendsto_natCast_atTop_atTop

theorem p127_l37 (p : 0 < t) (n : ℕ) :
    1+(n:ℝ)*t+n*(n-1)/2*t^2 ≤ (1+t)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1+t),Nat.cast_succ]
    have v : 0 ≤ (n:ℝ)*(n-1) := by
      cases n with
      | zero => simp
      | succ n => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [mul_le_mul_of_nonneg_right ih p.le,mul_nonneg v (pow_nonneg p.le 3)]

theorem p149_l14_counterexample :
    ¬ Tendsto (fun x : ℝ => (1:ℝ)^x/x^1) atTop atTop := by
  simp only [one_rpow,pow_one,one_div]
  exact not_tendsto_atTop_of_tendsto_nhds tendsto_inv_atTop_zero

theorem p149_l20 (p : 1 < a) (q : 0 ≤ k) (r : 0 < x)
    (u : ((1+2*k)/log a)^2 ≤ x) :
    1+√x ≤ a^x/x^k := by
  have l := log_pos p
  have h := (div_le_iff₀ l).mp (Real.le_sqrt_of_sq_le u)
  have s := sq_sqrt r.le
  have t : log x ≤ 2*√x := by
    have v := log_le_sub_one_of_pos (sqrt_pos.mpr r)
    rw [log_sqrt r.le] at v; linarith
  rw [rpow_def_of_pos (zero_lt_one.trans p),rpow_def_of_pos r,← exp_sub]
  apply (show 1+√x ≤ exp (√x) by linarith [add_one_le_exp (√x)]).trans
  apply exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left h (sqrt_nonneg x),
    mul_le_mul_of_nonneg_left t q,congrArg (log a * ·) s]

theorem p150_l03 (p : |x| < 1) : |x| < |x|+(1-|x|)/2 ∧
    |x|+(1-|x|)/2 < 1 := by constructor <;> linarith

theorem corollary_3_2_14 (p : |x| < 1) (k : ℝ) : Lim (fun n => (n:ℝ)^k*x^n) 0 := by
  let r := |x|+(1-|x|)/2
  obtain ⟨u,v⟩ := p150_l03 p
  have t : 0 < r := (abs_nonneg x).trans_lt u
  have w := (exercise_3_2_9_a ((one_lt_inv₀ t).mpr v) k).2.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) w
  simp only [Function.comp_apply,rpow_natCast,inv_pow,div_inv_eq_mul,Real.norm_eq_abs,
    abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) u.le n)
    (Real.rpow_nonneg (Nat.cast_nonneg n) k)

theorem corollary_3_2_15 (k : ℝ) : Tendsto (fun x : ℝ => x^k/exp x) atTop (𝓝 0) := by
  simpa [inv_div,Pi.inv_def] using (tendsto_exp_div_rpow_atTop k).inv_tendsto_atTop
theorem corollary_3_2_16 (k : ℝ) (p : 0 < k) :
    Tendsto (fun x : ℝ => log x/x^k) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero

theorem p150_l09_corrected (p : 0 < x) (q : 0 < k) :
    log x/x^k = (1/k)*((k*log x)/exp (k*log x)) := by
  rw [rpow_def_of_pos p,mul_comm k (log x)]; field_simp
theorem p150_l09_counterexample :
    log 2/(2:ℝ)^(1:ℝ) ≠ (1/2)*(log 2/exp (log 2)) := by
  rw [rpow_one,exp_log (by norm_num)]
  linarith [log_pos (by norm_num : (1:ℝ) < 2)]

theorem exercise_3_2_9_b (p : 1 < a) (q : 0 < k) :
    Tendsto (fun x : ℝ => logb a x/x^k) atTop (𝓝 0) := by
  have h := (corollary_3_2_16 k q).div_const (log a)
  simpa [logb,div_right_comm] using h

theorem p150_l16_counterexample : ¬ (1:ℝ) < (1:ℝ)^(1/(1:ℝ)) := by simp
theorem p150_l16_corrected (n : ℕ) (p : 1 < n) : 1 < (n:ℝ)^(1/(n:ℝ)) :=
  Real.one_lt_rpow (by exact_mod_cast p) (by positivity)

theorem p150_l18 (n : ℕ) (p : 0 < n) (q : 0 < x)
    (u : (2/log (1+x))^2 ≤ n) : |(n:ℝ)^(1/(n:ℝ))-1| ≤ x := by
  have t := p149_l20 (by linarith : 1 < 1+x) (by norm_num : (0:ℝ) ≤ 1/2)
    (show (0:ℝ) < n by positivity) (by norm_num; exact u)
  rw [← sqrt_eq_rpow, rpow_natCast, le_div_iff₀ (by positivity)] at t
  have v : (n:ℝ) ≤ (1+x)^n := by nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sqrt_nonneg n]
  have l := one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast p) (by positivity : (0:ℝ) ≤ 1/n)
  rw [abs_of_nonneg (sub_nonneg.mpr l),one_div]
  have w := rpow_le_rpow (Nat.cast_nonneg n) v (by positivity : (0:ℝ) ≤ (n:ℝ)⁻¹)
  rw [pow_rpow_inv_natCast (by positivity) p.ne'] at w
  linarith

theorem proposition_3_2_17 : Lim (fun n => (n:ℝ)^(1/(n:ℝ))) 1 := by
  apply Metric.tendsto_atTop.mpr
  intro e p
  obtain ⟨N,t⟩ := exists_nat_gt ((2/log (1+e/2))^2)
  refine ⟨N+1,fun i l => ?_⟩
  rw [Real.dist_eq]
  exact (p150_l18 i (by omega) (half_pos p)
    (t.le.trans (by exact_mod_cast (Nat.le_of_succ_le l)))).trans_lt (half_lt_self p)

theorem corollary_3_2_18 (P : Polynomial ℝ) (p : 0 < P.leadingCoeff) :
    Lim (fun n => (P.eval (n:ℝ))^(1/(n:ℝ))) 1 := by
  have ne : P ≠ 0 := by intro h; simp [h] at p
  have d : P.degree = (Polynomial.X^P.natDegree : Polynomial ℝ).degree := by
    rw [Polynomial.degree_eq_natDegree ne,Polynomial.degree_X_pow]
  have u : Lim (fun n => P.eval (n:ℝ)/(n:ℝ)^P.natDegree) P.leadingCoeff := by
    simpa [Function.comp_def] using
      (P.div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ d).comp tendsto_natCast_atTop_atTop
  have v := (u.rpow exercise_3_1_1_a (.inl p.ne')).mul (proposition_3_2_17.pow P.natDegree)
  rw [rpow_zero,one_pow,mul_one] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0,u.eventually_const_le p] with n t l
  have s : (n:ℝ)^P.natDegree ≠ 0 := by positivity
  rw [← Real.rpow_natCast ((n:ℝ)^(1/(n:ℝ))) P.natDegree,
    ← Real.rpow_mul (Nat.cast_nonneg _),mul_comm (1/(n:ℝ)),
    Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast,
    ← mul_rpow l (by positivity),div_mul_cancel₀ _ s]

abbrev EulerLimit := @proposition_3_2_11
abbrev LogSandwich := @proposition_3_2_12
abbrev PowerDominance := @proposition_3_2_13
abbrev QuadraticBinomial := @p127_l37
abbrev GeometricDominance := @corollary_3_2_14
abbrev ExpDominance := @corollary_3_2_15
abbrev LogDominance := @corollary_3_2_16
abbrev IndexRoot := @proposition_3_2_17
abbrev PolynomialRoot := @corollary_3_2_18
abbrev EulerConstruction := @exercise_3_2_5
abbrev GeneralEuler := @exercise_3_2_6
abbrev ExpVsAnyPower := @exercise_3_2_9_a
abbrev BaseLogDecay := @exercise_3_2_9_b
abbrev ExponentialBrackets := @p148_l08
abbrev RootBrackets := @p148_l23
abbrev NeighborPowers := @p148_l33
abbrev EulerPrecision := @p148_l65
abbrev LogSubstitution := @p148_l77
abbrev UnitBaseGrowth := @p149_l14_counterexample
abbrev ExplicitGrowthCutoff := @p149_l20
abbrev InflateMagnitude := @p150_l03
abbrev LogChangeVariable := @p150_l09_corrected
abbrev WrongLogFactor := @p150_l09_counterexample
abbrev FirstRoot := @p150_l16_counterexample
abbrev LaterRoots := @p150_l16_corrected
abbrev RootModulus := @p150_l18
abbrev p150_l07 := @corollary_3_2_16
abbrev p150_l15 := proposition_3_2_17
abbrev p150_l28 := @corollary_3_2_18
abbrev AppendixLogarithmDecay := @p150_l07
abbrev AppendixNaturalRoot := @p150_l15
abbrev AppendixPolynomialRoot := @p150_l28

end
end Bridger.RealAnalysisConstructive.Chapter03
