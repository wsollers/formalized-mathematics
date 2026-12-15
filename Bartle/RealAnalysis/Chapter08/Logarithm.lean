import Bartle.RealAnalysis.Chapter08.Exponential
import Bartle.RealAnalysis.Chapter05.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Real Filter Topology
variable {a b x y α β : ℝ}

abbrev definition_8_3_8 := Real.log
abbrev NaturalLogarithm := @definition_8_3_8

theorem p255_l26 (x : ℝ) (p : 0 < y) : log (exp x) = x ∧ exp (log y) = y :=
  ⟨log_exp _,exp_log p⟩
abbrev NaturalInversePair := @p255_l26

theorem p255_l13 : BijOn exp univ (Ioi 0) ∧ InvOn log exp univ (Ioi 0) ∧
    ¬ Function.Surjective exp := by
  refine ⟨⟨fun x _ => exp_pos x,exp_strictMono.injective.injOn,
    fun y hy => ⟨log y,mem_univ _,exp_log hy⟩⟩,⟨fun t _ => log_exp t,fun t ht => exp_log ht⟩,?_⟩
  intro h
  obtain ⟨x,hx⟩ := h 0
  exact (exp_pos x).ne' hx
abbrev InverseOnPositiveImageOnly := @p255_l13

theorem figure_8_3_2 (p : 0 < y) : (exp x = y ↔ log y = x) ∧ log 1 = 0 :=
  ⟨⟨by rintro rfl; exact log_exp _,by rintro rfl; exact exp_log p⟩,log_one⟩
abbrev ReflectedExponentialGraph := @figure_8_3_2

theorem theorem_8_3_9 : StrictMonoOn log (Ioi 0) ∧ log '' Ioi 0 = univ :=
  ⟨strictMonoOn_log,eq_univ_of_forall fun x => ⟨exp x,exp_pos _,log_exp _⟩⟩
abbrev LogarithmOrderRange := @theorem_8_3_9

theorem theorem_8_3_9_vii (p : 0 < x) : HasDerivAt log (1/x) x := by
  simpa only [one_div] using hasDerivAt_log p.ne'
abbrev NaturalLogDerivative := @theorem_8_3_9_vii
theorem theorem_8_3_9_viii (p : 0 < x) (q : 0 < y) : log (x*y) = log x + log y :=
  log_mul p.ne' q.ne'
abbrev LogProductRule := @theorem_8_3_9_viii
theorem theorem_8_3_9_ix : log 1 = 0 ∧ log EulerBase = 1 := ⟨log_one,log_exp _⟩
abbrev LogNormalization := @theorem_8_3_9_ix
theorem theorem_8_3_9_x (p : 0 < x) (r : ℚ) : log (x ^ (r:ℝ)) = r*log x :=
  log_rpow p _
abbrev LogRationalPowerRule := @theorem_8_3_9_x
theorem theorem_8_3_9_xi : Tendsto log (𝓝[>] 0) atBot ∧ Tendsto log atTop atTop :=
  ⟨tendsto_log_nhdsGT_zero,tendsto_log_atTop⟩
abbrev NaturalLogEndLimits := @theorem_8_3_9_xi

theorem p256_l26 (n : ℕ) : log (EulerBase ^ n) = n ∧ log (exp (-(n:ℝ))) = -(n:ℝ) := by
  simp [EulerBase,p253_l56,log_pow]
abbrev NaturalLogIntegerSamples := @p256_l26

theorem p256_l27 : Tendsto (fun n : ℕ => EulerBase ^ n) atTop atTop ∧
    Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
  ⟨tendsto_pow_atTop_atTop_of_one_lt (by linarith [figure_8_3_1.2.1]),
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)⟩
abbrev ExponentialSamplesEscape := @p256_l27

theorem definition_8_3_10 (p : 0 < x) (α : ℝ) : x ^ α = exp (α*log x) := by
  rw [rpow_def_of_pos p,mul_comm]
abbrev RealPowerViaLog := @definition_8_3_10

theorem p256_l47 (p : 0 < x) (m : ℤ) (n : ℕ) (_ : 1 ≤ n) :
    exp ((m/(n:ℝ))*log x) = (x^m)^(1/(n:ℝ)) ∧
    (x^m)^(1/(n:ℝ)) = (Chapter05.rootN n x)^m := by
  have t : Chapter05.rootN n x = x^(1/(n:ℝ)) := by simp [Chapter05.rootN,Chapter05.p165_l27,one_div]
  rw [← definition_8_3_10 p,t]
  simp only [← rpow_intCast,← rpow_mul p.le]
  constructor <;> congr 1 <;> ring
abbrev AgreementWithRationalRoots := @p256_l47

theorem theorem_8_3_11_a (α : ℝ) : (1:ℝ)^α = 1 := one_rpow _
abbrev UnitRealPower := @theorem_8_3_11_a
theorem theorem_8_3_11_b (p : 0 < x) (α : ℝ) : 0 < x^α := rpow_pos_of_pos p _
abbrev PositiveRealPower := @theorem_8_3_11_b
theorem theorem_8_3_11_c (p : 0 < x) (q : 0 < y) (α : ℝ) : (x*y)^α = x^α*y^α := by
  rw [definition_8_3_10 (mul_pos p q),theorem_8_3_9_viii p q,mul_add,exp_add,
    definition_8_3_10 p,definition_8_3_10 q]
abbrev ProductRealPower := @theorem_8_3_11_c
theorem theorem_8_3_11_d (p : 0 < x) (q : 0 < y) (α : ℝ) : (x/y)^α = x^α/y^α :=
  div_rpow p.le q.le _
abbrev QuotientRealPower := @theorem_8_3_11_d

theorem theorem_8_3_12_a (p : 0 < x) (α β : ℝ) : x^(α+β) = x^α*x^β := rpow_add p _ _
abbrev AddRealExponents := @theorem_8_3_12_a
theorem theorem_8_3_12_b (p : 0 < x) (α β : ℝ) :
    (x^α)^β = x^(α*β) ∧ x^(α*β) = (x^β)^α := by
  have t (u v : ℝ) : (x^u)^v = x^(u*v) := by
    rw [definition_8_3_10 (rpow_pos_of_pos p _),log_rpow p,definition_8_3_10 p]; congr 1; ring
  exact ⟨t α β,by rw [mul_comm α β,← t β α]⟩
abbrev MultiplyRealExponents := @theorem_8_3_12_b
theorem theorem_8_3_12_c (p : 0 < x) (α : ℝ) : x^(-α) = 1/x^α := by rw [rpow_neg p.le,one_div]
abbrev NegateRealExponent := @theorem_8_3_12_c
theorem theorem_8_3_12_d (p : 1 < x) (h : α < β) : x^α < x^β :=
  rpow_lt_rpow_of_exponent_lt p h
abbrev LargerExponentAboveOne := @theorem_8_3_12_d

theorem theorem_8_3_13 (α : ℝ) : ContinuousOn (fun x : ℝ => x^α) (Ioi 0) ∧
    ∀ x > 0, HasDerivAt (fun t : ℝ => t^α) (α*x^(α-1)) x := by
  have h (x : ℝ) (p : 0 < x) := hasDerivAt_rpow_const (p := α) (Or.inl p.ne')
  exact ⟨fun x hx => (h x hx).continuousAt.continuousWithinAt,h⟩
abbrev PositiveAxisPowerDerivative := @theorem_8_3_13

theorem p257_l16 (x : ℝ) : x^(0:ℝ) = 1 := rpow_zero _
abbrev ZeroExponentGraph := @p257_l16

abbrev definition_8_3_14 := Real.logb
abbrev LogarithmToBase := @definition_8_3_14
theorem p257_l31 (p : 0 < x) : logb EulerBase x = log x ∧ logb 10 x = log x/log 10 := by
  simp [logb,EulerBase,p253_l56]
abbrev NaturalAndCommonBases := @p257_l31

theorem exercise_8_3_13_a (h : 0 < α) :
    StrictMonoOn (fun x : ℝ => x^α) (Ioi 0) ∧
    Tendsto (fun x : ℝ => x^α) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun x : ℝ => x^α) atTop atTop := by
  refine ⟨(strictMonoOn_rpow_Ici_of_exponent_pos h).mono Ioi_subset_Ici_self,?_,tendsto_rpow_atTop h⟩
  simpa [zero_rpow h.ne'] using
    (continuousAt_id.rpow_const (Or.inr h.le) : ContinuousAt (fun x : ℝ => x^α) 0).continuousWithinAt
      (s := Ioi 0) |>.tendsto
abbrev PositivePowerLimits := @exercise_8_3_13_a

theorem exercise_8_3_13_b (h : α < 0) :
    StrictAntiOn (fun x : ℝ => x^α) (Ioi 0) ∧
    Tendsto (fun x : ℝ => x^α) (𝓝[>] 0) atTop ∧ Tendsto (fun x : ℝ => x^α) atTop (𝓝 0) :=
  ⟨strictAntiOn_rpow_Ioi_of_exponent_neg h,tendsto_rpow_neg_nhdsGT_zero h,
    by simpa using tendsto_rpow_neg_atTop (neg_pos.mpr h)⟩
abbrev NegativePowerLimits := @exercise_8_3_13_b

theorem exercise_8_3_14 (p : 0 < a) (q : a ≠ 1) :
    (∀ x > 0, a ^ logb a x = x) ∧ ∀ y : ℝ, logb a (a^y) = y :=
  ⟨fun _ h => rpow_logb p q h,fun _ => logb_rpow p q⟩
abbrev LogBaseInverseLaws := @exercise_8_3_14

theorem exercise_8_3_15 (p : 0 < a) (q : a ≠ 1) (h : 0 < x) :
    HasDerivAt (logb a) (1/(x*log a)) x := by
  convert (theorem_8_3_9_vii h).div_const (log a) using 1 <;> first | rfl | ring
abbrev LogBaseDerivative := @exercise_8_3_15

theorem exercise_8_3_16 (p : 0 < a) (q : a ≠ 1) (h : 0 < x) (k : 0 < y) :
    logb a (x*y) = logb a x + logb a y := logb_mul h.ne' k.ne'
abbrev LogBaseOfProduct := @exercise_8_3_16

theorem exercise_8_3_17 (p : 0 < a) (q : a ≠ 1) (s : 0 < b) (t : b ≠ 1) (h : 0 < x) :
    logb a x = (log b/log a)*logb b x := by
  have u := log_ne_zero_of_pos_of_ne_one s t
  have v := log_ne_zero_of_pos_of_ne_one p q
  unfold logb; field_simp
abbrev LogarithmChangeOfBase := @exercise_8_3_17

theorem exercise_8_3_17_decimal (p : 0 < x) :
    logb 10 x = log EulerBase/log 10 * log x ∧ logb 10 x = logb 10 EulerBase * log x := by
  simp [logb,EulerBase,p253_l56,div_eq_mul_inv,mul_comm]
abbrev CommonFromNaturalLog := @exercise_8_3_17_decimal

end
end Bartle.RealAnalysis.Chapter08
