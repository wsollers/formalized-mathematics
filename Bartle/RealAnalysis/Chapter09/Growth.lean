import Bartle.RealAnalysis.Chapter09.Tests
import Bartle.RealAnalysis.Chapter08.ExpEstimates

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Real

theorem natTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
theorem logTop : Tendsto (fun n : ℕ => log n) atTop atTop := tendsto_log_atTop.comp natTop
theorem logSmall (p : ℝ) : ∀ᶠ x : ℝ in atTop, log x ^ p < x := by
  have h := (isLittleO_log_rpow_rpow_atTop p one_pos).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [h,eventually_gt_atTop 1] with x e l
  rw [rpow_one,norm_eq_abs,norm_eq_abs,abs_of_pos (by linarith : 0 < x)] at e
  linarith [le_abs_self (log x ^ p)]
-- 385:62-62 LogPowerBelowIndex
theorem hint_9_2_3_a (p : ℝ) : ∀ᶠ n : ℕ in atTop, log n ^ p < n := natTop.eventually (logSmall p)
-- 274:27-29 FixedLogPowerDivergence
theorem exercise_9_2_3_a (p : ℝ) : divergent (fun n => log n ^ (-p)) := by
  apply theorem_3_7_7_b _ example_3_7_6_b.2
  filter_upwards [hint_9_2_3_a p,logTop.eventually (eventually_gt_atTop 0)] with n e g
  rw [rpow_neg g.le,one_div]
  exact ⟨by positivity,inv_anti₀ (by positivity) e.le⟩
-- 274:29-29 IndexLogPower
theorem exercise_9_2_3_b : ordered (fun n => log n ^ (-(n:ℝ))) := by
  apply theorem_3_7_7_a _ (orderedOfSummable (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)))
  filter_upwards [logTop.eventually (eventually_gt_atTop 2)] with n g
  have p : 0 < log n := by linarith
  rw [rpow_neg p.le,rpow_natCast,inv_pow]
  exact ⟨by positivity,inv_anti₀ (by positivity) (by gcongr)⟩
-- 386:12-14 LogRaisedToLog
theorem hint_9_2_3_c : ∀ᶠ n : ℕ in atTop, (n:ℝ)^2 < log n ^ log n := by
  filter_upwards [logTop.eventually (eventually_gt_atTop 0),natTop.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp logTop).eventually (eventually_gt_atTop 2)] with n p q g
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_rpow p]
  norm_num; change 2 < log (log n) at g; nlinarith
-- 274:30-30 VariableLogPower
theorem exercise_9_2_3_c : ordered (fun n => log n ^ (-log n)) := by
  apply theorem_3_7_7_a _ example_3_7_6_c
  filter_upwards [hint_9_2_3_c,logTop.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with n e p hn
  rw [rpow_neg p.le,one_div]; exact ⟨by positivity,inv_anti₀ (by positivity) e.le⟩
-- 274:30-30 DoubleLogExponent
theorem exercise_9_2_3_d : divergent (fun n => log n ^ (-log (log n))) := by
  apply theorem_3_7_7_b _ example_3_7_6_b.2
  filter_upwards [logTop.eventually (logSmall 2),logTop.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with n e p hn
  rw [rpow_neg p.le,one_div]
  refine ⟨by positivity,inv_anti₀ (by positivity) ?_⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow p]
  simpa [sq] using e.le
-- 274:31-31 ReciprocalLogProduct
abbrev exercise_9_2_3_e := @exercise_3_7_14_a
-- 274:31-31 SquaredDoubleLog
theorem exercise_9_2_3_f : ordered (fun n => ((n:ℝ)*log n*log (log n)^2)⁻¹) := by
  simpa [one_div] using exercise_3_7_15_b (c := 2) (by norm_num)

-- 274:32-33 ExponentiallyDampedTwo
theorem exercise_9_2_4_a : ordered (fun n => 2^n*exp (-(n:ℝ))) := by
  have g : 2 < exp 1 := Chapter08.figure_8_3_1.2.1
  simpa [div_pow,div_eq_mul_inv,mul_pow,inv_pow,← exp_nat_mul, exp_neg] using orderedOfSummable
    (summable_geometric_of_lt_one (by positivity : 0 ≤ 2/exp 1) ((div_lt_one (exp_pos _)).mpr g))
-- 274:33-33 IndexPowerOutgrowsExponential
theorem exercise_9_2_4_b : divergent (fun n => (n:ℝ)^n*exp (-(n:ℝ))) := by
  intro h
  obtain ⟨n,e,l⟩ := ((natTop.eventually (eventually_ge_atTop (exp 1))).and
    ((theorem_3_7_3 h).eventually (gt_mem_nhds one_pos))).exists
  rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _),← exp_one_pow] at l
  exact l.not_ge (pow_le_pow_left₀ (exp_pos _).le e _)
-- 274:34-34 NegativeLogExponential
theorem exercise_9_2_4_c : divergent (fun n => exp (-log n)) :=
  mt (exercise_3_7_2 ((eventually_ge_atTop 1).mono fun n hn =>
    show exp (-log n) = 1/(n:ℝ) by rw [exp_neg,exp_log (by positivity),one_div])).mp example_3_7_6_b.2
-- 386:19-20 SquareRootDamping
theorem hint_9_2_4_d : ∀ᶠ n : ℕ in atTop, log n*exp (-√(n:ℝ)) < n*exp (-√(n:ℝ)) ∧
    (n:ℝ)*exp (-√(n:ℝ)) < 1/n^2 := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp (tendsto_sqrt_atTop.comp natTop)
  filter_upwards [t.eventually (gt_mem_nhds one_pos),eventually_ge_atTop 1] with n e hn
  refine ⟨mul_lt_mul_of_pos_right (lt_of_le_of_lt (log_le_sub_one_of_pos
    (by positivity : 0 < (n:ℝ))) (by linarith)) (exp_pos _),?_⟩
  change √(n:ℝ)^6*exp (-√(n:ℝ)) < 1 at e
  rw [show 6=2*3 by decide,pow_mul,sq_sqrt (by positivity)] at e
  rw [lt_div_iff₀ (by positivity)]; linarith
-- 274:34-34 DampedLogSeries
theorem exercise_9_2_4_d : ordered (fun n => log n*exp (-√(n:ℝ))) :=
  theorem_3_7_7_a ((hint_9_2_4_d.and (logTop.eventually (eventually_gt_atTop 0))).mono
    fun n e => ⟨mul_nonneg e.2.le (exp_pos _).le,(e.1.1.trans e.1.2).le⟩) example_3_7_6_c
-- 274:35-35 FactorialVersusExponential
theorem exercise_9_2_4_e : divergent (fun n => (n.factorial:ℝ)*exp (-n)) := by
  apply theorem_9_2_4_b (fun _ _ => by positivity)
  filter_upwards [natTop.eventually (eventually_ge_atTop (exp 1))] with n e
  rw [ratio,Nat.factorial_succ]; push_cast
  rw [abs_of_nonneg (by positivity),neg_add,exp_add,exp_neg 1,le_div_iff₀ (by positivity)]
  field_simp; linarith
def dampFact (n : ℕ) : ℝ := (n.factorial:ℝ)*exp (-((n:ℝ)^2))
-- 386:22-22 DampedFactorialObstruction
theorem p386_l22_counterexample (n : ℕ) (hn : 1 ≤ n) : ratio dampFact n ≤ 1/2 := by
  have g := add_one_le_exp (2*(n:ℝ)+1)
  rw [ratio,dampFact,dampFact,Nat.factorial_succ]; push_cast
  rw [abs_of_nonneg (by positivity),show -((n:ℝ)+1)^2 = -((n:ℝ)^2) + -(2*n+1) by ring,
    exp_add,exp_neg (2*n+1)]
  field_simp; rw [mul_comm (n:ℝ) 2]; linarith
-- 386:22-22 CorrectDampedFactorialHint
theorem p386_l22_corrected : Absolute dampFact :=
  theorem_9_2_4_a (fun _ _ => by unfold dampFact; positivity) (by norm_num) (by norm_num)
    ((eventually_ge_atTop 1).mono p386_l22_counterexample)
-- 274:35-35 FactorialVersusGaussian
theorem exercise_9_2_4_f : ordered dampFact := theorem_9_1_2 p386_l22_corrected

-- 274:40-40 AffinePowerCriterion
theorem exercise_9_2_6 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    ordered (fun n => (a*n+b)^(-p)) ↔ 1 < p := by
  have t : Lim (fun n => |(a*n+b)^(-p)/pTerm p n|) (a^(-p)) := by
    have g := ((example_3_1_6_a.const_mul b).const_add a).rpow_const (p := -p) (.inl (by positivity))
    simp only [mul_zero,add_zero] at g
    apply g.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
    rw [show a+b*(1/(n:ℝ)) = (a*n+b)/n by field_simp,
      div_rpow (by positivity) (by positivity),rpow_neg (Nat.cast_nonneg n),pTerm,
      abs_of_nonneg (by positivity),one_div]
  rw [← p266_l03 (fun _ _ => by positivity),
    theorem_9_2_1_a (fun _ _ => by positivity) (fun n hn => by unfold pTerm; positivity)
      t (by positivity),absolute_iff]
  exact summable_one_div_nat_rpow

abbrev LogPowerBelowIndex := @hint_9_2_3_a
abbrev FixedLogPowerDivergence := @exercise_9_2_3_a
abbrev IndexLogPower := @exercise_9_2_3_b
abbrev LogRaisedToLog := @hint_9_2_3_c
abbrev VariableLogPower := @exercise_9_2_3_c
abbrev DoubleLogExponent := @exercise_9_2_3_d
abbrev ReciprocalLogProduct := @exercise_9_2_3_e
abbrev SquaredDoubleLog := @exercise_9_2_3_f
abbrev ExponentiallyDampedTwo := @exercise_9_2_4_a
abbrev IndexPowerOutgrowsExponential := @exercise_9_2_4_b
abbrev NegativeLogExponential := @exercise_9_2_4_c
abbrev SquareRootDamping := @hint_9_2_4_d
abbrev DampedLogSeries := @exercise_9_2_4_d
abbrev FactorialVersusExponential := @exercise_9_2_4_e
abbrev DampedFactorialObstruction := @p386_l22_counterexample
abbrev CorrectDampedFactorialHint := @p386_l22_corrected
abbrev FactorialVersusGaussian := @exercise_9_2_4_f
abbrev AffinePowerCriterion := @exercise_9_2_6

end
end Bartle.RealAnalysis.Chapter09
