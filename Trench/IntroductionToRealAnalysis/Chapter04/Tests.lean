import Trench.IntroductionToRealAnalysis.Chapter04.Operations
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformTestsSine
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {x y : ℕ → ℝ} {a b r : ℝ}

lemma majorize (h : Summable y) (e : ∀ᶠ n in atTop, |x n| ≤ y n) : absolute x :=
  absoluteBridge.mpr (Summable.of_norm_bounded_eventually_nat h
    (by simpa [Real.norm_eq_abs] using e))
lemma squareMajor (C : ℝ) (e : ∀ᶠ n in atTop, |x n| ≤ C/(n:ℝ)^2) : absolute x :=
  majorize (by simpa [div_eq_mul_inv] using!
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))).mul_left C :
      Summable (fun n : ℕ => C/(n:ℝ)^2)) e
lemma harmonicFails : ¬seriesConv (fun n => 1/(n:ℝ)) :=
  mt (nonnegBridge (fun _ => by positivity)).mp Real.not_summable_one_div_natCast
lemma angleZero : Lim (fun n => π/(n:ℝ)) 0 := tendsto_const_div_atTop_nhds_zero_nat _
lemma noSumOfNonzero (t : Lim x a) (h : a ≠ 0) : ¬seriesConv x :=
  fun k => h (tendsto_nhds_unique t (proposition_2_5_9 k))

-- @229:52-58 SineSeriesWithPositivePower
abbrev example_4_3_22 := @Bruckner.ElementaryRealAnalysis.Chapter09.p577_l32
-- @239:37-43 QuotientOfRadicals
theorem exercise_4_3_8_a : seriesConv (fun n => √((n:ℝ)^2-1)/√(n^5+1)) := by
  apply proposition_2_5_15
  apply majorize (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have k : ((n:ℝ)^(3/2:ℝ))^2 = (n:ℝ)^3 := by
    rw [← rpow_mul_natCast (by positivity)]; norm_num
  have e : (√((n:ℝ)^2-1)*(n:ℝ)^(3/2:ℝ))^2 ≤ (√((n:ℝ)^5+1))^2 := by
    rw [mul_pow,k,sq_sqrt (by nlinarith),sq_sqrt (by positivity)]
    nlinarith [show 0 ≤ (n:ℝ)^3 by positivity]
  nlinarith [sqrt_nonneg ((n:ℝ)^5+1)]
-- @239:44-48 HalfSineDenominator
theorem exercise_4_3_8_b : seriesConv (fun n => 1/((n:ℝ)^2*(1+1/2*sin (n*π/4)))) := by
  apply proposition_2_5_15
  apply squareMajor 2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := neg_one_le_sin (n*π/4)
  have q : 0 < 1+1/2*sin (n*π/4) := by linarith
  rw [abs_of_pos (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) (show 0 ≤ 1+sin (n*π/4) by linarith)]
-- @239:49-51 HarmonicWithExponentialCorrection
theorem exercise_4_3_8_c : ¬seriesConv (fun n => (1-exp (-(n:ℝ))*log n)/n) := by
  have u : Lim (fun n => exp (-(n:ℝ))*log n) 0 := by
    have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).mul example_4_1_6
    rw [zero_mul] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_def,pow_one]; field_simp
  intro k
  obtain ⟨s,t⟩ := k
  apply harmonicFails
  apply eventualCompare _ ⟨_,scaleOrdered 2 t⟩
  filter_upwards [u.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n h
  rw [← mul_div_assoc]
  exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith) (by positivity)⟩
-- @239:52-55 CosineTermsApproachOne
theorem exercise_4_3_8_d : ¬seriesConv (fun n => cos (π/(n:ℝ)^2)) :=
  noSumOfNonzero (by
    simpa [Function.comp_def] using ((continuous_cos.tendsto 0).comp (angleZero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))))) one_ne_zero
-- @239:56-59 SineOfInverseSquares
theorem exercise_4_3_8_e : seriesConv (fun n => sin (π/(n:ℝ)^2)) := by
  apply proposition_2_5_15
  apply squareMajor π
  filter_upwards with n
  exact (abs_sin_le_abs (x := π/(n:ℝ)^2)).trans_eq (abs_of_nonneg (by positivity))
-- @239:60-63 TangentWithHarmonicWeight
theorem exercise_4_3_8_f : seriesConv (fun n => 1/(n:ℝ)*tan (π/n)) := by
  apply proposition_2_5_15
  apply squareMajor (2*π)
  have t : Lim (fun n => cos (π/(n:ℝ))) 1 := by simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp angleZero
  filter_upwards [eventually_gt_atTop 0,t.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))]
    with n hn h
  have d : 0 < cos (π/(n:ℝ)) := by linarith
  rw [tan_eq_sin_div_cos,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),abs_div,abs_of_pos d]
  have e : |sin (π/n)| ≤ π/n := by simpa only [abs_of_pos (by positivity : 0 < π/(n:ℝ))] using abs_sin_le_abs (x := π/n)
  calc
    _ ≤ 1/(n:ℝ)*((π/n)/(1/2)) := by gcongr
    _ = _ := by field_simp <;> ring
-- @239:64-67 CotangentTermsDoNotVanish
theorem exercise_4_3_8_g : ¬seriesConv (fun n => 1/(n:ℝ)*(cos (π/n)/sin (π/n))) := by
  have t := ((continuous_cos.tendsto 0).comp angleZero).div
    (((continuous_sinc.tendsto 0).comp angleZero).const_mul π) (by simp [pi_ne_zero])
  rw [cos_zero,sinc_zero,mul_one] at t
  refine noSumOfNonzero (a := 1/π) (t.congr' ?_) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,Function.comp_apply,sinc_of_ne_zero (by positivity : π/(n:ℝ) ≠ 0)]
  rw [show π*(sin (π/n)/(π/n)) = n*sin (π/n) by field_simp]
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
-- @239:68-70 LogarithmicNumerator
theorem exercise_4_3_8_h : seriesConv (fun n => log n/(n:ℝ)^2) := by
  rw [proposition_2_5_6 2]
  have h := (Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_2_f 2 (-1)).mpr
    (.inl (by norm_num))
  unfold Tail definition_2_1_14
  simpa [Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTest.next,
    rpow_neg_one,div_eq_mul_inv,mul_comm] using! h

-- @240:61-65 OscillationInBothQuadraticTerms
theorem exercise_4_3_15_a (θ : ℝ) : seriesConv (fun n => (2+sin (n*θ))/((n:ℝ)^2+sin (n*θ))) := by
  apply proposition_2_5_15
  apply squareMajor 6
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have q := neg_one_le_sin (n*θ)
  have r := sin_le_one (n*θ)
  have k : 0 < (n:ℝ)^2+sin (n*θ) := by nlinarith
  rw [abs_of_pos (div_pos (by linarith) k),div_le_div_iff₀ k (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (n:ℝ))]
-- @240:66-69 GeometricWithNearUnitMultiplier
theorem exercise_4_3_15_b (p : 0 < r) :
    seriesConv (fun n => ((n:ℝ)+1)/n*r^n) ↔ r < 1 := by
  have h := example_4_3_1 r
  rw [← abs_of_pos p,← h.1]
  apply corollary_4_3_12 _ (show (0:ℝ) < 1 from one_pos)
  · have t := invN.const_add 1; rw [add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Pi.div_apply,abs_of_pos p]; field_simp
  · filter_upwards with n; constructor <;> positivity
-- @240:70-72 HyperbolicTermsStayLarge
theorem exercise_4_3_15_c (p : 0 < r) :
    ¬seriesConv (fun n => exp (-(n:ℝ)*r)*cosh (n*r)) := by
  intro k
  have u : (1:ℝ)/2 ≤ 0 := ge_of_tendsto (proposition_2_5_9 k) (Eventually.of_forall fun n => by
    rw [cosh_eq,neg_mul,← mul_div_assoc,mul_add,← exp_add,neg_add_cancel,exp_zero]
    linarith [mul_pos (exp_pos (-(n*r))) (exp_pos (-(n*r)))])
  norm_num at u
lemma logShift (p : ℝ) : seriesConv (fun n => ((n:ℝ)+log n)/(n^2*log n^p)) ↔ 1 < p := by
  let m := Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTest.next
  rw [proposition_2_5_6 2,← example_4_3_7_log]
  have d (n) : 1 < m n := by
    unfold m Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTest.next
    exact_mod_cast (by omega : 1 < n+2)
  refine corollary_4_3_12 (a := 1) ?_ one_pos ?_
  · filter_upwards with n
    have e := log_pos (d n); have k := one_pos.trans (d n)
    change 0 ≤ (m n+log (m n))/((m n)^2*log (m n)^p) ∧ 0 < 1/(m n*log (m n)^p)
    constructor <;> positivity
  · have h := (example_4_1_6.const_add 1).comp (tendsto_add_atTop_nat 2)
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    have e := log_pos (d n); have k := one_pos.trans (d n)
    change 1+log (m n)/m n = ((m n+log (m n))/((m n)^2*log (m n)^p))/(1/(m n*log (m n)^p))
    field_simp <;> ring
-- @240:73-75 TwoLogFactors
theorem exercise_4_3_15_d : seriesConv (fun n => ((n:ℝ)+log n)/(n^2*log n^2)) := by
  simpa using (logShift 2).mpr (by norm_num)
-- @240:76-78 OneLogFactor
theorem exercise_4_3_15_e : ¬seriesConv (fun n => ((n:ℝ)+log n)/(n^2*log n)) := by
  simpa using mt (logShift 1).mp (lt_irrefl _)
-- @240:79-81 BoundedExponentialNumerator
theorem exercise_4_3_15_f : seriesConv (fun n => (1+1/(n:ℝ))^n/2^n) := by
  obtain ⟨B,h⟩ := proposition_2_1_7 ⟨_,example_4_1_7⟩
  apply proposition_2_5_15
  apply majorize (summable_geometric_two.mul_left B)
  filter_upwards with n
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n),div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (h _) (by positivity)

-- @241:10-14 ThreePowerDenominator
theorem exercise_4_3_17_a : seriesConv (fun n => (2+sin (n*π/4)^2)/3^n) := by
  apply proposition_2_5_15
  apply majorize ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num)).mul_left 3)
  filter_upwards with n
  rw [abs_of_pos (by positivity),div_pow,one_pow,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by nlinarith [sin_le_one (n*π/4),neg_one_le_sin (n*π/4)])
    (by positivity)
-- @241:15-17 PolynomialOverFourPowers
theorem exercise_4_3_17_b : seriesConv (fun n => (n:ℝ)*(n+1)/4^n) := by
  have t (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k
    (show ‖(1/4:ℝ)‖ < 1 by norm_num)
  apply summableOrdered
  exact ((t 2).add (t 1)).congr fun n => by simp [div_pow]; ring
-- @241:18-20 BoundedNumeratorOverConsecutiveIndices
theorem exercise_4_3_17_c : seriesConv (fun n => (3-sin (n*π/2))/((n:ℝ)*(n+1))) := by
  apply proposition_2_5_15
  apply squareMajor 4
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by positivity
  rw [abs_of_pos (div_pos (by linarith [sin_le_one (n*π/2)]) (by positivity)),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (neg_one_le_sin (n*π/2)) (sq_nonneg (n:ℝ))]
-- @241:21-23 HarmonicLowerComparison
theorem exercise_4_3_17_d : ¬seriesConv (fun n => ((n:ℝ)+(-1)^n)/(n*(n+1))) := by
  rintro ⟨s,t⟩
  apply harmonicFails
  apply eventualCompare _ ⟨_,scaleOrdered 3 t⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have p : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have k := (abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])).1
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right k (show 0 ≤ (n:ℝ) by positivity)]⟩

-- @241:24-28 FactorialOverGeometric
theorem exercise_4_3_18_a (p : 0 < r) : ¬seriesConv (fun n => (n.factorial:ℝ)/r^n) := by
  intro h
  have t := (proposition_2_5_9 h).mul (FloorSemiring.tendsto_pow_div_factorial_atTop r)
  have e : Lim (fun n => (n.factorial:ℝ)/r^n*(r^n/n.factorial)) 1 :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => by field_simp)
  exact one_ne_zero (show (1:ℝ) = 0 by simpa using tendsto_nhds_unique e t)
-- @241:32-34 ExponentialSeriesConvergence
theorem exercise_4_3_18_c (r : ℝ) : seriesConv (fun n => r^n/n.factorial) :=
  summableOrdered (summable_pow_div_factorial r)
-- @241:35-38 OddExponentialTerms
theorem exercise_4_3_18_d (r : ℝ) : seriesConv (fun n => r^(2*n+1)/(2*n+1).factorial) :=
  summableOrdered ((summable_pow_div_factorial r).comp_injective evensStrict.injective)
-- @241:39-41 EvenExponentialTerms
theorem exercise_4_3_18_e (r : ℝ) : seriesConv (fun n => r^(2*n)/(2*n).factorial) :=
  summableOrdered ((summable_pow_div_factorial r).comp_injective oddsStrict.injective)

-- @241:60-64 GrowthDespiteAlternatingCoefficient
theorem exercise_4_3_20_a : ¬seriesConv (fun n => (n:ℝ)^n*(2+(-1)^n)/2^n) := by
  intro h
  have k : (1:ℝ) ≤ 0 := ge_of_tendsto (proposition_2_5_9 h) (by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn : (2:ℝ) ≤ n) n).trans
      (le_mul_of_one_le_right (by positivity) (by
        linarith [(abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])).1])))
  norm_num at k

lemma twoThirds (z : ℝ) : |(1+sin z)/3| ≤ 2/3 := by
  rw [abs_le]; constructor <;> linarith [sin_le_one z,neg_one_le_sin z]
-- @241:65-68 OscillatingBaseBelowOne
theorem exercise_4_3_20_b (θ : ℝ) : seriesConv (fun n => ((1+sin (3*n*θ))/3)^n) := by
  apply proposition_2_5_15
  apply majorize (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
  filter_upwards with n; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (twoThirds _) _
-- @241:69-74 WeightedOscillatingBase
theorem exercise_4_3_20_c : seriesConv (fun n => ((n:ℝ)+1)*((1+sin (n*π/6))/3)^n) := by
  have t := (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(2/3:ℝ)‖ < 1)).add
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
  apply proposition_2_5_15
  apply majorize t
  filter_upwards with n
  simp only [abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ) < n+1),pow_one]
  rw [← one_mul ((2/3:ℝ)^n),← mul_assoc,mul_one,← add_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (twoThirds _) _) (by positivity)
-- @241:75-79 SquaredExponentDecay
theorem exercise_4_3_20_d : seriesConv (fun n => (1-1/(n:ℝ))^(n^2)) := by
  apply proposition_2_5_15
  apply majorize (summable_geometric_of_lt_one (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num)))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have e : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le one_pos h |>.trans (by simp))
  rw [sq,pow_mul,abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (pow_nonneg e _) (one_sub_div_pow_le_exp_neg h) n

-- @242:3-9 AlternatingLogSquareAbsolute
theorem exercise_4_3_25_a : absolute (fun n => (-1:ℝ)^n*(1/(n*log n^2))) := by
  unfold absolute
  rw [proposition_2_5_6 2]
  have h := (example_4_3_7_log 2).mpr (by norm_num)
  have e (n : ℕ) : |1/((n:ℝ)*log n^2)| = 1/((n:ℝ)*log n^2) :=
    abs_of_nonneg (by positivity)
  simp only [Tail,definition_2_1_14,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    e]
  unfold definition_2_1_14
  simpa [Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTest.next] using! h
-- @242:10-12 GeometricallyDampedSine
theorem exercise_4_3_25_b (θ : ℝ) : absolute (fun n => sin (n*θ)/2^n) := by
  apply majorize summable_geometric_two
  filter_upwards with n; rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^n),div_pow,one_pow]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
-- @242:39-42 ConditionalSixthAngle
theorem exercise_4_3_27_b : Conditional (fun i => sin (idx i*π/6)/idx i) := by
  simpa [Bruckner.ElementaryRealAnalysis.Chapter09.SinePowerTerm,Bruckner.ElementaryRealAnalysis.Chapter09.example_9_18_terms,Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.index,idx,mul_div_assoc] using!
    (Bruckner.ElementaryRealAnalysis.Chapter09.p577_l33_corrected one_pos le_rfl (π/6)).mpr
      (by rw [sin_pi_div_six]; norm_num)
-- @242:43-46 CosineWithSquareDecay
theorem exercise_4_3_27_c : absolute (fun n => 1/(n:ℝ)^2*cos (n*π/7)) := by
  apply squareMajor 1
  filter_upwards with n
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(n:ℝ)^2)]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
-- @243:3-8 ConditionalSinePowerOffMultiples
abbrev exercise_4_3_32_b := @Bruckner.ElementaryRealAnalysis.Chapter09.p577_l33_corrected

abbrev SineSeriesWithPositivePower := @example_4_3_22 -- 229:52-58
abbrev QuotientOfRadicals := @exercise_4_3_8_a -- 239:37-43
abbrev HalfSineDenominator := @exercise_4_3_8_b -- 239:44-48
abbrev HarmonicWithExponentialCorrection := @exercise_4_3_8_c -- 239:49-51
abbrev CosineTermsApproachOne := @exercise_4_3_8_d -- 239:52-55
abbrev SineOfInverseSquares := @exercise_4_3_8_e -- 239:56-59
abbrev TangentWithHarmonicWeight := @exercise_4_3_8_f -- 239:60-63
abbrev CotangentTermsDoNotVanish := @exercise_4_3_8_g -- 239:64-67
abbrev LogarithmicNumerator := @exercise_4_3_8_h -- 239:68-70
abbrev OscillationInBothQuadraticTerms := @exercise_4_3_15_a -- 240:61-65
abbrev GeometricWithNearUnitMultiplier := @exercise_4_3_15_b -- 240:66-69
abbrev HyperbolicTermsStayLarge := @exercise_4_3_15_c -- 240:70-72
abbrev TwoLogFactors := @exercise_4_3_15_d -- 240:73-75
abbrev OneLogFactor := @exercise_4_3_15_e -- 240:76-78
abbrev BoundedExponentialNumerator := @exercise_4_3_15_f -- 240:79-81
abbrev ThreePowerDenominator := @exercise_4_3_17_a -- 241:10-14
abbrev PolynomialOverFourPowers := @exercise_4_3_17_b -- 241:15-17
abbrev BoundedNumeratorOverConsecutiveIndices := @exercise_4_3_17_c -- 241:18-20
abbrev HarmonicLowerComparison := @exercise_4_3_17_d -- 241:21-23
abbrev FactorialOverGeometric := @exercise_4_3_18_a -- 241:24-28
abbrev ExponentialSeriesConvergence := @exercise_4_3_18_c -- 241:32-34
abbrev OddExponentialTerms := @exercise_4_3_18_d -- 241:35-38
abbrev EvenExponentialTerms := @exercise_4_3_18_e -- 241:39-41
abbrev GrowthDespiteAlternatingCoefficient := @exercise_4_3_20_a -- 241:60-64
abbrev OscillatingBaseBelowOne := @exercise_4_3_20_b -- 241:65-68
abbrev WeightedOscillatingBase := @exercise_4_3_20_c -- 241:69-74
abbrev SquaredExponentDecay := @exercise_4_3_20_d -- 241:75-79
abbrev AlternatingLogSquareAbsolute := @exercise_4_3_25_a -- 242:3-9
abbrev GeometricallyDampedSine := @exercise_4_3_25_b -- 242:10-12
abbrev ConditionalSixthAngle := @exercise_4_3_27_b -- 242:39-42
abbrev CosineWithSquareDecay := @exercise_4_3_27_c -- 242:43-46
abbrev ConditionalSinePowerOffMultiples := @exercise_4_3_32_b -- 243:3-8

end Trench.IntroductionToRealAnalysis.Chapter04
