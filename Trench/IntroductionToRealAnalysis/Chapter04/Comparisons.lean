import Trench.IntroductionToRealAnalysis.Chapter04.PowerLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {p r : ℝ} {u v : ℕ → ℝ}

lemma plusSeries (h : seriesConv u) (k : seriesConv v) : seriesConv (fun n => u n+v n) := by
  obtain ⟨_,a⟩ := h
  obtain ⟨_,b⟩ := k
  exact ⟨_,addOrdered a b⟩

-- @213:20-33 EventualAlternationViaGeometricPerturbation
theorem example_4_3_2 :
    seriesConv (fun n => (16+(-2:ℝ)^n)/(n*2^n)) := by
  have h : seriesConv (fun n => (-1:ℝ)^n/n) := by
    rw [proposition_2_5_6 1]
    convert! exercise_2_5_8 using 1
    funext i; simp [Tail,definition_2_1_14,alternating,swing,reciprocal,idx,div_eq_mul_inv]
  obtain ⟨s,t⟩ := example_4_3_5 (r := 1/2) (by norm_num) (by norm_num)
  convert plusSeries (u := fun n => 16*((1/2:ℝ)^n/n)) ⟨_,scaleOrdered 16 t⟩ h using 1
  ext n
  rw [show (-2:ℝ) = -1*2 by norm_num,mul_pow,div_pow,one_pow]
  by_cases hn : n = 0
  · simp [hn]
  field_simp <;> ring

-- @213:24-31 EventualSignAndStrictMagnitudeDecay
theorem p213_l24 :
    let f := fun n : ℕ => (16+(-2:ℝ)^n)/(n*2^n)
    ¬ 0 < (-1:ℝ)^1*f 1 ∧ Lim f 0 ∧
      ∀ n ≥ 9, 0 < (-1:ℝ)^n*f n ∧ |f (n+1)| < |f n| := by
  intro f
  have growth (n : ℕ) (h : 9 ≤ n) : 16*(2*(n:ℝ)+1) < 2^n := by
    induction n,h using Nat.le_induction with
    | base => norm_num
    | succ n h ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [show (9:ℝ) ≤ n by exact_mod_cast h]
  have formula (n : ℕ) : (-1:ℝ)^n*f n = (2^n+16*(-1:ℝ)^n)/(n*2^n) := by
    unfold f
    rw [← mul_div_assoc,mul_add,← mul_pow]
    norm_num <;> ring
  have sign (n : ℕ) (h : 9 ≤ n) : 0 < (-1:ℝ)^n*f n := by
    rw [formula]
    apply div_pos _ (by positivity)
    linarith [growth n h,show (9:ℝ) ≤ n by exact_mod_cast h,
      (abs_le.mp (by simp [abs_pow] : |(-1:ℝ)^n| ≤ 1)).1]
  have mag (n : ℕ) (h : 9 ≤ n) : |f n| = (2^n+16*(-1:ℝ)^n)/(n*2^n) := by
    rw [← formula,← abs_of_pos (sign n h),abs_mul,abs_pow]; simp
  refine ⟨by norm_num [f],proposition_2_5_9 example_4_3_2,fun n h => ⟨sign n h,?_⟩⟩
  rw [mag _ (by omega),mag _ h,Nat.cast_succ,pow_succ (2:ℝ),pow_succ (-1:ℝ),
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have z := (abs_le.mp (by simp [abs_pow] : |(-1:ℝ)^n| ≤ 1)).1
  have u : 0 < 2*2^n+(48*(n:ℝ)+32)*(-1)^n := by
    nlinarith [growth n h,mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 48*(n:ℝ)+32)]
  nlinarith [mul_pos u (by positivity : 0 < (2:ℝ)^n)]

-- @220:3-23 QuadraticWeightRatioLimit
theorem example_4_3_10 (p : ℝ) :
    Lim (fun n => (1/((n:ℝ)^2+n)^p)/(1/(n:ℝ)^(2*p))) 1 := by
  have t := (invN.const_add 1).rpow_const (p := -p) (.inl (by norm_num))
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show (n:ℝ)^2+n = (1+1/n)*n^2 by field_simp <;> ring,
    mul_rpow (by positivity) (by positivity),← rpow_natCast_mul (by positivity),
    rpow_neg (by positivity)]
  push_cast; field_simp

-- @218:21-219:4 QuadraticWeightThreshold
theorem example_4_3_8 (p : ℝ) :
    seriesConv (fun n => 1/((n:ℝ)^2+n)^p) ↔ 1/2 < p := by
  have h : seriesConv (fun n => 1/(n:ℝ)^(2*p)) ↔ 1/2 < p := by
    rw [proposition_2_5_6 1]
    convert (proposition_2_5_17 (2*p)).trans (show 1 < 2*p ↔ 1/2 < p by constructor <;> intro t <;> linarith) using 2
    ext i; simp [Tail,definition_2_1_14,pTerm,idx]
  exact (corollary_4_3_12 (by
    filter_upwards [eventually_gt_atTop 0] with n hn; constructor <;> positivity)
    one_pos (example_4_3_10 p)).trans h

-- @218:52-55 StrictQuadraticComparisonAtZeroRefuted
theorem p218_l52_counterexample :
    ¬ (1/((1:ℝ)+1)^(2*(0:ℝ)) < 1/((1:ℝ)^2+1)^(0:ℝ)) := by norm_num

-- @218:52-55 StrictQuadraticLowerComparisonForPositiveExponent
theorem p218_l52_corrected (h : 0 < p) (n : ℕ) (k : 0 < n) :
    1/((n:ℝ)+1)^(2*p) < 1/((n:ℝ)^2+n)^p := by
  have q : 0 ≤ (n:ℝ)+1 := by positivity
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast_mul q]
  exact one_div_lt_one_div_of_lt (by positivity)
    (rpow_lt_rpow (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) h)

-- @222:16-35 DerivativeGeometricThreshold
theorem example_4_3_12 (h : 0 < r) :
    seriesConv (fun n => idx n*r^n) ↔ r < 1 := by
  refine ⟨fun t => ?_,fun k => ⟨_,(example_4_5_6 (abs_lt.mp (by rwa [abs_of_pos h]))).1⟩⟩
  apply lt_of_not_ge
  intro k
  apply example_4_3_6 k
  apply eventualCompare _ t
  filter_upwards with n
  exact ⟨by positivity,mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)⟩

-- @225:31-53 AllInversePowersHaveUnitRootLimit
theorem example_4_3_15 (p : ℝ) :
    Lim (fun n => (1/(n:ℝ)^p)^(1/(n:ℝ))) 1 ∧ (seriesConv (pTerm p) ↔ 1 < p) := by
  refine ⟨?_,proposition_2_5_17 p⟩
  have t := ((logRatio.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (-p)).rexp
  simp only [mul_zero,exp_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [rpow_def_of_pos (by positivity : 0 < 1/(n:ℝ)^p),log_div one_ne_zero (by positivity),
    log_one,log_rpow (by positivity)]
  simp only [Function.comp_apply]; congr 1; ring

-- @241:48-51 TripleFactorialByForwardComparison
theorem exercise_4_3_19_b :
    seriesConv (fun n => ((3*n).factorial:ℝ)/
      (3^(3*n)*n.factorial*(n+1).factorial*(n+3).factorial)) := by
  apply p222_l42 (Eventually.of_forall fun n => by positivity) one_pos
  filter_upwards [eventually_ge_atTop 4] with n hn
  have v : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have d : 0 ≤ (n:ℝ)^2*((n:ℝ)-4) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr v)
  unfold forward
  dsimp only
  rw [show 3*(n+1) = 3*n+1+1+1 by omega,show n+1+3 = n+3+1 by omega,
    Nat.factorial_succ (3*n+1+1),Nat.factorial_succ (3*n+1),Nat.factorial_succ (3*n),
    Nat.factorial_succ (n+3),Nat.factorial_succ (n+1),Nat.factorial_succ n,
    pow_succ,pow_succ,pow_succ]
  push_cast; field_simp
  nlinarith [sq_nonneg ((n:ℝ)-4),mul_nonneg (sq_nonneg ((n:ℝ)-4)) (Nat.cast_nonneg (α := ℝ) n)]

def disturbed (n : ℕ) := (-1:ℝ)^n/n+1/(n*log n)
-- @241:85-87 UnitRatioDoesNotPreserveSignedConvergence
theorem exercise_4_3_21_b :
    let b := fun n : ℕ => (-1:ℝ)^n/n
    (∀ n ≥ 1, b n ≠ 0) ∧ Lim (disturbed/b) 1 ∧ seriesConv b ∧ ¬seriesConv disturbed := by
  intro b
  have h : seriesConv b := by
    rw [proposition_2_5_6 1]
    convert! exercise_2_5_8 using 1
    funext i; simp [b,Tail,definition_2_1_14,alternating,swing,reciprocal,idx,div_eq_mul_inv]
  refine ⟨fun n hn => div_ne_zero (by simp) (by positivity),?_,h,?_⟩
  · have d := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine d.inv_tendsto_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have l := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
    rw [Pi.div_apply,disturbed,add_div,show (-1:ℝ)^n/n/b n = 1 from
      div_self (div_ne_zero (by simp) (by positivity)),add_sub_cancel_left,Real.norm_eq_abs,
      abs_div,abs_of_pos (by positivity : 0 < 1/((n:ℝ)*log n))]
    simp only [b,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),Pi.inv_apply,
      Function.comp_apply]; field_simp
  · rintro ⟨a,t⟩
    obtain ⟨s,w⟩ := h
    have k : seriesConv (fun n => 1/((n:ℝ)*log n)) := by
      refine ⟨a-s,?_⟩
      simpa [Pi.sub_def,disturbed,b] using (theorem_4_3_3 t w 1).2.2
    rw [proposition_2_5_6 2] at k
    exact lt_irrefl (1:ℝ) ((example_4_3_7_log 1).mp (by
      unfold Tail definition_2_1_14 at k
      simpa [Bruckner.ElementaryRealAnalysis.Chapter03.PositiveTest.next] using! k))

lemma threeHalvesMajorant (C : ℝ) :
    Summable (fun n : ℕ => C/((n:ℝ)*√n)) := by
  have t := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).mul_left C
  refine t.congr_atTop ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add (by positivity),rpow_one,
    sqrt_eq_rpow,← mul_div_assoc,mul_one]

-- @242:13-17 AlternatingSineOfReciprocal
theorem exercise_4_3_25_c :
    absolute (fun n => (-1:ℝ)^n*(1/√n)*sin (π/n)) := by
  apply majorize (threeHalvesMajorant π)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1/√(n:ℝ))]
  have d := abs_sin_le_abs (x := π/n)
  rw [abs_of_pos (by positivity : 0 < π/n)] at d
  exact (mul_le_mul_of_nonneg_left d (by positivity)).trans_eq (by field_simp)

-- @242:18-21 CosineOverCubicRadical
theorem exercise_4_3_25_d (θ : ℝ) :
    absolute (fun n => cos (n*θ)/√((n:ℝ)^3-1)) := by
  apply majorize (threeHalvesMajorant 2)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have k := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 3
  have e : 0 < (n:ℝ)^3-1 := by linarith
  rw [abs_div,abs_of_pos (sqrt_pos.mpr e),div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt e.le]; nlinarith

-- @242:47-49 OddEvenProductDominatesSine
theorem exercise_4_3_27_d (θ : ℝ) :
    absolute (fun n => (∏ i ∈ Finset.range (n+1), (2*(i:ℝ)+1))/
      (∏ i ∈ Finset.range (n+1), (2*(i:ℝ)+4))*sin (n*θ)) := by
  have k := (exercise_4_3_19_d (a := 1/2) (b := 2) (by norm_num) (by norm_num)).mpr (by norm_num)
  apply (proposition_2_5_16 (fun _ => abs_nonneg _) _).1 ((proposition_2_5_6 1).mp k)
  intro n
  have e (a : ℝ) : (∏ i ∈ Finset.range (n+1), (2*(i:ℝ)+2*a)) = 2^(n+1)*rising a (n+1) := by
    simp_rw [show ∀ i : ℕ, 2*(i:ℝ)+2*a = 2*(a+i) by intro; ring]
    simp [Finset.prod_mul_distrib,rising]
  have t := e (1/2); have s := e 2
  norm_num at t s
  rw [t,s,mul_div_mul_left _ _ (by positivity),abs_mul,
    abs_of_pos (div_pos (risingPos (by norm_num) _) (risingPos (by norm_num) _))]
  exact mul_le_of_le_one_right
    (div_pos (risingPos (by norm_num) _) (risingPos (by norm_num) _)).le (abs_sin_le_one _)

-- @242:50-53 ZeroRationalFunctionOutsideUnitDisk
theorem exercise_4_3_28_counterexample :
    (1:ℝ) < |2| ∧ absolute (fun n => (0:ℝ)/1*2^n) := by
  exact ⟨by norm_num,absoluteBridge.mpr (by simp)⟩

abbrev EventualAlternationViaGeometricPerturbation := @example_4_3_2 -- 213:20-33
abbrev EventualSignAndStrictMagnitudeDecay := @p213_l24 -- 213:24-31
abbrev QuadraticWeightRatioLimit := @example_4_3_10 -- 220:3-23
abbrev QuadraticWeightThreshold := @example_4_3_8 -- 218:21-219:4
abbrev StrictQuadraticComparisonAtZeroRefuted := @p218_l52_counterexample -- 218:52-55
abbrev StrictQuadraticLowerComparisonForPositiveExponent := @p218_l52_corrected -- 218:52-55
abbrev DerivativeGeometricThreshold := @example_4_3_12 -- 222:16-35
abbrev AllInversePowersHaveUnitRootLimit := @example_4_3_15 -- 225:31-53
abbrev TripleFactorialByForwardComparison := @exercise_4_3_19_b -- 241:48-51
abbrev UnitRatioDoesNotPreserveSignedConvergence := @exercise_4_3_21_b -- 241:85-87
abbrev AlternatingSineOfReciprocal := @exercise_4_3_25_c -- 242:13-17
abbrev CosineOverCubicRadical := @exercise_4_3_25_d -- 242:18-21
abbrev OddEvenProductDominatesSine := @exercise_4_3_27_d -- 242:47-49
abbrev ZeroRationalFunctionOutsideUnitDisk := @exercise_4_3_28_counterexample -- 242:50-53

end Trench.IntroductionToRealAnalysis.Chapter04
