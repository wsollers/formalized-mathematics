import Trench.IntroductionToRealAnalysis.Chapter04.Magnitudes
import Trench.IntroductionToRealAnalysis.Chapter04.Powers
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real MeasureTheory Lebl.BasicAnalysis1.Chapter02
open FunctionSums (PointwiseLimitOn PointwiseSeriesOn UniformLimitOn UniformSeriesOn FunctionPartialSum
  SinePowerTerm HarmonicSineTerm)
open scoped Topology Interval
variable {a b r : ℝ} {u : ℕ → ℝ}

-- @265:14-22 SineIntegralOnPositiveInterval
theorem exercise_4_4_14_a :
    Lim (fun n => ∫ x in (1:ℝ)..4, n/x*sin (x/n)) 3 := by
  have h : (∫ _ in (1:ℝ)..4, (1:ℝ)) = 3 := by norm_num
  conv_rhs => rw [← h]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · filter_upwards with n; exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards with x hx
    rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 4)] at hx
    have p : 0 < x := one_pos.trans hx.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < n/x)]
    refine (mul_le_mul_of_nonneg_left abs_sin_le_abs (by positivity)).trans ?_
    rw [abs_of_pos (by positivity)]; field_simp <;> exact le_rfl
  · exact intervalIntegrable_const
  · filter_upwards with x hx
    rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 4)] at hx
    have p : 0 < x := one_pos.trans hx.1
    simpa [mul_div_right_comm,div_self p.ne'] using (exercise_4_4_1_f x).div_const x

-- @265:23-28 RationalStepIntegral
theorem exercise_4_4_14_b :
    Lim (fun n => ∫ x in (0:ℝ)..2, 1/(1+x^(2*n))) 1 := by
  let f := (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))
  have h : (∫ x in (0:ℝ)..2, f x) = 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
      (Ioc_subset_Ioc_right (by norm_num : (1:ℝ) ≤ 2)),← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  conv_rhs => rw [← h]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · filter_upwards with n; exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards with n
    filter_upwards with x hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
    have p := hx.1
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact div_le_self zero_le_one (by linarith [show 0 ≤ x^(2*n) by positivity])
  · exact intervalIntegrable_const
  · filter_upwards [Measure.ae_ne volume (1:ℝ)] with x h hx
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 2)] at hx
    have p := hx.1
    simp_rw [pow_mul]
    rcases h.lt_or_gt with k|k
    · rw [show f x = 1 from indicator_of_mem (show x ∈ Ioc (0:ℝ) 1 from ⟨p,k.le⟩) _]
      simpa [Pi.div_def] using! (tendsto_const_nhds (x := (1:ℝ))).div
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg x)
          (show x^2 < 1 by nlinarith)).const_add 1) (by norm_num)
    · rw [show f x = 0 from indicator_of_notMem (show x ∉ Ioc (0:ℝ) 1 from fun z => k.not_ge z.2) _]
      exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop_atTop_of_one_lt (show 1 < x^2 by nlinarith)))

-- @265:29-33 ConcentratedGaussianArea
theorem exercise_4_4_14_c :
    Lim (fun n => ∫ x in (0:ℝ)..1, n*x*exp (-(n:ℝ)*x^2)) (1/2) := by
  have h := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).const_sub 1
  have e := h.div_const 2
  rw [sub_zero] at e
  refine e.congr' (Eventually.of_forall fun n => ?_)
  have d (x : ℝ) : HasDerivAt (fun y => -exp (-(n:ℝ)*y^2)/2)
      (n*x*exp (-(n:ℝ)*x^2)) x := by
    apply (((((hasDerivAt_id' x).pow 2).const_mul (-(n:ℝ))).exp.neg).div_const 2).congr_deriv
    norm_num; ring
  dsimp only
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

-- @265:34-42 ExponentialApproximationArea
theorem exercise_4_4_14_d :
    Lim (fun n => ∫ x in (0:ℝ)..1, (1+x/n)^n) (exp 1-1) := by
  have h : (∫ x in (0:ℝ)..1, exp x) = exp 1-1 := by simp
  conv_rhs => rw [← h]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => exp 1)
  · filter_upwards with n; exact (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have p := hx.1
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (pow_le_pow_left₀ (by positivity) (show 1+x/n ≤ exp (x/n) by
      linarith [add_one_le_exp (x/n)]) n).trans
    rw [← exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
    exact exp_le_exp.mpr hx.2
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun x _ => tendsto_one_add_div_pow_exp x

lemma orientedIntegral {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (u : UniformSeriesOn F f (uIcc a b)) (h : ∀ n, Continuous (F n)) :
    OrderedSum (fun n => ∫ x in a..b, F n x) (∫ x in a..b, f x) := by
  rcases lt_trichotomy a b with k|k|k
  · rw [uIcc_of_le k.le] at u
    exact (FunctionSums.integralSum k (fun n => (h n).continuousOn) u).2
  · subst b; simp [OrderedSum,definition_2_5_1,prefixSum,Lim]; exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [prefixSum])
  · rw [uIcc_of_ge k.le] at u
    have t := scaleOrdered (-1) (FunctionSums.integralSum k (fun n => (h n).continuousOn) u).2
    simpa only [neg_one_mul,← intervalIntegral.integral_symm] using t

-- @266:30-52 IntegratedGaussianExpansion
theorem exercise_4_4_27_a (x : ℝ) :
    OrderedSum (fun n => (-1:ℝ)^n*x^(2*n+1)/(n.factorial*idx (2*n)))
      (∫ t in (0:ℝ)..x, exp (-t^2)) := by
  let F := fun n : ℕ => fun t : ℝ => (-1:ℝ)^n*t^(2*n)/n.factorial
  have h : UniformSeriesOn F (fun t => exp (-t^2)) (uIcc 0 x) := by
    have k := FunctionSums.exponential (x^2)
    refine Lebl.BasicAnalysis1.Chapter06.p229_l35.mpr fun ε p => ?_
    obtain ⟨N,w⟩ := Lebl.BasicAnalysis1.Chapter06.p229_l35.mp k ε p
    refine ⟨N,fun n hn y hy => ?_⟩
    have l : y^2 ≤ x^2 := by
      rcases mem_uIcc.mp hy with e|e <;> nlinarith [e.1,e.2]
    have hy' := w n hn (-y^2) ⟨by linarith,by nlinarith [sq_nonneg y,sq_nonneg x]⟩
    unfold FunctionPartialSum at hy' ⊢
    convert! hy' using 3
    apply Finset.sum_congr rfl; intro i _
    simp only [F,pow_mul]; rw [neg_pow (y^2)]
  convert orientedIntegral h (fun n => by unfold F; fun_prop) using 1
  ext n
  simp [F,idx,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,mul_inv_rev]
  field_simp <;> ring

def ac (n : ℕ) (x : ℝ) := (-1:ℝ)^n/idx n*cos (x/idx n)
def acD (n : ℕ) (x : ℝ) := (-1:ℝ)^(n+1)/idx n^2*sin (x/idx n)

-- @262:40-75 CosineReciprocalsDifferentiated
theorem example_4_4_17 (p : 0 ≤ r) :
    ∃ g, UniformSeriesOn acD g univ ∧ ∃ f, UniformSeriesOn ac f (Icc (-r) r) ∧
      ∀ x ∈ Icc (-r) r, HasDerivWithinAt f (g x) (Icc (-r) r) x ∧
        OrderedSum (fun n => acD n x) (g x) := by
  have w : ∀ n, ∀ x ∈ (univ : Set ℝ), |acD n x| ≤ 1/idx n^2 := by
    intro n x _
    rw [acD,abs_mul,abs_div,abs_pow,abs_pow,abs_of_pos (idxPos n),abs_neg,abs_one,one_pow]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  have u := (FunctionSums.majorant w shiftedSquares).1
  refine ⟨_,u,theorem_4_4_20 (F := ac) (D := acD) (c := log 2) ?_ (u.mono (subset_univ _))
    (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith,p⟩) ?_⟩
  · intro n x _
    apply HasDerivAt.hasDerivWithinAt
    apply (((hasDerivAt_id' x).div_const (idx n)).cos.const_mul ((-1:ℝ)^n/idx n)).congr_deriv
    rw [acD,pow_succ]; have := idxPos n; field_simp <;> ring
  · simpa [ac,idx] using Ordered.logTwo

-- @266:63-66 SineReciprocalsByRepeatedDifferentiation
theorem exercise_4_4_29 (p : 0 ≤ r) :
    ∃ f, UniformSeriesOn (fun n x => (-1:ℝ)^n*sin (x/idx n)) f (Icc (-r) r) := by
  obtain ⟨_,_,g,u,_⟩ := example_4_4_17 p
  have d (n : ℕ) (x : ℝ) : HasDerivAt (fun t => (-1:ℝ)^n*sin (t/idx n)) (ac n x) x := by
    apply (((hasDerivAt_id' x).div_const (idx n)).sin.const_mul ((-1:ℝ)^n)).congr_deriv
    unfold ac; ring
  have z : OrderedSum (fun n => (-1:ℝ)^n*sin (0/idx n)) 0 := by
    simp [OrderedSum,definition_2_5_1,prefixSum,Lim]; exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => by simp [prefixSum])
  obtain ⟨f,h,_⟩ := theorem_4_4_20 (fun n x _ => (d n x).hasDerivWithinAt) u
    (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith,p⟩) z
  exact ⟨f,h⟩

-- @266:67-70 AlternatingScaledSines
theorem exercise_4_4_30 (p : 0 ≤ r) (hp : ∀ i, 0 < u i) (hu : StrictAnti u)
    {k : ℕ} (hk : 0 < k) (s : seriesConv (fun i => u i^k)) :
    ∃ f, UniformSeriesOn (fun n x => (-1:ℝ)^n*sin (u n*x)) f (Icc (-r) r) := by
  have t : Lim u 0 := by
    refine definition_2_1_2.mpr fun ε e => ?_
    obtain ⟨N,h⟩ := definition_2_1_2.mp (proposition_2_5_9 s) (ε^k) (pow_pos e k)
    refine ⟨N,fun n hn => ?_⟩
    rw [sub_zero,abs_of_pos (hp n)]
    by_contra! a
    have m := h n hn
    rw [sub_zero,abs_of_pos (pow_pos (hp n) k)] at m
    exact m.not_ge (pow_le_pow_left₀ e.le a _)
  obtain ⟨N,h⟩ := eventually_atTop.mp ((t.mul_const r).eventually
    (gt_mem_nhds (by simpa using half_pos pi_pos : 0*r < π/2)))
  let B := fun n x => sin (u (max N n)*x)
  rw [p256_l03 (G := fun n x => (-1:ℝ)^n*B n x) (by
    filter_upwards [eventually_ge_atTop N] with n hn; simp [B,max_eq_right hn,EqOn])]
  apply FunctionSums.monotoneFactors (A := fun n _ => (-1:ℝ)^n) (B := B) (M := 1)
  · exact fun n _ _ => Ordered.unitSigns.1 n
  · intro x hx
    have b (i) : u (max N i)*x ∈ Icc (-(π/2)) (π/2) := by
      rw [mem_Icc,← abs_le,abs_mul,abs_of_pos (hp _)]
      exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (hp _).le).trans (h _ (le_max_left _ _)).le
    rcases le_total x 0 with a|a
    · exact .inl fun i j k => sin_le_sin_of_le_of_le_pi_div_two (b i).1 (b j).2
        (mul_le_mul_of_nonpos_right (hu.antitone (max_le_max le_rfl k)) a)
    · exact .inr fun i j k => sin_le_sin_of_le_of_le_pi_div_two (b j).1 (b i).2
        (mul_le_mul_of_nonneg_right (hu.antitone (max_le_max le_rfl k)) a)
  · apply smallOn (d := fun n => u n*r) (by simpa using t.mul_const r)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    unfold B; rw [sub_zero,max_eq_right hn]
    apply abs_sin_le_abs.trans
    rw [abs_mul,abs_of_pos (hp n)]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hx) (hp n).le

abbrev SineIntegralOnPositiveInterval := @exercise_4_4_14_a -- 265:14-22
abbrev RationalStepIntegral := @exercise_4_4_14_b -- 265:23-28
abbrev ConcentratedGaussianArea := @exercise_4_4_14_c -- 265:29-33
abbrev ExponentialApproximationArea := @exercise_4_4_14_d -- 265:34-42
abbrev IntegratedGaussianExpansion := @exercise_4_4_27_a -- 266:30-52
abbrev CosineReciprocalsDifferentiated := @example_4_4_17 -- 262:40-75
abbrev SineReciprocalsByRepeatedDifferentiation := @exercise_4_4_29 -- 266:63-66
abbrev AlternatingScaledSines := @exercise_4_4_30 -- 266:67-70

end Trench.IntroductionToRealAnalysis.Chapter04
