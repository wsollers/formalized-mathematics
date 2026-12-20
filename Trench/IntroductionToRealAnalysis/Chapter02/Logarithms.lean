import Trench.IntroductionToRealAnalysis.Chapter02.Indeterminate
import Trench.IntroductionToRealAnalysis.Chapter02.DerivativeExercises
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! §2.4. Selected asymptotics, logarithmic iterations and the missing derivative. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Real Filter Set Topology
variable {f g : ℝ → ℝ} {a b c : ℝ} {L : Filter ℝ}

-- @105:25-29 MultipleAngleAtPi
theorem exercise_2_4_5 (n : ℕ) :
    Tendsto (fun x => sin (n*x)/sin x) (𝓝[≠] π) (𝓝 (-((-1:ℝ)^n)*n)) := by
  have u := ((hasDerivAt_id' π).const_mul (n:ℝ)).sin
  have v := hasDerivAt_sin π
  have h := (exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp u)
    (hasDerivAt_iff_tendsto_slope.mp v) (sin_nat_mul_pi n) sin_pi (by simp)).1
  simp [cos_nat_mul_pi,Pi.div_def,div_neg] at h
  simpa [mul_comm] using h

theorem expScale {u v : ℝ → ℝ} (hu : Tendsto u L atBot) (hv : Tendsto v L atTop) :
    Tendsto (fun x => sin (exp (u x))/exp (u x)) L (𝓝 1) ∧
    Tendsto (fun x => exp (v x)) L atTop :=
  ⟨(theorem_2_1_6.mp example_2_4_1).2.comp (tendsto_exp_atBot_nhdsGT.comp hu),
    tendsto_exp_atTop.comp hv⟩

-- @105:35-37 GaussianInsideSine
theorem exercise_2_4_7 : Tendsto (fun x => exp x*sin (exp (-(x^2)))) atTop (𝓝 0) := by
  have u : Tendsto (fun x : ℝ => x + -(x^2)) atTop atBot := by
    simpa [Function.comp_def,sub_eq_add_neg,add_comm] using
      tendsto_neg_atTop_atBot.comp example_2_4_9
  have t := (tendsto_exp_atBot.comp u).mul
    ((theorem_2_1_6.mp example_2_4_1).2.comp (tendsto_exp_atBot_nhdsGT.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))))
  rw [zero_mul] at t
  refine t.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_def,exp_add]
  field_simp [(exp_pos (-(x^2))).ne']

-- @105:41-44 RootTimesNegativeExponentialIncrement
theorem exercise_2_4_9 :
    Tendsto (fun x => √x*(exp (-1/x)-1)) atTop (𝓝 0) := by
  have v := atOrigin ((hasDerivAt_exp 0).sub_const 1) (by simp)
  have t := ((theorem_2_1_6.mp v).1.comp
    (tendsto_inv_atBot_nhdsLT_zero.comp tendsto_neg_atTop_atBot)).neg.div_atTop tendsto_sqrt_atTop
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_def,inv_neg,neg_div,one_div]
  field_simp [sqrt_pos.2 hx]; rw [sq_sqrt hx.le] <;> ring

-- @105:48-50 SineTimesLogTangent
theorem exercise_2_4_11 :
    Tendsto (fun x => sin x*log |tan x|) (𝓝[≠] π) (𝓝 0) := by
  have t : Tendsto tan (𝓝[≠] π) (𝓝 0) := by
    simpa using continuousAt_iff_punctured_nhds.mp
      (hasDerivAt_tan (x := π) (by simp)).continuousAt
  have u := ((continuous_mul_log.tendsto 0).comp t).mul
    (continuousAt_iff_punctured_nhds.mp (continuous_cos.continuousAt (x := π)))
  simp only [zero_mul] at u
  refine u.congr' ?_
  filter_upwards [(approach π).eventually (continuous_cos.continuousAt.eventually
    (isOpen_ne.mem_nhds (by simp : cos π ≠ 0)))] with x hx
  simp only [Function.comp_def,log_abs,tan_eq_sin_div_cos]
  field_simp

-- @105:57-61 SquareRootIncrementAtInfinity
theorem exercise_2_4_13 : Tendsto (fun x : ℝ => √(x+1)-√x) atTop (𝓝 0) := by
  have t := tendsto_atTop_mono (g := fun x : ℝ => √(x+1)+√x)
    (fun x => le_add_of_nonneg_left (sqrt_nonneg _)) tendsto_sqrt_atTop
  refine t.inv_tendsto_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  have u : 0 < √(x+1)+√x := by positivity
  rw [Pi.inv_apply,inv_eq_one_div,div_eq_iff u.ne']
  nlinarith [sq_sqrt h.le,sq_sqrt (by linarith : 0 ≤ x+1)]

theorem logFactor (h : Tendsto f L (𝓝 0)) (u : ∀ᶠ x in L, f x ≠ 0)
    (q : Tendsto (fun x => g x/f x) L (𝓝 a)) :
    Tendsto (fun x => |f x| ^ g x) L (𝓝 1) := by
  conv_rhs => rw [← exp_zero]
  refine p104_l03 (u.mono fun _ hx => abs_pos.mpr hx) ?_ (continuous_exp.tendsto 0)
  have t := ((continuous_mul_log.tendsto 0).comp h).mul q
  simp only [zero_mul] at t
  refine t.congr' ?_
  filter_upwards [u] with x hx
  simp only [Function.comp_def,log_abs]; field_simp

-- @105:81-83 SineRaisedToTangent
theorem exercise_2_4_17 : Tendsto (fun x => |sin x| ^ tan x) (𝓝[≠] π) (𝓝 1) := by
  have d := hasDerivAt_sin π
  have e := hasDerivAt_tan (x := π) (by simp)
  obtain ⟨v,u⟩ := exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp e)
    (hasDerivAt_iff_tendsto_slope.mp d) tan_pi sin_pi (by simp)
  exact logFactor (by simpa using continuousAt_iff_punctured_nhds.mp d.continuousAt) u v

-- @105:87-89 SineRaisedToArgument
theorem exercise_2_4_19 : Tendsto (fun x => |sin x| ^ x) (𝓝[≠] 0) (𝓝 1) := by
  have d := hasDerivAt_sin 0
  obtain ⟨v,u⟩ := exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_id' (0:ℝ)))
    (hasDerivAt_iff_tendsto_slope.mp d) rfl sin_zero (by simp)
  exact logFactor (by simpa using continuousAt_iff_punctured_nhds.mp d.continuousAt) u v

-- @105:93-95 PowerWithSmallSineExponent
theorem exercise_2_4_21 : Tendsto (fun x : ℝ => x^sin (1/x)) atTop (𝓝 1) := by
  conv_rhs => rw [← exp_zero]
  refine p104_l03 (eventually_gt_atTop 0) ?_ (continuous_exp.tendsto 0)
  have t := (exercise_2_4_27 1).mul exercise_2_4_8
  simp only [zero_mul,rpow_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp

-- @105:104-106 PowerLogRightDichotomy
theorem exercise_2_4_23 (a : ℝ) :
    Tendsto (fun x : ℝ => x^a*log x) (𝓝[>] 0) (if 0 < a then 𝓝 0 else atBot) := by
  split
  · simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r := a) (by assumption)
  · rename_i ha
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [self_mem_nhdsWithin,
      (theorem_2_1_6.mp (approach 0)).2.eventually (gt_mem_nhds zero_lt_one),
      tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot b)] with x (hx : 0 < x) h t
    have w := mul_le_mul_of_nonpos_right
      (one_le_rpow_of_pos_of_le_one_of_nonpos hx h.le (le_of_not_gt ha)) (log_nonpos hx.le h.le)
    exact le_trans (by simpa using w : x ^ a * log x ≤ log x) t

-- @105:134-136 PowerMinusLogDichotomy
theorem exercise_2_4_29 (a : ℝ) :
    Tendsto (fun x : ℝ => x^a-log x) atTop (if 0 < a then atTop else atBot) := by
  split
  · rename_i p
    have t := (tendsto_rpow_atTop p).atTop_mul_pos (show (0:ℝ) < 1-0 by norm_num)
      ((isLittleO_log_rpow_atTop p).tendsto_div_nhds_zero.const_sub 1)
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
    field_simp [(rpow_pos_of_pos h a).ne']
  · rename_i h
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (1:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop (1-b))] with x m t
    linarith [rpow_le_one_of_one_le_of_nonpos m (le_of_not_gt h)]

-- @105:137-139 GaussianGrowthLeftTail
theorem exercise_2_4_30 : Tendsto (fun x => exp (x^2)*sin (exp x)) atBot atTop := by
  have u : Tendsto (fun x : ℝ => x^2+x) atBot atTop := by
    simpa [Function.comp_def] using example_2_4_9.comp tendsto_neg_atBot_atTop
  obtain ⟨t,v⟩ := expScale tendsto_id u
  refine (v.atTop_mul_pos zero_lt_one t).congr' (Eventually.of_forall fun x => ?_)
  rw [exp_add]; simp only [id_eq]; field_simp [(exp_pos x).ne']

-- @106:19-21 LogarithmicChangeOfScale
theorem exercise_2_4_35 (a : ℝ) :
    Tendsto (fun x => log x^a*log (log x)) (𝓝[>] 1) (if 0 < a then 𝓝 0 else atBot) := by
  apply (exercise_2_4_23 a).comp
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuousAt_log (x := 1) one_ne_zero).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with x (h : 1 < x) using log_pos h

-- @106:58-59 FillMissingDerivative
theorem exercise_2_4_41_a (c : ContinuousAt f a)
    (d : ∀ᶠ x in 𝓝[≠] a, DifferentiableAt ℝ f x)
    (t : Tendsto (deriv f) (𝓝[≠] a) (𝓝 b)) : HasDerivAt f b a ∧ ContinuousAt (deriv f) a := by
  have h : HasDerivAt f b a := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [show slope f a = (fun x => (f x-f a)/(x-a)) from funext fun x => slope_def_field f a x]
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := deriv f) (g' := fun _ => 1)
      (d.mono fun _ h => h.hasDerivAt.sub_const _) (Eventually.of_forall fun x =>
        (hasDerivAt_id' x).sub_const _) (Eventually.of_forall fun _ => one_ne_zero)
      (by simpa using (continuousAt_iff_punctured_nhds.mp c).sub_const (f a))
      (by simpa using (approach a).sub_const a) (by simpa)
  exact ⟨h,continuousAt_iff_punctured_nhds.mpr (by rwa [h.deriv])⟩

-- @106:60-62 JumpWithFlatSides
theorem exercise_2_4_41_b : ∃ f : ℝ → ℝ, (∀ x ≠ 0, HasDerivAt f 0 x) ∧
    Tendsto (deriv f) (𝓝[≠] 0) (𝓝 0) ∧ ¬ ContinuousAt f 0 ∧ ¬ DifferentiableAt ℝ f 0 := by
  let u : ℝ → ℝ := fun x => if x ≤ 0 then -1 else 1
  have h (x : ℝ) (hx : x ≠ 0) : HasDerivAt u 0 x := by
    rcases hx.lt_or_gt with m|m
    · exact (hasDerivAt_const x (-1:ℝ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds m) fun _ v => if_pos (le_of_lt v))
    · exact exercise_2_3_15_b.1 x m
  have nc : ¬ ContinuousAt u 0 := by
    intro e
    have v := (exercise_2_2_2.mp e).2
    have w : Tendsto u (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (p : 0 < x) using (if_neg p.not_ge).symm
    exact absurd (tendsto_nhds_unique v w) (by norm_num [u])
  refine ⟨u,h,tendsto_const_nhds.congr' ?_,nc,fun t => nc t.continuousAt⟩
  filter_upwards [self_mem_nhdsWithin] with x (p : x ≠ 0) using (h x p).deriv.symm

-- @106:63-68 IteratedLogarithms
def p106_l63 (n : ℕ) (x : ℝ) := log^[n] x

-- @106:69-72 LogFirstIteration
theorem exercise_2_4_42_a (n : ℕ) (x : ℝ) :
    p106_l63 (n+1) x = p106_l63 n (log x) := Function.iterate_succ_apply ..

theorem logThreshold (n : ℕ) :
    Tendsto (p106_l63 n) (𝓝[>] (exp^[n] 0)) (𝓝[>] 0) := by
  induction n with
  | zero => exact tendsto_id
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.comp (show Tendsto log (𝓝[>] (exp (exp^[n] 0))) (𝓝[>] (exp^[n] 0)) from ?_)
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuousAt_log (exp_pos (exp^[n] 0)).ne').tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (exp (exp^[n] 0))))
    · filter_upwards [self_mem_nhdsWithin] with x (h : exp (exp^[n] 0) < x)
      simpa using log_lt_log (exp_pos _) h

-- @106:73-74 LogThresholdLimits
theorem exercise_2_4_42_b (n : ℕ) :
    Tendsto (p106_l63 n) (𝓝[>] (exp^[n] 0)) (𝓝 0) ∧
    Tendsto (p106_l63 (n+1)) (𝓝[>] (exp^[n] 0)) atBot := by
  refine ⟨(logThreshold n).mono_right nhdsWithin_le_nhds,?_⟩
  unfold p106_l63
  rw [Function.iterate_succ']
  exact
    tendsto_log_nhdsGT_zero.comp (logThreshold n)

-- @106:75-77 IteratedLogPowerAtThreshold
theorem exercise_2_4_42_c (n : ℕ) (h : 0 < a) :
    Tendsto (fun x => p106_l63 n x^a*p106_l63 (n+1) x) (𝓝[>] (exp^[n] 0)) (𝓝 0) := by
  simpa [p106_l63,Function.comp_def,Function.iterate_succ_apply',if_pos h] using
    (exercise_2_4_23 a).comp (logThreshold n)

-- @106:78-80 SuccessiveLogarithmPowers
theorem exercise_2_4_42_d (n : ℕ) (a : ℝ) :
    Tendsto (fun x => p106_l63 (n+1) x^a/p106_l63 n x) atTop (𝓝 0) := by
  have h : Tendsto (p106_l63 n) atTop atTop := by
    induction n with
    | zero => exact tendsto_id
    | succ n ih => exact ih.comp tendsto_log_atTop
  simpa [p106_l63,Function.comp_def,Function.iterate_succ_apply'] using (exercise_2_4_27 a).comp h

-- @107:6-9 AbsoluteSelfPower
theorem exercise_2_4_44_a (t : Tendsto f L (𝓝 0)) (p : ∀ᶠ x in L, f x ≠ 0) :
    Tendsto (fun x => |f x| ^ f x) L (𝓝 1) :=
  logFactor (a := 1) t p (tendsto_const_nhds.congr' (p.mono fun _ h => (div_self h).symm))

-- @107:14-16 AbsoluteReciprocalPower
theorem exercise_2_4_44_c (t : Tendsto f L atTop) :
    Tendsto (fun x => |f x| ^ (1/f x)) L (𝓝 1) :=
  (example_2_4_12.comp t).congr' ((t.eventually (eventually_ge_atTop 0)).mono
    fun _ h => by simp [abs_of_nonneg h])

-- @107:17-29 EqualGrowingArguments
theorem exercise_2_4_45_counterexample :
    (∀ x : ℝ, HasDerivAt id 1 x) ∧ Tendsto (fun _ : ℝ => (1:ℝ)/1) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => (1+x)^(1/x)) atTop (𝓝 1) ∧ (1:ℝ) ≠ exp 1 := by
  refine ⟨hasDerivAt_id,by simp,?_,(one_lt_exp_iff.mpr zero_lt_one).ne⟩
  have t := (example_2_4_7.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2)).add (exercise_2_4_27 1)
  simp only [rpow_one,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at t
  conv_rhs => rw [← exp_zero]
  refine p104_l03 ((eventually_gt_atTop 0).mono fun x h => by linarith) ?_ (continuous_exp.tendsto 0)
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [show log (1+x) = log (1+1/x)+log x by
    rw [← log_mul (by positivity) hx.ne']
    congr 1; field_simp; ring]
  field_simp

abbrev MultipleAngleAtPi := @exercise_2_4_5
abbrev GaussianInsideSine := @exercise_2_4_7
abbrev RootTimesNegativeExponentialIncrement := @exercise_2_4_9
abbrev SineTimesLogTangent := @exercise_2_4_11
abbrev SquareRootIncrementAtInfinity := @exercise_2_4_13
abbrev SineRaisedToTangent := @exercise_2_4_17
abbrev SineRaisedToArgument := @exercise_2_4_19
abbrev PowerWithSmallSineExponent := @exercise_2_4_21
abbrev PowerLogRightDichotomy := @exercise_2_4_23
abbrev PowerMinusLogDichotomy := @exercise_2_4_29
abbrev GaussianGrowthLeftTail := @exercise_2_4_30
abbrev LogarithmicChangeOfScale := @exercise_2_4_35
abbrev FillMissingDerivative := @exercise_2_4_41_a
abbrev JumpWithFlatSides := @exercise_2_4_41_b
abbrev IteratedLogarithms := @p106_l63
abbrev LogFirstIteration := @exercise_2_4_42_a
abbrev LogThresholdLimits := @exercise_2_4_42_b
abbrev IteratedLogPowerAtThreshold := @exercise_2_4_42_c
abbrev SuccessiveLogarithmPowers := @exercise_2_4_42_d
abbrev AbsoluteSelfPower := @exercise_2_4_44_a
abbrev AbsoluteReciprocalPower := @exercise_2_4_44_c
abbrev EqualGrowingArguments := @exercise_2_4_45_counterexample

end
end Trench.IntroductionToRealAnalysis.Chapter02
