import Trench.IntroductionToRealAnalysis.Chapter02.Ratios
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §2.4. Logarithmic reduction of powers, and cancellation at a simple zero. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Set Real
variable {f g : ℝ → ℝ} {L : Filter ℝ} {a b c : ℝ}

theorem atOrigin (h : HasDerivAt f a 0) (z : f 0 = 0) :
    Tendsto (fun x => f x/x) (𝓝[≠] 0) (𝓝 a) := by
  simpa [slope_def_field,z,show slope f 0 = (fun x => (f x-f 0)/(x-0)) from funext fun x => slope_def_field f 0 x] using hasDerivAt_iff_tendsto_slope.mp h

-- @100:21-31 SineOverArgument
theorem example_2_4_1 : Tendsto (fun x => sin x/x) (𝓝[≠] 0) (𝓝 1) :=
  atOrigin (by simpa using hasDerivAt_sin 0) sin_zero

-- @100:32-43 NegativeExponentialLeftTail
theorem example_2_4_2 : Tendsto (fun x => exp (-x)/x) atBot atBot := by
  simpa only [Function.comp_def,pow_one,div_neg,neg_neg] using tendsto_neg_atTop_atBot.comp
    ((tendsto_exp_div_pow_atTop 1).comp tendsto_neg_atBot_atTop)

-- @100:44-64 ExponentialDominatesQuadratic
theorem example_2_4_3 : Tendsto (fun x => exp x/x^2) atTop atTop :=
  tendsto_exp_div_pow_atTop 2

theorem cosineSecond : Tendsto (fun x => (1-cos x)/x^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := sin) (g' := fun x => 2*x)
    (Eventually.of_forall fun x => by simpa using (hasDerivAt_cos x).const_sub 1)
    (Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0) using mul_ne_zero (by norm_num) h
  · simpa using ((continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds).const_sub 1
  · simpa using (approach 0).pow 2
  · exact (example_2_4_1.div_const 2).congr' (Eventually.of_forall fun x => by
      simp only [div_eq_mul_inv,mul_inv_rev]; ring)

-- @101:3-48 QuarticCancellation
theorem example_2_4_4 :
    Tendsto (fun x => (4-4*cos x-2*sin x^2)/x^4) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have t := (cosineSecond.pow 2).const_mul 2
  norm_num at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

-- @105:30-34 LogIncrement
theorem exercise_2_4_6 : Tendsto (fun x => log (1+x)/x) (𝓝[≠] 0) (𝓝 1) := by
  apply atOrigin _ (by simp)
  simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)

-- @101:49-82 RemovingGaussianFactor
theorem p101_l49 : Tendsto (fun x => exp (-(x^2))*log (1+x)/x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [mul_div_assoc] using ((continuous_exp.tendsto _).comp
    ((approach 0).pow 2).neg).mul exercise_2_4_6

-- @102:13-16 ZeroTimesEscape
def p102_l13 (f g : ℝ → ℝ) (L : Filter ℝ) :=
  (Tendsto f L (𝓝 0) ∧ EscapeToEnd g L) ∨ (Tendsto g L (𝓝 0) ∧ EscapeToEnd f L)

-- @102:17-25 TurningProductsIntoRatios
theorem p102_l17 (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x*y = x/(1/y) ∧ x*y = y/(1/x) := by constructor <;> field_simp

-- @102:26-50 RightLogProduct
theorem example_2_4_6 : Tendsto (fun x => x*log x) (𝓝[>] 0) (𝓝 0) := by
  simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one

-- @102:51-103:19 LogIncrementAtInfinity
theorem example_2_4_7 : Tendsto (fun x => x*log (1+1/x)) atTop (𝓝 1) :=
  Real.tendsto_mul_log_one_add_div_atTop 1

-- @103:20-27 DifferenceOfLikeEscapes
def p103_l20 (f g : ℝ → ℝ) (L : Filter ℝ) :=
  (Tendsto f L atTop ∧ Tendsto g L atTop) ∨ (Tendsto f L atBot ∧ Tendsto g L atBot)

theorem sineSecond : Tendsto (fun x => (sin x-x)/x^2) (𝓝[≠] 0) (𝓝 0) := by
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => cos x-1) (g' := fun x => 2*x)
    (Eventually.of_forall fun x => (hasDerivAt_sin x).sub (hasDerivAt_id' x))
    (Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0) using mul_ne_zero (by norm_num) h
  · simpa using ((continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds).sub (approach 0)
  · simpa using (approach 0).pow 2
  · have h := (cosineSecond.mul (approach 0)).neg.div_const 2
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    field_simp <;> ring

-- @103:28-57 SineSingularTermsCancel
theorem example_2_4_8 : Tendsto (fun x => sin x/x^2-1/x) (𝓝[≠] 0) (𝓝 0) := by
  refine sineSecond.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  field_simp <;> ring

-- @103:58-85 QuadraticOutgrowsLinear
theorem example_2_4_9 : Tendsto (fun x : ℝ => x^2-x) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  change x ≤ x^2-x
  nlinarith

-- @104:3-16 ExponentViaLogProduct
theorem p104_l03 (p : ∀ᶠ x in L, 0 < f x) {T U : Filter ℝ}
    (u : Tendsto (fun x => log (f x)*g x) L T) (v : Tendsto exp T U) :
    Tendsto (fun x => f x ^ g x) L U :=
  (v.comp u).congr' (p.mono fun x hx => (rpow_def_of_pos hx _).symm)

-- @104:17-25 ThreePowerForms
def p104_l17 (f g : ℝ → ℝ) (L : Filter ℝ) :=
  (∀ᶠ x in L, 0 < f x) ∧ (p100_l08 f g L ∨
    (Tendsto f L (𝓝 1) ∧ EscapeToEnd g L) ∨ (Tendsto f L atTop ∧ Tendsto g L (𝓝 0)))

-- @104:26-30 SelfPowerAtZero
theorem example_2_4_10 : Tendsto (fun x : ℝ => x^x) (𝓝[>] 0) (𝓝 1) := by
  rw [← exp_zero]
  exact p104_l03 self_mem_nhdsWithin (by simpa [mul_comm] using! example_2_4_6)
    (continuous_exp.tendsto 0)

-- @104:31-47 UnitBaseReciprocalIncrement
theorem example_2_4_11 : Tendsto (fun x : ℝ => x^(1/(x-1))) (𝓝[≠] 1) (𝓝 (exp 1)) := by
  refine p104_l03 ((approach 1).eventually (lt_mem_nhds zero_lt_one)) ?_ (continuous_exp.tendsto 1)
  simpa [show slope log 1 = (fun x => (log x-log 1)/(x-1)) from funext fun x => slope_def_field log 1 x,one_div,div_eq_mul_inv] using
    hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0))

-- @104:48-105:5 VanishingExponentOnTail
abbrev example_2_4_12 := tendsto_rpow_div

-- @105:10-14 InverseCircularRatio
theorem exercise_2_4_2 :
    Tendsto (fun x => arctan x/arcsin x) (𝓝[≠] 0) (𝓝 1) := by
  have u := atOrigin (hasDerivAt_arctan 0) arctan_zero
  have v := atOrigin (hasDerivAt_arcsin (by norm_num : (0:ℝ) ≠ -1) (by norm_num)) arcsin_zero
  norm_num at u v
  have t := u.div v one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0) using div_div_div_cancel_right₀ h _ _

-- @105:15-19 CosineVersusLogarithm
theorem exercise_2_4_3 :
    Tendsto (fun x => (1-cos x)/log (1+x^2)) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have sq : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (approach 0).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0) using pow_ne_zero _ h
  have t := cosineSecond.div (exercise_2_4_6.comp sq) one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  exact div_div_div_cancel_right₀ (pow_ne_zero _ h) _ _

-- @105:20-24 RightExponentialPole
theorem exercise_2_4_4 :
    Tendsto (fun x => (1+cos x)/(exp x-1)) (𝓝[>] 0) atTop := by
  have u : Tendsto (fun x => exp x-1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using
      ((continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).sub_const 1,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x) using sub_pos.mpr (one_lt_exp_iff.mpr h)
  simpa [div_eq_mul_inv] using (((continuous_cos.tendsto 0).mono_left
    nhdsWithin_le_nhds).const_add 1).pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp u)

-- @105:38-40 ReciprocalSineScale
theorem exercise_2_4_8 : Tendsto (fun x => x*sin (1/x)) atTop (𝓝 1) := by
  simpa [Function.comp_def,one_div,div_eq_mul_inv,mul_comm] using
    (theorem_2_1_6.mp example_2_4_1).2.comp tendsto_inv_atTop_nhdsGT_zero

theorem tangentFirst : Tendsto (fun x => tan x/x) (𝓝[≠] 0) (𝓝 1) :=
  atOrigin (by simpa using hasDerivAt_tan (x := 0) (by norm_num)) tan_zero

-- @105:45-47 TangentLogProduct
theorem exercise_2_4_10 : Tendsto (fun x => tan x*log x) (𝓝[>] 0) (𝓝 0) := by
  have t := (theorem_2_1_6.mp tangentFirst).2.mul example_2_4_6
  rw [one_mul] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : 0 < x)
  field_simp

-- @105:51-56 ReciprocalDominatesTangentLog
theorem exercise_2_4_12 : Tendsto (fun x => 1/x+log (tan x)) (𝓝[>] 0) atTop := by
  have q := (theorem_2_1_6.mp tangentFirst).2
  have u := (approach 0)
  have v := (theorem_2_1_6.mp u).2.mul ((continuousAt_log one_ne_zero).tendsto.comp q)
  have w := tendsto_inv_nhdsGT_zero.atTop_mul_pos
    (show (0:ℝ) < 1+(0+0*log 1) by norm_num) ((example_2_4_6.add v).const_add 1)
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin,q.eventually (lt_mem_nhds zero_lt_one)] with x (h : 0 < x) p
  have m := (div_pos_iff_of_pos_right h).mp p
  simp only [Function.comp_def,log_div m.ne' h.ne']
  field_simp <;> ring

-- @105:70-72 CotangentCosecantCancellation
theorem exercise_2_4_15 :
    Tendsto (fun x => cos x/sin x-1/sin x) (𝓝[≠] 0) (𝓝 0) := by
  have t := atOrigin (hasDerivAt_cos 0 |>.sub_const 1) (by simp)
  norm_num at t
  have u := t.div example_2_4_1 one_ne_zero
  rw [div_one] at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
  rw [Pi.div_apply,div_div_div_cancel_right₀ h,sub_div]

-- @105:73-80 SineReciprocalCancellation
theorem exercise_2_4_16 :
    Tendsto (fun x => 1/sin x-1/x) (𝓝[≠] 0) (𝓝 0) := by
  have t := sineSecond.neg.div example_2_4_1 one_ne_zero
  norm_num at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin,example_2_4_1.eventually (lt_mem_nhds zero_lt_one)]
    with x (h : x ≠ 0) p
  have m : sin x ≠ 0 := by intro e; rw [e,zero_div] at p; exact lt_irrefl _ p
  simp only [Pi.div_apply]
  field_simp <;> ring

-- @105:90-92 ExponentialLimitAtZero
theorem exercise_2_4_20 :
    Tendsto (fun x : ℝ => (1+x)^(1/x)) (𝓝[≠] 0) (𝓝 (exp 1)) := by
  refine p104_l03 (((approach 0).const_add 1).eventually
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1+0))) ?_ (continuous_exp.tendsto 1)
  simpa only [one_div,div_eq_mul_inv,one_mul] using exercise_2_4_6

-- @105:107-111 NestedLogarithmAtEuler
theorem exercise_2_4_24 :
    Tendsto (fun x => log (log x)/sin (x-exp 1)) (𝓝[≠] (exp 1)) (𝓝 (1/exp 1)) := by
  have u := hasDerivAt_iff_tendsto_slope.mp
    ((hasDerivAt_log (exp_pos 1).ne').log (by simp))
  have v := hasDerivAt_iff_tendsto_slope.mp
    (((hasDerivAt_id' (exp 1)).sub_const (exp 1)).sin)
  simp [slope_def_field] at u v
  have w := u.div v one_ne_zero
  rw [div_one] at w
  rw [one_div]
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ exp 1)
  simp only [Pi.div_apply,slope_def_field,log_exp,log_one,sub_zero,sub_self,sin_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr h) _ _

-- @105:126-130 PowersOfLogGrowSlowerThanLinear
theorem exercise_2_4_27 (a : ℝ) :
    Tendsto (fun x => log x^a/x) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop a (s := 1) zero_lt_one).tendsto_div_nhds_zero

-- @105:131-133 HyperbolicDifference
theorem exercise_2_4_28 : Tendsto (fun x => cosh x-sinh x) atTop (𝓝 0) := by
  refine tendsto_exp_neg_atTop_nhds_zero.congr' (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cosh_sub_sinh]

-- @106:3-5 SquaredLogarithmicIncrement
theorem exercise_2_4_31 :
    Tendsto (fun x => x*(x+1)*log (1+1/x)^2) atTop (𝓝 1) := by
  have t := (example_2_4_7.pow 2).mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1)
  norm_num at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  field_simp <;> ring

-- @106:11-15 ExponentialDominatesEveryRealPower
abbrev exercise_2_4_33 := tendsto_exp_div_rpow_atTop

abbrev SineOverArgument := @example_2_4_1
abbrev NegativeExponentialLeftTail := @example_2_4_2
abbrev ExponentialDominatesQuadratic := @example_2_4_3
abbrev QuarticCancellation := @example_2_4_4
abbrev LogIncrement := @exercise_2_4_6
abbrev RemovingGaussianFactor := @p101_l49
abbrev ZeroTimesEscape := @p102_l13
abbrev TurningProductsIntoRatios := @p102_l17
abbrev RightLogProduct := @example_2_4_6
abbrev LogIncrementAtInfinity := @example_2_4_7
abbrev DifferenceOfLikeEscapes := @p103_l20
abbrev SineSingularTermsCancel := @example_2_4_8
abbrev QuadraticOutgrowsLinear := @example_2_4_9
abbrev ExponentViaLogProduct := @p104_l03
abbrev ThreePowerForms := @p104_l17
abbrev SelfPowerAtZero := @example_2_4_10
abbrev UnitBaseReciprocalIncrement := @example_2_4_11
abbrev VanishingExponentOnTail := @example_2_4_12
abbrev InverseCircularRatio := @exercise_2_4_2
abbrev CosineVersusLogarithm := @exercise_2_4_3
abbrev RightExponentialPole := @exercise_2_4_4
abbrev ReciprocalSineScale := @exercise_2_4_8
abbrev TangentLogProduct := @exercise_2_4_10
abbrev ReciprocalDominatesTangentLog := @exercise_2_4_12
abbrev CotangentCosecantCancellation := @exercise_2_4_15
abbrev SineReciprocalCancellation := @exercise_2_4_16
abbrev ExponentialLimitAtZero := @exercise_2_4_20
abbrev NestedLogarithmAtEuler := @exercise_2_4_24
abbrev PowersOfLogGrowSlowerThanLinear := @exercise_2_4_27
abbrev HyperbolicDifference := @exercise_2_4_28
abbrev SquaredLogarithmicIncrement := @exercise_2_4_31
abbrev ExponentialDominatesEveryRealPower := @exercise_2_4_33

end
end Trench.IntroductionToRealAnalysis.Chapter02
