import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Correction
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter08.Exercises04
import Mathlib.Analysis.Calculus.LHopital

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem helper_exp_ratio : Tendsto (fun z : ℝ => (exp z-1)/z) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_mul_inv,smul_eq_mul,mul_comm] using (hasDerivAt_exp 0).tendsto_slope_zero
noncomputable abbrev ExponentialRatioLimit := @helper_exp_ratio

theorem exercise_8_5_a :
    Tendsto (fun x : ℝ => (exp 1 - (1+x)^(1/x))/x) (𝓝[≠] 0) (𝓝 (exp 1/2)) := by
  have L : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have C := theorem_8_22_continuous.continuousAt (Ioi_mem_nhds (by norm_num : (-1:ℝ) < 0))
  have T := C.tendsto.comp L
  rw [theorem_8_22_zero] at T
  let z := fun x => -(x * StirlingAuxiliary x / 2)
  have P : Tendsto z (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((L.mul T).div_const 2).neg
    · filter_upwards [self_mem_nhdsWithin,T.eventually (lt_mem_nhds zero_lt_one)] with x hx h
      change x ≠ 0 at hx
      change 0 < StirlingAuxiliary x at h
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hx h.ne') two_ne_zero)
  have V := ((helper_exp_ratio.comp P).mul T).const_mul (exp 1/2)
  rw [one_mul,mul_one] at V
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin,P.eventually self_mem_nhdsWithin,
    L.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with x hx hz h
  change x ≠ 0 at hx
  change z x ≠ 0 at hz
  have E : log (1+x)*(1/x) = 1 + z x := by
    unfold z
    rw [theorem_8_22_formula h hx]
    field_simp
    ring
  change exp 1/2 * ((exp (z x)-1)/z x * StirlingAuxiliary x) = _
  rw [rpow_def_of_pos (by linarith : 0 < 1+x), E,exp_add]
  field_simp
  unfold z
  ring
noncomputable abbrev ExponentialPowerError := @exercise_8_5_a

theorem exercise_8_5_b :
    Tendsto (fun n : ℕ => (n:ℝ)/log n * ((n:ℝ)^(1/(n:ℝ))-1)) atTop (𝓝 1) := by
  have X : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have P : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp X, ?_⟩
    filter_upwards [X.eventually (eventually_gt_atTop 1)] with n h
    exact (div_pos (log_pos h) (zero_lt_one.trans h)).ne'
  apply (helper_exp_ratio.comp P).congr'
  filter_upwards [X.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,rpow_def_of_pos hn,one_div,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
noncomputable abbrev RootPowerError := @exercise_8_5_b

theorem helper_cosine_limit :
    Tendsto (fun x : ℝ => (1-cos x)/x^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have L : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have S : Tendsto (fun x : ℝ => sin x/x) (𝓝[≠] 0) (𝓝 1) := by
    simpa [div_eq_mul_inv,smul_eq_mul,mul_comm] using (hasDerivAt_sin 0).tendsto_slope_zero
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := sin) (g' := fun t => 2*t)
  · exact Eventually.of_forall fun t => by simpa using (hasDerivAt_cos t).const_sub 1
  · exact Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (continuous_cos.continuousAt.tendsto.comp L)
  · simpa using L.pow 2
  · apply (S.div_const 2).congr
    intro t; ring
noncomputable abbrev QuadraticCosineLimit := @helper_cosine_limit

theorem helper_sine_limit :
    Tendsto (fun x : ℝ => (x-sin x)/x^3) (𝓝[≠] 0) (𝓝 (1/6)) := by
  have L : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => 1-cos t) (g' := fun t => 3*t^2)
  · exact Eventually.of_forall fun t => (hasDerivAt_id' t).sub (hasDerivAt_sin t)
  · exact Eventually.of_forall fun t => by simpa using! (hasDerivAt_id' t).pow 3
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ht)
  · simpa using L.sub (continuous_sin.continuousAt.tendsto.comp L)
  · simpa using L.pow 3
  · have T := helper_cosine_limit.div_const 3
    rw [show (1/2:ℝ)/3 = 1/6 by norm_num] at T
    apply T.congr
    intro t; ring
noncomputable abbrev CubicSineLimit := @helper_sine_limit

theorem helper_tangent_limit :
    Tendsto (fun x : ℝ => (tan x-x)/x^3) (𝓝[≠] 0) (𝓝 (1/3)) := by
  have C : Tendsto cos (𝓝[≠] 0) (𝓝 1) := by
    simpa using (continuous_cos.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  have A := (helper_cosine_limit.sub helper_sine_limit).div C one_ne_zero
  norm_num at A
  apply A.congr'
  filter_upwards [self_mem_nhdsWithin,C.eventually (lt_mem_nhds zero_lt_one)] with t ht h
  change t ≠ 0 at ht
  simp only [Pi.div_apply,Pi.sub_apply]
  rw [tan_eq_sin_div_cos]
  field_simp
  ring
noncomputable abbrev CubicTangentLimit := @helper_tangent_limit

theorem exercise_8_5 :
    Tendsto (fun x : ℝ => (tan x-x)/(x*(1-cos x))) (𝓝[≠] 0) (𝓝 (2/3)) ∧
    Tendsto (fun x : ℝ => (x-sin x)/(tan x-x)) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have A := helper_tangent_limit.div helper_cosine_limit (by norm_num)
  have B := helper_sine_limit.div helper_tangent_limit (by norm_num)
  norm_num at A B
  constructor
  · apply A.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x ≠ 0 at hx
    simp only [Pi.div_apply]
    rw [div_div_div_comm,show x^3/x^2 = x by field_simp]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]
  · apply B.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_div_div_cancel_right₀ (pow_ne_zero 3 hx) _ _
noncomputable abbrev RefinedLimits := @exercise_8_5

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
