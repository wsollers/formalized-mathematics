import Trench.IntroductionToRealAnalysis.Chapter02.Corners

/-! Failure of three converses at rapidly varying phases. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Set Real
open scoped NNReal

def sharpRipple (x : ℝ) := |x| * √|x| * sin (1/x)

-- @96:42-44 DifferentiableWithoutLocalLipschitzBound
theorem exercise_2_3_24 : Differentiable ℝ sharpRipple ∧
    ∀ S ∈ 𝓝 (0:ℝ), ∀ K : ℝ≥0, ¬ LipschitzOnWith K sharpRipple S := by
  constructor
  · intro x
    by_cases h : x = 0
    · subst x
      have d : HasDerivAt sharpRipple 0 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have t : Tendsto (fun y => √|y|) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
          simpa using (approach 0).abs.sqrt
        refine damp (g := fun y => |y|/y*sin (1/y)) t (fun y => ?_) |>.congr' ?_
        · by_cases p : y = 0
          · simp [p]
          · simpa [abs_mul,abs_div,div_self (abs_ne_zero.mpr p)] using abs_sin_le_one (1/y)
        · filter_upwards [self_mem_nhdsWithin] with y (p : y ≠ 0)
          simp [slope_def_field,sharpRipple]; field_simp
      exact d.differentiableAt
    · have u := differentiableAt_abs h
      exact (u.mul (u.sqrt (abs_ne_zero.mpr h))).mul (example_2_3_3 h).differentiableAt
  · intro S hs K hk
    have t := tendsto_inv_atTop_nhdsGT_zero.comp (phase 0)
    have small := (t.mono_right nhdsWithin_le_nhds).sqrt
    rw [sqrt_zero] at small
    obtain ⟨n,hn,hu,hv⟩ := ((t.eventually (eventually_mem_nhdsWithin)).and
      (((t.mono_right nhdsWithin_le_nhds).eventually
        (show ∀ᶠ x in 𝓝 (0:ℝ), S ∈ 𝓝 x from eventually_eventually_nhds.mpr hs)).and
        (small.eventually (gt_mem_nhds (show 0 < ((K:ℝ)+1)⁻¹ by positivity))))).exists
    let x := ((0:ℝ)+n*(2*π))⁻¹
    change 0 < x at hn
    change √x < ((K:ℝ)+1)⁻¹ at hv
    have s : sin (1/x) = 0 := by simpa [x,one_div] using sin_add_nat_mul_two_pi 0 n
    have c : cos (1/x) = 1 := by simp [x,one_div,cos_add_nat_mul_two_pi]
    have u := example_2_3_2.2.2.1 x hn
    have d := ((u.fun_mul (u.sqrt (abs_ne_zero.mpr hn.ne'))).fun_mul (example_2_3_3 hn.ne')).deriv
    have bound : |deriv sharpRipple x| ≤ (K:ℝ) := by
      simpa only [Real.norm_eq_abs] using! norm_deriv_le_of_lipschitzOn hu hk
    have w : deriv sharpRipple x = -(√x/x) := by
      unfold sharpRipple
      rw [d,s,c,abs_of_pos hn]; field_simp; ring
    rw [w,abs_neg,abs_of_pos (div_pos (sqrt_pos.mpr hn) hn),div_le_iff₀ hn] at bound
    rw [← one_div,lt_div_iff₀ (by positivity)] at hv
    nlinarith [mul_lt_mul_of_pos_left hv (sqrt_pos.mpr hn),
      congrArg (fun t => (K:ℝ)*t) (sq_sqrt hn.le)]

theorem noCosRight : ¬ ∃ l, Tendsto (fun x : ℝ => cos (1/x)) (𝓝[>] 0) (𝓝 l) := by
  rintro ⟨l,h⟩
  have w (a : ℝ) : cos a = l := by
    have v := h.comp (tendsto_inv_atTop_nhdsGT_zero.comp (phase a))
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n =>
      by simp [Function.comp_def,one_div,cos_add_nat_mul_two_pi])) v
  have u := w 0
  have v := w π
  norm_num at u v
  linarith

-- @101:95-102:12 QuotientDespiteOscillatingDerivativeRatio
theorem example_2_4_5 :
    let f := fun x => x-x^2*sin (1/x)
    (∀ x ≠ 0, HasDerivAt f (1-2*x*sin (1/x)+cos (1/x)) x) ∧
    Tendsto (fun x => f x/sin x) (𝓝[≠] 0) (𝓝 1) ∧
    ¬ p052_l03 (fun x => deriv f x/cos x) (𝓝[≠] 0) := by
  intro f
  have d (x : ℝ) (h : x ≠ 0) : HasDerivAt f (1-2*x*sin (1/x)+cos (1/x)) x := by
    apply ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).fun_mul (example_2_3_3 h))).congr_deriv
    norm_num; field_simp; ring
  have c : Tendsto cos (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using (continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
  have p := (theorem_2_1_6.mp example_2_1_6.1).2
  have eq : (fun x => deriv f x/cos x*cos x) =ᶠ[𝓝[>] 0]
      fun x => 1-2*x*sin (1/x)+cos (1/x) := by
    filter_upwards [self_mem_nhdsWithin,c.eventually (lt_mem_nhds zero_lt_one)]
      with x (q : 0 < x) r
    rw [div_mul_cancel₀ _ r.ne',(d x q.ne').deriv]
  have b : ∀ᶠ x in 𝓝[>] (0:ℝ), -2 ≤ deriv f x/cos x*cos x ∧ deriv f x/cos x*cos x ≤ 4 := by
    filter_upwards [eq,p.eventually (Ioo_mem_nhds
      (by norm_num : (-1:ℝ) < 0) zero_lt_one)] with x hx ⟨l,r⟩
    rw [hx]; constructor <;> linarith [neg_one_le_cos (1/x),cos_le_one (1/x)]
  refine ⟨d,?_,?_⟩
  · have t := (example_2_1_6.1.const_sub 1).div example_2_4_1 one_ne_zero
    norm_num at t
    refine t.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    unfold f; rw [Pi.div_apply,div_div_eq_mul_div,one_div]; congr 1; ring
  · rintro (⟨l,h⟩|h|h)
    · refine noCosRight ⟨_,((((theorem_2_1_6.mp h).2.mul c).congr' eq).sub
        ((p.const_mul 2).const_sub 1)).congr' (Eventually.of_forall fun x => ?_)⟩
      ring
    · obtain ⟨x,hx,_,q⟩ := ((((theorem_2_1_6.mp h).2.atTop_mul_pos zero_lt_one c).eventually
        (eventually_gt_atTop 4)).and b).exists
      exact hx.not_ge q
    · obtain ⟨x,hx,q,_⟩ := ((((theorem_2_1_6.mp h).2.atBot_mul_pos zero_lt_one c).eventually
        (eventually_lt_atBot (-2))).and b).exists
      exact hx.not_ge q

def softRipple (x : ℝ) := x^3*sin (1/x)

-- @116:53-61 SecondOrderContactWithoutSecondDerivative
theorem exercise_2_5_3_b :
    ContinuousAt softRipple 0 ∧ ContinuousAt (deriv softRipple) 0 ∧
    Tendsto (fun x => softRipple x/x^2) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ DifferentiableAt ℝ (deriv softRipple) 0 := by
  have t : Tendsto (fun x => softRipple x/x^2) (𝓝[≠] 0) (𝓝 0) := by
    refine example_2_1_6.1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
    unfold softRipple; field_simp
  have d : HasDerivAt softRipple 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have k := t.mul (approach 0)
    rw [mul_zero] at k
    refine k.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
    simp [slope_def_field,softRipple]; field_simp
  have u (x : ℝ) (h : x ≠ 0) : deriv softRipple x = 3*x^2*sin (1/x)-x*cos (1/x) := by
    unfold softRipple; rw [((hasDerivAt_pow 3 x).fun_mul (example_2_3_3 h)).deriv]
    norm_num; field_simp; ring
  refine ⟨d.continuousAt,continuousAt_iff_punctured_nhds.mpr ?_,t,fun h => ?_⟩
  · rw [d.deriv]
    have w := ((example_2_1_6.1.mul (approach 0)).const_mul 3).sub
      (damp (g := fun x => cos (1/x)) (approach 0) (fun _ => abs_cos_le_one _))
    norm_num at w
    refine w.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    rw [u x hx]; ring
  · have q := (theorem_2_1_6.mp (hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt)).2
    refine noCosRight ⟨_,(((theorem_2_1_6.mp example_2_1_6.1).2.const_mul 3).sub q).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [slope_def_field,d.deriv,u x hx.ne']; simp only [sub_zero]; field_simp; ring

abbrev DifferentiableWithoutLocalLipschitzBound := @exercise_2_3_24
abbrev QuotientDespiteOscillatingDerivativeRatio := @example_2_4_5
abbrev SecondOrderContactWithoutSecondDerivative := @exercise_2_5_3_b

end
end Trench.IntroductionToRealAnalysis.Chapter02
