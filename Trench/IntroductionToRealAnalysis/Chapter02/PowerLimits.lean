import Trench.IntroductionToRealAnalysis.Chapter02.Logarithms

/-! §2.4. Moving bases, powers and singular trigonometric factors. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Set Real
variable {a b : ℝ} {L : Filter ℝ} {f g d e : ℝ → ℝ}

theorem trigNear :
    Tendsto sin (𝓝[≠] (π/2)) (𝓝 1) ∧ Tendsto cos (𝓝[≠] (π/2)) (𝓝 0) ∧
    ∀ᶠ x in 𝓝[≠] (π/2), 0 < sin x ∧ cos x ≠ 0 := by
  have s := continuousAt_iff_punctured_nhds.mp (continuous_sin.continuousAt (x := π/2))
  have c := hasDerivAt_cos (π/2)
  rw [sin_pi_div_two] at s c
  have n := (exercise_2_3_8_a le_rfl (hasDerivAt_iff_tendsto_slope.mp c)
    (hasDerivAt_iff_tendsto_slope.mp c) cos_pi_div_two cos_pi_div_two (by norm_num)).2
  exact ⟨s,by simpa using! continuousAt_iff_punctured_nhds.mp c.continuousAt,
    (s.eventually (lt_mem_nhds zero_lt_one)).and n⟩

-- @105:84-86 TangentWithVanishingCosineExponent
theorem exercise_2_4_18 : Tendsto (fun x => |tan x| ^ cos x) (𝓝[≠] (π/2)) (𝓝 1) := by
  obtain ⟨s,c,n⟩ := trigNear
  have k := (((continuousAt_log one_ne_zero).tendsto.comp s).mul c).sub
    ((continuous_mul_log.tendsto 0).comp c)
  simp only [mul_zero,zero_mul,sub_zero] at k
  rw [← exp_zero]
  refine p104_l03 (n.mono fun x h => abs_pos.mpr (by
    rw [tan_eq_sin_div_cos]; exact div_ne_zero h.1.ne' h.2)) ?_ (continuous_exp.tendsto 0)
  refine k.congr' ?_
  filter_upwards [n] with x hx
  simp only [Function.comp_def,log_abs,tan_eq_sin_div_cos,log_div hx.1.ne' hx.2]
  ring

-- @105:96-103 DoublePoleCancellation
theorem exercise_2_4_22 :
    Tendsto (fun x => x/(1-cos x)-2/x) (𝓝[≠] 0) (𝓝 0) := by
  have k : Tendsto (fun x => (x^2-2*(1-cos x))/x^3) (𝓝[≠] 0) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => 2*x-2*sin x)
      (g' := fun x => 3*x^2) ?_ ?_ ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => by
        simpa using! (hasDerivAt_pow 2 x).sub (((hasDerivAt_cos x).const_sub 1).const_mul 2)
    · exact Eventually.of_forall fun x => by simpa using! hasDerivAt_pow 3 x
    · filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)
    · simpa using! ((approach 0).pow 2).sub
        ((((continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds).const_sub 1).const_mul 2)
    · simpa using! (approach 0).pow 3
    · have v := sineSecond.const_mul (-2/3)
      rw [mul_zero] at v
      refine v.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (h : x ≠ 0)
      field_simp; ring
  have u := k.div cosineSecond (by norm_num)
  rw [zero_div] at u
  refine u.congr' ?_
  filter_upwards [self_mem_nhdsWithin,cosineSecond.eventually (lt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with x (h : x ≠ 0) hx
  have q : 1-cos x ≠ 0 := (div_ne_zero_iff.mp hx.ne').1
  simp only [Pi.div_apply]
  field_simp

-- @105:112-118 HyperbolicBaseAtInfinity
theorem exercise_2_4_25 :
    Tendsto (fun x : ℝ => ((x+1)/(x-1)) ^ √(x^2-1)) atTop (𝓝 (exp 2)) := by
  have t : Tendsto (fun x : ℝ => x-1) atTop atTop := by
    exact tendsto_atTop.mpr fun r => (eventually_ge_atTop (r+1)).mono fun _ h => by linarith
  have u := (tendsto_mul_log_one_add_div_atTop 2).comp t
  have v := (((tendsto_inv_atTop_zero.comp t).const_mul 2).const_add 1).sqrt
  norm_num at v
  have k := u.mul v
  rw [mul_one] at k
  refine p104_l03 ?_ (k.congr' ?_) (continuous_exp.tendsto 2)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_pos (by linarith) (by linarith)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have p := sub_pos.mpr hx
    have eq : (x-1)*√(1+2*(x-1)⁻¹) = √(x^2-1) := by
      nth_rw 1 [← sqrt_sq p.le]
      rw [← sqrt_mul (sq_nonneg _)]
      congr 1; field_simp; ring
    simp only [Function.comp_def,show 1+2/(x-1) = (x+1)/(x-1) by field_simp; ring]
    rw [← eq]; ring

-- @105:119-125 HyperbolicBaseNearOne
theorem exercise_2_4_26 :
    Tendsto (fun x : ℝ => ((x+1)/(x-1)) ^ √(x^2-1)) (𝓝[>] 1) (𝓝 1) := by
  have t := (theorem_2_1_6.mp (approach 1)).2
  have v : Tendsto (fun x : ℝ => √(x-1)) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using! (t.sub_const 1).sqrt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (h : 1 < x) using sqrt_pos.mpr (sub_pos.mpr h)
  have u := v.mono_right nhdsWithin_le_nhds
  have k := (((continuousAt_log (by norm_num : (1:ℝ)+1 ≠ 0)).tendsto.comp
    (t.add_const 1)).mul u).sub ((example_2_4_6.comp v).const_mul 2)
  have w := k.mul (t.add_const 1).sqrt
  simp only [mul_zero,sub_zero,zero_mul] at w
  conv_rhs => rw [← exp_zero]
  refine p104_l03 ?_ (w.congr' ?_) (continuous_exp.tendsto 0)
  · filter_upwards [self_mem_nhdsWithin] with x (h : 1 < x)
    exact div_pos (by linarith) (sub_pos.mpr h)
  · filter_upwards [self_mem_nhdsWithin] with x (h : 1 < x)
    have p := sub_pos.mpr h
    simp only [Function.comp_def,log_div (by linarith : x+1 ≠ 0) p.ne',
      show x^2-1 = (x-1)*(x+1) by ring,sqrt_mul p.le,log_sqrt p.le]
    ring

-- @106:16-18 TangentPoleFromTheLeft
theorem exercise_2_4_34 :
    Tendsto (fun x => exp (tan x)*cos x) (𝓝[<] (3*π/2)) atBot := by
  have t : Tendsto (fun x : ℝ => x-π) (𝓝[<] (3*π/2)) (𝓝[<] (π/2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · convert ((theorem_2_1_6.mp (approach (3*π/2))).1.sub_const π) using 2; ring
    · filter_upwards [self_mem_nhdsWithin] with x (h : x < 3*π/2)
      show x-π < π/2; linarith
  have s := (theorem_2_1_6.mp trigNear.1).1
  have k := ((tendsto_exp_div_pow_atTop 1).comp tendsto_tan_pi_div_two).atTop_mul_neg
    (by norm_num : (-1:ℝ) < 0) s.neg
  have u : Tendsto (fun x => exp (tan x)*(-cos x)) (𝓝[<] (π/2)) atBot := by
    refine k.congr' ?_
    filter_upwards [s.eventually (lt_mem_nhds zero_lt_one),
      tendsto_cos_pi_div_two self_mem_nhdsWithin] with x hx (p : 0 < cos x)
    change exp (tan x)/tan x^1 * (-sin x) = exp (tan x)*(-cos x)
    rw [tan_eq_sin_div_cos]; field_simp
  simpa [Function.comp_def,tan_sub_pi,cos_sub_pi] using u.comp t

-- @106:22-26 SelfPowerOutgrowsLogProduct
theorem exercise_2_4_36 : Tendsto (fun x : ℝ => x^x/(x*log x)) atTop atTop := by
  have w : Tendsto (fun x => x*log x) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop
  refine ((tendsto_exp_div_pow_atTop 1).comp w).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp [rpow_def_of_pos hx,mul_comm]

-- @106:27-29 SineWithPoleExponent
theorem exercise_2_4_37 :
    Tendsto (fun x => sin x ^ tan x) (𝓝[≠] (π/2)) (𝓝 1) := by
  obtain ⟨s,c,n⟩ := trigNear
  have q := (continuousAt_log one_ne_zero).tendsto.comp s
  rw [log_one] at q
  have r : Tendsto (fun x => log (sin x)/cos x) (𝓝[≠] (π/2)) (𝓝 0) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => cos x/sin x)
      (g' := fun x => -sin x) (n.mono fun x hx => (hasDerivAt_sin x).log hx.1.ne')
      (Eventually.of_forall hasDerivAt_cos) (n.mono fun x hx => neg_ne_zero.mpr hx.1.ne') q c ?_
    simpa using! (c.div s one_ne_zero).div s.neg (by simp)
  rw [← exp_zero]
  refine p104_l03 (n.mono fun _ h => h.1) ?_ (continuous_exp.tendsto 0)
  simpa [tan_eq_sin_div_cos,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using r.mul s

-- @106:81-100 IteratedPositiveGrowth
theorem exercise_2_4_43 (df : ∀ x > 0, HasDerivAt f (d x) x) (p : ∀ x > 0, 0 < f x)
    (r : Tendsto (fun x => d x/f x) atTop atTop ∨
      ∃ c > 0, Tendsto (fun x => d x/f x) atTop (𝓝 c))
    (a : ℝ) (ha : 0 < a) (n : ℕ) :
    Tendsto (fun x => (f^[n+1] x)^a / f^[n] x) atTop atTop := by
  have logd : ∀ᶠ x in atTop, HasDerivAt (fun t => log (f t)) (d x/f x) x :=
    (eventually_gt_atTop 0).mono fun x hx => (df x hx).log (p x hx).ne'
  have positive : ∃ c > 0, ∀ᶠ x in atTop, c < log (f x)/x := by
    rcases r with h|⟨c,hc,h⟩
    · have t := theorem_2_4_1 (L := atTop) (T := atTop) (.inl rfl) logd
        (Eventually.of_forall hasDerivAt_id') (Eventually.of_forall fun _ => one_ne_zero)
        (.inr (.inl tendsto_id)) (.inl rfl) (by simpa using! h)
      exact ⟨1,one_pos,t.eventually (eventually_gt_atTop 1)⟩
    · have t := theorem_2_4_1 (L := atTop) (T := 𝓝 c) (.inl rfl) logd
        (Eventually.of_forall hasDerivAt_id') (Eventually.of_forall fun _ => one_ne_zero)
        (.inr (.inl tendsto_id)) (.inr (.inr ⟨c,rfl⟩)) (by simpa using! h)
      exact ⟨c/2,half_pos hc,t.eventually (lt_mem_nhds (half_lt_self hc))⟩
  obtain ⟨c,hc,u⟩ := positive
  have w : Tendsto (fun x => log (f x)) atTop atTop := by
    apply tendsto_atTop_mono' _ _ ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id)
    filter_upwards [u,eventually_gt_atTop (0:ℝ)] with x h hx using ((lt_div_iff₀ hx).mp h).le
  have ft : Tendsto f atTop atTop := (tendsto_exp_atTop.comp w).congr'
    ((eventually_gt_atTop 0).mono fun _ hx => exp_log (p _ hx))
  have iter (m : ℕ) : Tendsto (f^[m]) atTop atTop := by
    induction m with
    | zero => exact tendsto_id
    | succ m ih => rw [Function.iterate_succ']; exact ft.comp ih
  have one : Tendsto (fun x => f x ^ a / x) atTop atTop := by
    have z := ((tendsto_exp_div_pow_atTop 1).comp
      ((tendsto_const_mul_atTop_of_pos (mul_pos hc ha)).mpr tendsto_id)).atTop_mul_pos
        (mul_pos hc ha) tendsto_const_nhds
    apply tendsto_atTop_mono' _ _ z
    filter_upwards [u,eventually_gt_atTop (0:ℝ)] with x h hx
    simp only [Function.comp_def,id_eq,pow_one,rpow_def_of_pos (p x hx)]
    rw [show exp (c*a*x)/(c*a*x)*(c*a) = exp (c*a*x)/x by field_simp]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by
      nlinarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ hx).mp h) ha])) hx.le
  simpa only [Function.comp_def,Function.iterate_succ_apply'] using one.comp (iter n)

-- @107:10-13 VariableBaseAtOne
theorem exercise_2_4_44_b (t : Tendsto f (𝓝[≠] a) (𝓝 1))
    (h : ∀ᶠ x in 𝓝[≠] a, HasDerivAt f (d x) x ∧ d x ≠ 0) :
    Tendsto (fun x => |f x| ^ (1/(f x-1))) (𝓝[≠] a) (𝓝 (exp 1)) := by
  have n := t.eventually (lt_mem_nhds zero_lt_one)
  have u := (continuousAt_log one_ne_zero).tendsto.comp t
  rw [log_one] at u
  have r : Tendsto (fun x => log (f x)/(f x-1)) (𝓝[≠] a) (𝓝 1) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun x => d x/f x) (g' := d)
      ((h.and n).mono fun _ k => k.1.1.log k.2.ne')
      (h.mono fun _ k => k.1.sub_const 1) (h.mono fun _ k => k.2) u
      (by simpa using! t.sub_const 1) ?_
    have w := t.inv₀ one_ne_zero
    rw [inv_one] at w
    refine w.congr' ?_
    filter_upwards [h,n] with x hx p
    field_simp [hx.2]
  refine p104_l03 (n.mono fun _ p => abs_pos.mpr p.ne') ?_ (continuous_exp.tendsto 1)
  simpa only [log_abs,one_div,div_eq_mul_inv,one_mul] using! r

-- @107:17-29 LogarithmicRatioForBothCases
theorem exercise_2_4_45 [L.NeBot] (side : Side L)
    (df : ∀ᶠ x in L, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in L, HasDerivAt g (e x) x) (de : ∀ᶠ x in L, e x ≠ 0)
    (t : Tendsto (fun x => d x/e x) L (𝓝 b)) :
    (p100_l08 f g L → Tendsto (fun x => (1+f x)^(1/g x)) L (𝓝 (exp b))) ∧
    (Tendsto f L atTop → EscapeToEnd g L →
      Tendsto (fun x => (1+f x)^(1/g x)) L (𝓝 1)) := by
  have aux {c : ℝ} (n : ∀ᶠ x in L, 0 < 1+f x)
      (form : p100_l08 (fun x => log (1+f x)) g L ∨ EscapeToEnd g L)
      (v : Tendsto (fun x => (1+f x)⁻¹) L (𝓝 c)) :
      Tendsto (fun x => (1+f x)^(1/g x)) L (𝓝 (exp (b*c))) := by
    have w := theorem_2_4_1 (d := fun x => d x/(1+f x)) side
      ((df.and n).mono fun _ hx => (hx.1.const_add 1).log hx.2.ne') dg de form
      (.inr (.inr ⟨b*c,rfl⟩)) ((t.mul v).congr'
        (Eventually.of_forall fun x => by simp only [div_eq_mul_inv]; ring))
    refine p104_l03 n ?_ (continuous_exp.tendsto _)
    simpa only [one_div,div_eq_mul_inv,one_mul] using! w
  constructor
  · rintro ⟨u,v⟩
    have s := u.const_add 1
    rw [add_zero] at s
    simpa using! aux (s.eventually (lt_mem_nhds zero_lt_one))
      (.inl ⟨by simpa using! (continuousAt_log one_ne_zero).tendsto.comp s,v⟩) (s.inv₀ one_ne_zero)
  · intro u v
    have s : Tendsto (fun x => 1+f x) L atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) u
    simpa using! aux (s.eventually (eventually_gt_atTop 0)) (.inr v) (tendsto_inv_atTop_zero.comp s)

-- @107:30-33 SignsDoNotRemoveIndeterminacy
theorem exercise_2_4_46 (a : ℝ) :
    Tendsto (fun x : ℝ => a/x) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => a/x*x) atTop (𝓝 a) ∧
    Tendsto (fun x : ℝ => a/x*(-x)) atTop (𝓝 (-a)) ∧
    Tendsto (fun x : ℝ => (x+a)-x) atTop (𝓝 a) ∧
    Tendsto (fun x : ℝ => -(x+a)+x) atTop (𝓝 (-a)) ∧
    (0 < a → Tendsto (fun x : ℝ => a*x) atTop atTop ∧
      Tendsto (fun x : ℝ => a*x/x) atTop (𝓝 a) ∧
      Tendsto (fun x : ℝ => -(a*x)/x) atTop (𝓝 (-a))) ∧
    Tendsto (fun x : ℝ => exp (a/x)) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => exp (a/x)^x) atTop (𝓝 (exp a)) ∧
    Tendsto (fun x : ℝ => exp (a/x)^(-x)) atTop (𝓝 (exp (-a))) := by
  have u := (tendsto_const_nhds (x := a)).div_atTop (tendsto_id (α := ℝ))
  have v : Tendsto (fun x : ℝ => a/x*x) atTop (𝓝 a) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono
      fun _ hx => (div_mul_cancel₀ a hx.ne').symm)
  refine ⟨u,v,by simpa using! v.neg,by simp,by simp [neg_add],fun h => ?_,
    by simpa using! (continuous_exp.tendsto 0).comp u,?_,?_⟩
  · exact ⟨(tendsto_const_mul_atTop_of_pos h).mpr tendsto_id,
      by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using v,
      by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using v.neg⟩
  · exact p104_l03 (Eventually.of_forall fun _ => exp_pos _)
      (by simpa using! v) (continuous_exp.tendsto a)
  · exact p104_l03 (Eventually.of_forall fun _ => exp_pos _)
      (by simpa using! v.neg) (continuous_exp.tendsto (-a))

abbrev TangentWithVanishingCosineExponent := @exercise_2_4_18
abbrev DoublePoleCancellation := @exercise_2_4_22
abbrev HyperbolicBaseAtInfinity := @exercise_2_4_25
abbrev HyperbolicBaseNearOne := @exercise_2_4_26
abbrev TangentPoleFromTheLeft := @exercise_2_4_34
abbrev SelfPowerOutgrowsLogProduct := @exercise_2_4_36
abbrev SineWithPoleExponent := @exercise_2_4_37
abbrev IteratedPositiveGrowth := @exercise_2_4_43
abbrev VariableBaseAtOne := @exercise_2_4_44_b
abbrev LogarithmicRatioForBothCases := @exercise_2_4_45
abbrev SignsDoNotRemoveIndeterminacy := @exercise_2_4_46

end
end Trench.IntroductionToRealAnalysis.Chapter02
