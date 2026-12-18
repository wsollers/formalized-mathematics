import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Semicircle

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter02 Chapter03 Chapter04
open Real (π)
open scoped Topology Interval
variable {r : ℝ} {S : Finset ℂ} {f : ℂ → ℂ}

private lemma halfChain (h : 1 < r) :
    ∃ A : List (ℤ × Track univ), Cycle A ∧
      (∀ z ∈ trace A, z.im = 0 ∨ ‖z‖ = r) ∧
      ∀ f, ContinuousOn f (trace A) → Along A f = UpperSemicircleIntegral r f := by
  let d := fun t : ℝ => Edge (-r) r (t+1)
  have D (t : ℝ) : HasDerivAt d ((r:ℂ)- -r) t := by
    simpa only [d,Function.comp_def,one_smul] using
      (edgeD (-r) r (t+1)).scomp t ((hasDerivAt_id' t).add_const 1)
  have n : (r:ℂ)- -r ≠ 0 := by
    intro t
    have m := congrArg re t
    simp at m
    linarith
  have P : RegularPath d (-1) 0 := .arc (by norm_num) (fun _ => (r:ℂ)- -r)
    (by unfold d Edge definition_3_1_12; fun_prop) continuousOn_const (fun t _ => D t)
    (fun _ _ _ => n)
  have q := Pieces.sub (p056_l47 0 (zero_lt_one.trans h)).1.1.1 le_rfl Real.pi_pos
    (by linarith [Real.pi_pos])
  have j := exercise_3_1_11 P q (by simp [d,Edge,definition_3_1_12,circleMap])
  let T : Track univ := ⟨-1,π,splice d (circleMap 0 r) 0,j.1,mapsTo_univ _ _⟩
  let A : List (ℤ × Track univ) := [(1,T)]
  have b : T.closed := by
    simp [Track.closed,T,splice,Real.pi_pos.not_ge,d,Edge,definition_3_1_12,circleMap,exp_pi_mul_I]
  have e : trace A = splice d (circleMap 0 r) 0 '' Icc (-1) π := by
    simp [trace,A,Track.trace,T]
  refine ⟨A,⟨A,fun _ _ => rfl,by simp [A,b]⟩,?_,?_⟩
  · rw [e]
    rintro _ ⟨t,_,rfl⟩
    by_cases l : t ≤ 0
    · left; rw [splice,if_pos l]; exact diameterReal r (t+1)
    right; rw [splice,if_neg l,norm_circleMap_zero,abs_of_pos (zero_lt_one.trans h)]
  intro F c
  rw [e] at c
  have E : Line d (-1) 0 F = side (-r) r F := by
    have y := intervalIntegral.integral_comp_add_right
      (fun t => F (Edge (-r) r t)*((r:ℂ)- -r)) (a := -1) (b := 0) 1
    rw [neg_add_cancel,zero_add] at y
    simpa only [side,Line,definition_3_1_3,(D _).deriv,d,(edgeD _ _ _).deriv] using y
  simpa [A,T,Along,p058_l90,Track.run,UpperSemicircleIntegral,p134_l09,E] using j.2 F c

private lemma halfResidues (h : 1 < r) (t : ∀ z ∈ S, z.im ≠ 0)
    (b : ∀ z ∈ S, ‖z‖ < r) (d : Holomorphic f (univ \ ↑S)) :
    τ⁻¹ * UpperSemicircleIntegral r f = ∑ z ∈ S, if 0 < z.im then Res f z else 0 := by
  obtain ⟨A,c,e,k⟩ := halfChain h
  have J (z : ℂ) (u : ‖z‖ < r) (v : z.im ≠ 0) : z ∉ trace A :=
    fun hz => (e z hz).elim v u.ne
  have T : trace A ⊆ univ \ ↑S := fun z hz => ⟨trivial,fun i => J z (b z i) (t z i) hz⟩
  have X := theorem_5_3_2 S isOpen_univ (subset_univ _) (subset_univ _) c
    (fun _ w => (w trivial).elim) T d
  rw [k f ((proposition_2_1_3 d).mono T)] at X
  rw [X]
  apply Finset.sum_congr rfl
  intro z hz
  have i : z ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (b _ hz)
  rcases lt_or_gt_of_ne (t _ hz) with l|l
  · let B := ball (0:ℂ) r ∩ {w : ℂ | w.im < 0}
    have a : IsPreconnected B := ((convex_ball _ _).inter
      (convex_halfSpace_lt imCLM.toLinearMap.isLinear 0)).isPreconnected
    have v : B ⊆ (trace A)ᶜ := fun w hw => J w (mem_ball_zero_iff.mp hw.1) (ne_of_lt hw.2)
    have m : -I ∈ B := ⟨mem_ball_zero_iff.mpr (by simpa using h),by simp⟩
    rw [if_neg l.not_gt,indexConstant c a v ⟨i,l⟩ m,Winding,definition_4_1_1,
      k _ (poleContinuous (v m)),(exercise_5_3_3 h).2,zero_mul]
  let B := ball (0:ℂ) r ∩ {w : ℂ | 0 < w.im}
  have a : IsPreconnected B := ((convex_ball _ _).inter
    (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0)).isPreconnected
  have v : B ⊆ (trace A)ᶜ := fun w hw => J w (mem_ball_zero_iff.mp hw.1) (ne_of_gt hw.2)
  have m : I ∈ B := ⟨mem_ball_zero_iff.mpr (by simpa using h),by simp⟩
  rw [if_pos l,indexConstant c a v ⟨i,l⟩ m,Winding,definition_4_1_1,
    k _ (poleContinuous (v m)),(exercise_5_3_3 h).1,one_mul]

lemma upperLimit (t : ∀ z ∈ S, z.im ≠ 0) (d : Holomorphic f (univ \ ↑S))
    (C : ℝ) (b : ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖f z‖ ≤ C/R^2) :
    Tendsto (fun r : ℝ => side (-r) r f) atTop
      (𝓝 (τ * ∑ z ∈ S, if 0 < z.im then Res f z else 0)) := by
  let G := fun r => Line (circleMap 0 r) 0 π f
  have L : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun r : ℝ => C*π/r) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [b,eventually_gt_atTop 0] with R h p
    rw [show C*π/R = (C/R^2*R)*|π-0| by rw [sub_zero,abs_of_pos Real.pi_pos]; field_simp]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le Real.pi_pos.le]
    intro x hx
    rw [norm_mul,deriv_circleMap,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos p]
    exact mul_le_mul_of_nonneg_right (h _ (by rw [norm_circleMap_zero,abs_of_pos p])
      (by rw [circleMap_zero_im]; exact mul_nonneg p.le
        (Real.sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hx)))) p.le
  have B : ∀ᶠ R : ℝ in atTop, ∀ z ∈ S, ‖z‖ < R :=
    (eventually_all_finset _).mpr fun z _ => eventually_gt_atTop _
  have U := tendsto_const_nhds (f := (atTop : Filter ℝ))
    (x := τ * ∑ z ∈ S, if 0 < z.im then Res f z else 0)
  have H := U.sub L
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [B,eventually_gt_atTop 1] with R h p
  rw [← halfResidues p t h d,mul_inv_cancel_left₀ tau_ne]
  exact add_sub_cancel_right _ _

lemma realDiameter (r : ℝ) (f : ℂ → ℂ) : side (-r) r f = ∫ x in -r..r, f x := by
  have q := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun x : ℝ => f x) (2*r) (-r)
  rw [mul_zero,zero_add,mul_one,show 2*r + -r = r by ring] at q
  rw [← q,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro x _
  rw [(edgeD _ _ _).deriv,real_smul,
    show Edge (-r) r x = ((2*r*x + -r : ℝ):ℂ) by unfold Edge definition_3_1_12; push_cast; ring]
  push_cast
  ring

theorem exercise_5_3_5_a :
    Tendsto (fun q : ℝ × ℝ => ∫ x in q.1..q.2, 1/(x^2+1)^2)
      (atBot ×ˢ atTop) (𝓝 (π/2)) := by
  classical
  let F := fun z : ℂ => 1/(z^2+1)^2
  let S : Finset ℂ := {I,-I}
  have fac (z : ℂ) : z^2+1 = (z-I)*(z+I) := by linear_combination I_sq
  have t : ∀ z ∈ S, z.im ≠ 0 := by simp [S]
  have D : Holomorphic F (univ \ ↑S) := by
    intro z hz
    have l : z ≠ I ∧ z ≠ -I := by simpa [S] using hz.2
    have n : z^2+1 ≠ 0 := by
      rw [fac]
      exact mul_ne_zero (sub_ne_zero.mpr l.1) (by simpa using sub_ne_zero.mpr l.2)
    exact (differentiableAt_const _).div (((differentiableAt_fun_id.pow 2).add_const _).pow 2)
      (pow_ne_zero _ n)
  have d : Isolated F I := by
    filter_upwards [offFinite S.finite_toSet I] with z hz using D z ⟨trivial,hz⟩
  let G := fun z : ℂ => ((z+I)^2)⁻¹
  have N : (I+I)^2 = -4 := by linear_combination 4*I_sq
  have n : (I+I)^2 ≠ 0 := by rw [N]; norm_num
  have A : AnalyticAt ℂ G I := ((analyticAt_id.add analyticAt_const).pow 2).inv n
  have E : clearPower F I (1+1) =ᶠ[𝓝[≠] I] G := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [clearPower,F,fac,mul_pow,one_div,mul_inv_rev,mul_left_comm,
      mul_inv_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr (show z ≠ I from hz))),mul_one]
    rfl
  have R : Res F I = -I/4 := by
    have J : deriv G I = -((2:ℂ)*(I+I))/((I+I)^2)^2 := by
      simpa [G] using ((((hasDerivAt_id' I).add_const I).pow 2).inv n).deriv
    rw [shiftedRes d A E,taylor,iteratedDeriv_one,J,N]
    norm_num
    <;> ring
  have H : ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖F z‖ ≤ 1/R^2 := by
    filter_upwards [eventually_gt_atTop 2] with R h
    intro z hz _
    have v := norm_sub_norm_le (z^2) (-1)
    rw [norm_pow,hz,norm_neg,norm_one,sub_neg_eq_add] at v
    rw [F,norm_div,norm_one,norm_pow]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by linarith : 0 ≤ R) (by nlinarith : R ≤ ‖z^2+1‖) 2)
  have L := upperLimit t D 1 H
  have i : I ≠ -I := by intro j; have := congrArg im j; norm_num at this
  have M : τ * (∑ z ∈ S, if 0 < z.im then Res F z else 0) = ((π/2:ℝ):ℂ) := by
    simp [S,i,R,τ]
    <;> linear_combination -((π:ℂ)/2)*I_sq
  rw [M] at L
  apply evenTails (continuous_const.div ((continuous_id'.pow 2).add continuous_const |>.pow 2)
    (fun x => by positivity)) (by intro x; simp)
  apply (continuous_re.continuousAt.tendsto.comp L).congr'
  filter_upwards with r
  have e (x : ℝ) : F x = ((1/(x^2+1)^2:ℝ):ℂ) := by simp [F]
  rw [Function.comp_apply,realDiameter]
  simp_rw [e,intervalIntegral.integral_ofReal,ofReal_re]
abbrev SquaredCauchyIntegral := exercise_5_3_5_a

private lemma upperQuartic (a : ℂ) (h : a^4 = -1) :
    Res (fun z : ℂ => exp (I*(3*z))/(z^4+1)) a = exp (I*(3*a))/(4*a^3) := by
  let g := fun z : ℂ => z^4+1
  have u : a ≠ 0 := by rintro rfl; norm_num at h
  have v : deriv g a = 4*a^3 := by simpa [g] using ((hasDerivAt_pow 4 a).add_const 1).deriv
  have j : AnalyticAt ℂ g a := (analyticAt_id.pow 4).add analyticAt_const
  have b : SimpleZero g a := ⟨one_pos,j,by simpa using
    j.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [g,h])
      (by rw [v]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ u))⟩
  exact (proposition_5_3_5 (f := fun z => exp (I*(3*z)))
    (analyticAt_const.mul (analyticAt_const.mul analyticAt_id)).cexp b).trans (by rw [v])

theorem exercise_5_3_5_b :
    let a := (1+I)/(Real.sqrt 2:ℂ)
    let b := (-1+I)/(Real.sqrt 2:ℂ)
    Tendsto (fun q : ℝ × ℝ => ∫ x in q.1..q.2, Real.cos (3*x)/(x^4+1))
      (atBot ×ˢ atTop) (𝓝 (τ * (exp (I*(3*a))/(4*a^3) + exp (I*(3*b))/(4*b^3))).re) := by
  classical
  intro a b
  have e : (Real.sqrt 2:ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have A : a^2 = I := by
    unfold a
    rw [div_pow,e]
    linear_combination I_sq/2
  have B : b^2 = -I := by
    unfold b
    rw [div_pow,e]
    linear_combination I_sq/2
  have P {w : ℂ} (l : w^2 = I ∨ w^2 = -I) : w^4 = -1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    rcases l with v|v <;> simp [v,I_sq]
  have ha : 0 < a.im := by simp only [a,div_ofReal_im,add_im,one_im,I_im]; positivity
  have hb : 0 < b.im := by simp only [b,div_ofReal_im,add_im,neg_im,one_im,I_im]; norm_num <;> positivity
  have n : a ≠ b := by
    intro j
    rw [j,B] at A
    have := congrArg im A
    norm_num at this
  let S : Finset ℂ := {a,b,-a,-b}
  have T : ∀ z ∈ S, z.im ≠ 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    rintro z (rfl|rfl|rfl|rfl) <;> simp [ha.ne',hb.ne']
  let F := fun z : ℂ => exp (I*(3*z))/(z^4+1)
  have D : Holomorphic F (univ \ ↑S) := by
    intro z hz
    have h : z^4+1 ≠ 0 := by
      rw [show z^4+1 = (z^2-a^2)*(z^2-b^2) by rw [A,B]; linear_combination I_sq,
        sq_sub_sq,sq_sub_sq]
      have l : z ≠ a ∧ z ≠ b ∧ z ≠ -a ∧ z ≠ -b := by simpa [S] using hz.2
      simp [sub_eq_zero,add_eq_zero_iff_eq_neg,l.1,l.2.1,l.2.2.1,l.2.2.2]
    exact ((differentiableAt_const _).mul ((differentiableAt_const _).mul
      differentiableAt_fun_id)).cexp.div ((differentiableAt_fun_id.pow 4).add_const _) h
  have G : ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖F z‖ ≤ 1/R^2 := by
    filter_upwards [eventually_gt_atTop 2] with R h
    intro z hz v
    have m := norm_sub_norm_le (z^4) (-1)
    rw [norm_pow,hz,norm_neg,norm_one,sub_neg_eq_add] at m
    unfold F
    rw [norm_div,norm_exp]
    refine div_le_div₀ zero_le_one ?_ (by positivity : 0 < R^2) ?_
    · rw [Real.exp_le_one_iff]
      simp [mul_re,mul_im]
      <;> linarith
    nlinarith [sq_nonneg (R^2-1),sq_nonneg (R-2)]
  have L := upperLimit T D 1 G
  have E : (∑ z ∈ S, if 0 < z.im then Res F z else 0) =
      exp (I*(3*a))/(4*a^3) + exp (I*(3*b))/(4*b^3) := by
    have q : a ≠ -a := fun j => by have u := congrArg im j; rw [neg_im] at u; linarith
    have i : a ≠ -b := fun j => by have u := congrArg im j; rw [neg_im] at u; linarith
    have j : b ≠ -a := fun j => by have u := congrArg im j; rw [neg_im] at u; linarith
    have k : b ≠ -b := fun j => by have u := congrArg im j; rw [neg_im] at u; linarith
    simp [S,F,n,q,i,j,k,ha,hb,ha.not_gt,hb.not_gt,upperQuartic a (P (.inl A)),
      upperQuartic b (P (.inr B))]
  rw [E] at L
  have K : Continuous (fun x : ℝ => F x) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (D x ⟨trivial,fun l => T x l (ofReal_im _)⟩).continuousAt.comp continuous_ofReal.continuousAt
  apply evenTails (continuous_const.mul continuous_id' |>.cos |>.div
    ((continuous_id'.pow 4).add continuous_const) (fun x => by positivity))
    (by intro x; simp [mul_neg,show (4:ℕ) = 2*2 by decide,pow_mul])
  apply (continuous_re.continuousAt.tendsto.comp L).congr'
  filter_upwards with r
  rw [Function.comp_apply,realDiameter,← intervalIntegral.intervalIntegral_re (K.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  rw [p135_l54]
  simp only [F,← ofReal_pow,← ofReal_one,← ofReal_add,div_ofReal_re]
abbrev QuarticCosineIntegral := exercise_5_3_5_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
