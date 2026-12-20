import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.UpperContours

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter02 Chapter03 Chapter04
open scoped Real
open scoped Topology Interval

private def b : ℝ := Real.sqrt π
private def stepG : ℂ := b*(1+I)
private def q (z : ℂ) := exp (-z^2/2)
private def den (z : ℂ) := 1+exp (-stepG*z)
private def mid := stepG/2
private def stripG := {z : ℂ | -b/2 < z.im} ∩ {z : ℂ | z.im < 3*b/2}

private lemma bPos : 0 < b := Real.sqrt_pos.mpr Real.pi_pos
private lemma stepIm : stepG.im = b := by simp [stepG,mul_im]
private lemma stepNe : stepG ≠ 0 := fun h => bPos.ne' (by rw [← stepIm,h,zero_im])

private lemma stepSq : stepG^2 = τ := by
  have e : (b:ℂ)^2 = π := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [stepG,mul_pow,e,τ]
  linear_combination (π:ℂ)*I_sq

private lemma onlyMid {z : ℂ} (h : z ∈ stripG) : den z = 0 ↔ z = mid := by
  constructor
  · intro v
    have u : exp (-stepG*z) = -1 := eq_neg_of_add_eq_zero_right v
    obtain ⟨k,e⟩ := p092_l19.mp (p092_l14.mpr u)
    have l : z = -((k:ℂ)+1/2)*stepG := by
      apply mul_left_cancel₀ (neg_ne_zero.mpr stepNe)
      rw [e,show -stepG*(-((k:ℂ)+1/2)*stepG) = ((k:ℂ)+1/2)*stepG^2 by ring,stepSq,τ]
      ring
    have m : z.im = -((k:ℝ)+1/2)*b := by rw [l]; simp [mul_im,stepIm]
    obtain ⟨x,y⟩ := h
    change -b/2 < z.im at x
    change z.im < 3*b/2 at y
    rw [m] at x y
    have L : (-2:ℝ) < k := lt_of_mul_lt_mul_right (by linarith : -2*b < (k:ℝ)*b) bPos.le
    have U : (k:ℝ) < 0 := lt_of_mul_lt_mul_right (by linarith : (k:ℝ)*b < 0*b) bPos.le
    norm_cast at L U
    rw [l,show k = -1 by omega,mid]
    push_cast; ring
  rintro rfl
  rw [den,show -stepG*mid = -((π:ℂ)*I) by
    rw [mid,show -stepG*(stepG/2) = -stepG^2/2 by ring,stepSq,τ]; ring,
    exp_neg,exp_pi_mul_I]
  simp

private lemma baseMem (x : ℝ) : (x:ℂ) ∈ stripG ∧ (x:ℂ)+stepG ∈ stripG := by
  simp only [stripG,mem_inter_iff,mem_setOf,add_im,ofReal_im,stepIm]
  exact ⟨⟨by linarith [bPos],by linarith [bPos]⟩,by linarith [bPos],by linarith [bPos]⟩

private lemma convexStrip : Convex ℝ stripG :=
  (convex_halfSpace_gt imCLM.toLinearMap.isLinear _).inter
    (convex_halfSpace_lt imCLM.toLinearMap.isLinear _)

-- Subtract the numerator at the pole. Its correction is periodic under the
-- vertical translation, so the difference of the two horizontal sides survives.
private def reg (z : ℂ) := dslope q mid z / dslope den mid z

private lemma removeMid :
    Holomorphic reg stripG ∧
    ∀ z ∈ stripG, z ≠ mid → reg z = (q z-q mid) / den z := by
  have m : mid ∈ stripG := by
    simp only [mid,stripG,mem_inter_iff,mem_setOf,div_ofNat_im,stepIm]
    constructor <;> linarith [bPos]
  have e := (onlyMid m).mpr rfl
  have d : Differentiable ℂ den := by unfold den; fun_prop
  have a : Differentiable ℂ q := by unfold q; fun_prop
  have D := differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := mid) univ_mem).mpr
    d.differentiableOn)
  have Q := differentiableOn_univ.mp ((Complex.differentiableOn_dslope (c := mid) univ_mem).mpr
    a.differentiableOn)
  have n (z) (hz : z ∈ stripG) : dslope den mid z ≠ 0 := by
    by_cases l : z = mid
    · subst z
      have L : HasDerivAt den (exp (-stepG*mid)*(-stepG)) mid := by
        simpa only [den,mul_one] using!
          (((hasDerivAt_id' mid).const_mul (-stepG)).cexp.const_add 1)
      rw [dslope_same,L.deriv]
      exact mul_ne_zero (exp_ne_zero _) (neg_ne_zero.mpr stepNe)
    rw [dslope_of_ne _ l,slope_def_field,e,sub_zero]
    exact div_ne_zero (mt (onlyMid hz).mp l) (sub_ne_zero.mpr l)
  refine ⟨fun z hz => (Q z).div (D z) (n z hz),fun z hz l => ?_⟩
  rw [reg,dslope_of_ne _ l,dslope_of_ne _ l,slope_def_field,slope_def_field,e,sub_zero]
  field_simp [sub_ne_zero.mpr l,mt (onlyMid hz).mp l]

private lemma shiftGaussian (x : ℝ) : reg x-reg (x+stepG) = q x := by
  have u : (x:ℂ) ≠ mid := fun h => by
    have v := congrArg im h
    simp [mid,stepIm] at v
    linarith [bPos]
  have v : (x:ℂ)+stepG ≠ mid := fun h => by
    have l := congrArg im h
    simp [mid,stepIm] at l
    linarith [bPos]
  have n := mt (onlyMid (baseMem x).1).mp u
  have e : den (x+stepG) = den x := by
    rw [den,den,show -stepG*((x:ℂ)+stepG) = -stepG*x-stepG^2 by ring,
      exp_sub,stepSq,show exp τ = 1 from exp_two_pi_mul_I,div_one]
  have y : q (x+stepG) = -q x * exp (-stepG*x) := by
    rw [q,q,show -((x:ℂ)+stepG)^2/2 = -(x:ℂ)^2/2+(-stepG*x)-stepG^2/2 by ring,
      stepSq,show τ/2 = π*I by unfold τ; ring,exp_sub,exp_add,exp_pi_mul_I]
    ring
  rw [removeMid.2 _ (baseMem x).1 u,removeMid.2 _ (baseMem x).2 v,e,y,← sub_div,div_eq_iff n]
  unfold den
  ring

private def slant (x : ℝ) := side x (x+stepG) reg

private lemma parallelogram (r : ℝ) :
    (∫ x in -r..r, q x) = slant (-r)-slant r := by
  have d : DifferentiableOn ℂ reg stripG := fun z hz =>
    (removeMid.1 z hz).differentiableWithinAt
  obtain ⟨F,D⟩ := convexStrip.exists_forall_hasDerivWithinAt d
  have E (z w) (hz : z ∈ stripG) (hw : w ∈ stripG) :
      side z w reg = F w - F z := sidePrimitive (convexStrip.segment_subset hz hw) d.continuousOn D
  have C : Continuous (fun x : ℝ => reg x) := continuous_iff_continuousAt.mpr fun x =>
    (removeMid.1 _ (baseMem x).1).continuousAt.comp continuous_ofReal.continuousAt
  have T : Continuous (fun x : ℝ => reg (x+stepG)) := continuous_iff_continuousAt.mpr fun x =>
    by
      have a : ContinuousAt reg ((x:ℂ)+stepG) := (removeMid.1 _ (baseMem x).2).continuousAt
      exact ContinuousAt.comp (f := fun y : ℝ => (y:ℂ) + stepG) (g := reg) a (by fun_prop)
  have B : side ((-r:ℝ):ℂ) (r+stepG-stepG) reg = ∫ x in -r..r, reg x := by
    rw [add_sub_cancel_right,ofReal_neg,realDiameter]
  have L : side (((-r:ℝ):ℂ)+stepG) (r+stepG) reg = ∫ x in -r..r, reg (x+stepG) := by
    rw [← realDiameter r (fun z => reg (z+stepG))]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only; rw [(edgeD _ _ _).deriv,(edgeD _ _ _).deriv,ofReal_neg]
    unfold Edge definition_3_1_12; congr 1 <;> first | ring | congr 1; ring
  rw [add_sub_cancel_right] at B
  simp_rw [← shiftGaussian]
  rw [intervalIntegral.integral_sub (C.intervalIntegrable _ _) (T.intervalIntegrable _ _),
    ← B,← L,slant,slant,E _ _ (baseMem (-r)).1 (baseMem r).1,
    E _ _ (baseMem (-r)).2 (baseMem r).2,E _ _ (baseMem (-r)).1 (baseMem (-r)).2,
    E _ _ (baseMem r).1 (baseMem r).2]
  abel

private lemma midValue : q mid*stepG = (Real.sqrt (2*π):ℂ) ∧ ‖q mid‖ = 1 := by
  have e : q mid = exp (-((π/4:ℝ):ℂ)*I) := by
    rw [q,mid,div_pow,stepSq,τ,ofReal_div]
    push_cast
    congr 1; ring
  rw [e]
  refine ⟨?_,by simp [norm_exp]⟩
  rw [exp_mul_I,cos_neg,sin_neg,← ofReal_cos,← ofReal_sin,Real.cos_pi_div_four,
    Real.sin_pi_div_four,stepG,b,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  linear_combination -((Real.sqrt 2:ℂ)*(Real.sqrt π:ℂ)/2)*I_sq

private lemma slantBound {x : ℝ} {A : ℂ} {M : ℝ}
    (v : ∀ t ∈ Icc (0:ℝ) 1, ‖reg (x+t*stepG)-A‖ ≤ M) :
    ‖slant x-A*stepG‖ ≤ M*‖stepG‖ := by
  let H := fun t : ℝ => reg (x+t*stepG)*stepG
  have E (t : ℝ) : Edge x (x+stepG) t = x+t*stepG := by unfold Edge definition_3_1_12; ring
  have C : ContinuousOn H (Icc 0 1) := by
    intro t ht
    have s := convexStrip.segment_subset (baseMem x).1 (baseMem x).2 (edgeMem ht)
    rw [E] at s
    exact (((removeMid.1 _ s).continuousAt.comp (x := t) (show ContinuousAt
      (fun u : ℝ => x+u*stepG) t by fun_prop)).mul continuousAt_const).continuousWithinAt
  have J : slant x = ∫ t in (0:ℝ)..1, H t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only; rw [E,(edgeD _ _ _).deriv,add_sub_cancel_left]
  have L : A*stepG = ∫ _ in (0:ℝ)..1, A*stepG := by simp
  rw [J,L,← intervalIntegral.integral_sub (C.intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const]
  simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := M*‖stepG‖) (f := fun t => H t-A*stepG) (by
      rw [uIoc_of_le zero_le_one]
      intro t ht
      unfold H
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (v t (Ioc_subset_Icc_self ht)) (norm_nonneg _)))

private lemma slantLimits : Tendsto (fun r : ℝ => slant (-r)-slant r) atTop
    (𝓝 (q mid*stepG)) := by
  let u := fun r => Real.exp (-b*r)
  let v := fun r : ℝ => Real.exp (-1*r)
  have U : Tendsto u atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr bPos))
  have V : Tendsto v atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1:ℝ) < 0))
  have H : Tendsto (fun r => 2*(v r+u r)*‖stepG‖ + 4*u r*‖stepG‖) atTop (𝓝 0) := by
    simpa using (((V.add U).const_mul 2).mul_const ‖stepG‖).add ((U.const_mul 4).mul_const ‖stepG‖)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (2*b+2),U.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    H.eventually (gt_mem_nhds hε)] with r h l k
  have R : 0 < r := by linarith [bPos]
  have J (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) (e : x = r ∨ x = -r) :
      let z := (x:ℂ)+t*stepG
      reg z = (q z-q mid)/den z ∧ ‖q z‖ ≤ v r ∧ ‖exp (-stepG*z)‖ = Real.exp (-b*x) := by
    intro z
    have a : z.re = x+t*b := by simp [z,stepG,mul_re,mul_im]
    have c : z.im = t*b := by simp [z,mul_im,stepIm]
    have i := mul_nonneg ht.1 bPos.le
    have m := mul_le_of_le_one_left bPos.le ht.2
    have n : z ≠ mid := by
      intro j
      have E : z.re = z.im := by rw [j,mid]; simp [stepG,mul_re,mul_im]
      rcases e with e|e <;> linarith
    have S : z ∈ stripG := ⟨show -b/2 < z.im by linarith [bPos],
      show z.im < 3*b/2 by linarith [bPos]⟩
    refine ⟨removeMid.2 _ S n,?_,?_⟩
    · unfold v; rw [q,norm_exp,Real.exp_le_exp]
      simp only [sq,div_ofNat_re,neg_re,mul_re,a,c]
      rcases e with rfl|rfl <;> nlinarith [mul_lt_mul_of_pos_right h R,
        mul_le_mul_of_nonneg_left m R.le,mul_nonneg R.le i]
    rw [norm_exp]
    congr 1
    simp only [neg_mul,neg_re,mul_re,stepIm,show stepG.re = b by simp [stepG,mul_re],a,c]
    ring
  have Y : ‖slant r-(-q mid)*stepG‖ ≤ 2*(v r+u r)*‖stepG‖ := by
    apply slantBound
    intro t ht
    let z := (r:ℂ)+t*stepG
    let w := exp (-stepG*z)
    obtain ⟨a,c,m⟩ := J t ht r (.inl rfl)
    have N : 1/2 ≤ ‖1+w‖ := by
      have Z := norm_sub_norm_le (1:ℂ) (-w)
      rw [norm_one,norm_neg,sub_neg_eq_add] at Z
      change ‖w‖ = u r at m
      linarith
    have nz := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) N)
    rw [a,show (q z-q mid)/den z - -q mid = (q z+q mid*w)/(1+w) by
      change (q z-q mid)/(1+w)- -q mid = _; field_simp; ring,norm_div]
    have P : 0 ≤ v r+u r := add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    apply (div_le_iff₀ (norm_pos_iff.mpr nz)).mpr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,midValue.2,one_mul,show ‖w‖ = u r from m]
    nlinarith [mul_le_mul_of_nonneg_left N P]
  have X : ‖slant (-r)-0*stepG‖ ≤ 4*u r*‖stepG‖ := by
    apply slantBound
    intro t ht
    let z := ((-r:ℝ):ℂ)+t*stepG
    let w := exp (-stepG*z)
    obtain ⟨a,c,m⟩ := J t ht (-r) (.inr rfl)
    have U₀ : 0 < u r := Real.exp_pos _
    have M : ‖w‖ = (u r)⁻¹ := by rw [show ‖w‖ = _ from m,mul_neg,Real.exp_neg]
    have N : 1/2 ≤ u r*‖1+w‖ := by
      have Z := norm_sub_norm_le w (-1)
      rw [M,norm_neg,norm_one,sub_neg_eq_add,add_comm] at Z
      have z₀ := mul_le_mul_of_nonneg_left Z U₀.le
      rw [mul_sub,mul_inv_cancel₀ U₀.ne',mul_one] at z₀
      linarith
    have D : 0 < ‖1+w‖ := pos_of_mul_pos_right (by linarith : 0 < u r*‖1+w‖) U₀.le
    rw [sub_zero,a,norm_div]
    apply (div_le_iff₀ D).mpr
    have C : v r ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine (norm_sub_le _ _).trans ?_
    rw [midValue.2]
    linarith
  rw [zero_mul,sub_zero] at X
  rw [dist_eq_norm,show slant (-r)-slant r-q mid*stepG = slant (-r)-(slant r- -q mid*stepG) by ring]
  exact (norm_sub_le _ _).trans_lt (by linarith)

theorem exercise_5_3_10 :
    Tendsto (fun y : ℝ × ℝ => ∫ x in y.1..y.2, Real.exp (-x^2/2))
      (atBot ×ˢ atTop) (𝓝 (Real.sqrt (2*π))) := by
  apply evenTails (by fun_prop) (by intro x; simp)
  have l := slantLimits
  rw [midValue.1] at l
  have h := continuous_re.continuousAt.tendsto.comp l
  rw [ofReal_re] at h
  apply h.congr'
  filter_upwards with r
  rw [Function.comp_apply,← parallelogram]
  have e (x : ℝ) : q x = (Real.exp (-x^2/2):ℂ) := by simp [q]
  simp_rw [e,intervalIntegral.integral_ofReal,ofReal_re]
abbrev GaussianParallelogram := exercise_5_3_10

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
