import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.UpperContours

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Complex Chapter02 Chapter03
open scoped Topology
variable {c t : ℝ} {p q a b : ℂ} {F G : ℂ → ℂ}

private def vert (c : ℝ) (z : ℂ) := c + I*z
private def loc (c : ℝ) (p : ℂ) := (c-p)*I
private def rotate (F : ℂ → ℂ) (c t : ℝ) (z : ℂ) :=
  I * (exp (vert c z*t)*F (vert c z))

private lemma rotateLine (F : ℂ → ℂ) (c t r : ℝ) :
    side ((c:ℂ)-I*r) ((c:ℂ)+I*r) (fun z => exp (z*t)*F z) =
      side (-r) r (rotate F c t) := by
  apply intervalIntegral.integral_congr
  intro x _
  have E : Edge ((c:ℂ)-I*r) ((c:ℂ)+I*r) x = vert c (Edge (-r) r x) := by
    unfold vert Edge definition_3_1_12
    ring
  dsimp only; rw [(edgeD _ _ _).deriv,(edgeD _ _ _).deriv,E,rotate]
  ring

private lemma bromwichForm :
    BromwichValue F c t a ↔ 0 ≤ t ∧ (∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ F z) ∧
      Tendsto (fun r : ℝ => τ⁻¹ * ∫ x in -r..r, rotate F c t x) atTop (𝓝 a) := by
  simp only [BromwichValue,p135_l67,rotateLine,realDiameter]

private lemma combine (h : BromwichValue F c t a) (k : BromwichValue G c t b)
    (u v : ℂ) : BromwichValue (fun z => u*F z+v*G z) c t (u*a+v*b) := by
  obtain ⟨l,d,m⟩ := bromwichForm.mp h
  obtain ⟨_,e,n⟩ := bromwichForm.mp k
  have C (H : ℂ → ℂ) (D : ∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ H z) :
      Continuous (fun x : ℝ => rotate H c t x) := by
    have L : Continuous (fun x : ℝ => vert c x) := by unfold vert; fun_prop
    have B : Continuous (fun x : ℝ => H (vert c x)) := continuous_iff_continuousAt.mpr fun x =>
      (D _ (by simp [vert])).continuousAt.comp L.continuousAt
    exact continuous_const.mul ((L.mul continuous_const).cexp.mul B)
  refine bromwichForm.mpr ⟨l,fun z hz =>
    (analyticAt_const.mul (d z hz)).add (analyticAt_const.mul (e z hz)),?_⟩
  apply ((m.const_mul u).add (n.const_mul v)).congr'
  filter_upwards with r
  have E : (fun x : ℝ => rotate (fun z => u*F z+v*G z) c t x) =
      fun x : ℝ => u*rotate F c t x+v*rotate G c t x := by
    ext1 x; unfold rotate; ring
  erw [E,intervalIntegral.integral_add ((continuous_const.mul (C F d)).intervalIntegrable _ _)
    ((continuous_const.mul (C G e)).intervalIntegrable _ _)]
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

private lemma replaceKernel (h : BromwichValue F c t a)
    (e : ∀ z : ℂ, c ≤ z.re → F z = G z) (d : ∀ z : ℂ, c ≤ z.re → AnalyticAt ℂ G z) :
    BromwichValue G c t a := by
  obtain ⟨l,_,m⟩ := bromwichForm.mp h
  refine bromwichForm.mpr ⟨l,d,m.congr' ?_⟩
  filter_upwards with r
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only; rw [rotate,rotate,e _ (by simp [vert])]

private def pair (p q z : ℂ) := 1/((z-p)*(z-q))

private lemma vertLoc (c : ℝ) (p : ℂ) : vert c (loc c p) = p := by
  unfold vert loc
  linear_combination ((c:ℂ)-p)*I_sq

private lemma vertSub (c : ℝ) (p z : ℂ) : vert c z-p = I*(z-loc c p) := by
  unfold vert loc
  linear_combination ((c:ℂ)-p)*I_sq

private lemma vertNe {z : ℂ} (h : z ≠ loc c p) : vert c z-p ≠ 0 := by
  rw [vertSub]
  exact mul_ne_zero I_ne_zero (sub_ne_zero.mpr h)

private lemma exponentialGerm (c t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fun w => exp (vert c w*t)) z :=
  ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul analyticAt_const).cexp

private lemma singleResidue (h : p ≠ q) (c t : ℝ)
    (d : Isolated (rotate (pair p q) c t) (loc c p)) :
    Res (rotate (pair p q) c t) (loc c p) = exp (p*t)/(p-q) := by
  let G := fun z => exp (vert c z*t)/(vert c z-q)
  have N : vert c (loc c p)-q ≠ 0 := by rw [vertLoc]; exact sub_ne_zero.mpr h
  have A : AnalyticAt ℂ G (loc c p) := (exponentialGerm c t _).div
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub analyticAt_const) N
  have E : clearPower (rotate (pair p q) c t) (loc c p) (0+1) =ᶠ[𝓝[≠] loc c p] G := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have n := sub_ne_zero.mpr (show z ≠ loc c p from hz)
    simp only [clearPower,rotate,pair,G,Nat.zero_add,pow_one,vertSub c p,div_eq_mul_inv,mul_inv_rev]
    rw [show (z-loc c p) * (I * (exp (vert c z*t) *
        (1*((vert c z-q)⁻¹*((z-loc c p)⁻¹*I⁻¹))))) =
      exp (vert c z*t) * (vert c z-q)⁻¹ * (I*I⁻¹) * ((z-loc c p)*(z-loc c p)⁻¹) by ring,
      mul_inv_cancel₀ I_ne_zero,mul_inv_cancel₀ n,mul_one,mul_one]
  rw [shiftedRes d A E]
  simp [taylor,G,vertLoc]

private lemma doubleResidue (p : ℂ) (c t : ℝ)
    (d : Isolated (rotate (pair p p) c t) (loc c p)) :
    Res (rotate (pair p p) c t) (loc c p) = t*exp (p*t) := by
  let G := fun z => (-I)*exp (vert c z*t)
  have A : AnalyticAt ℂ G (loc c p) := analyticAt_const.mul (exponentialGerm _ _ _)
  have E : clearPower (rotate (pair p p) c t) (loc c p) (1+1) =ᶠ[𝓝[≠] loc c p] G := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have j := sub_ne_zero.mpr (show z ≠ loc c p from hz)
    simp only [clearPower,rotate,pair,G,vertSub,← sq,mul_pow,I_sq]
    field_simp
    <;> ring
  have L : HasDerivAt (vert c) I (loc c p) := by
    unfold vert; simpa using! (((hasDerivAt_id' (loc c p)).const_mul I).const_add (c:ℂ))
  have B : deriv G (loc c p) = (-I)*(exp (p*t)*(I*t)) := by
    simpa only [G,vertLoc] using (((L.mul_const (t:ℂ)).cexp).const_mul (-I)).deriv
  rw [shiftedRes d A E,taylor,iteratedDeriv_one,B]
  norm_num
  <;> linear_combination -((t:ℂ)*exp (p*t))*I_sq

private lemma pairLimit (h : 0 ≤ t) (j : p.re < c) (k : q.re < c) :
    BromwichValue (pair p q) c t
      (if p = q then t*exp (p*t) else (exp (p*t)-exp (q*t))/(p-q)) := by
  classical
  let S : Finset ℂ := {loc c p,loc c q}
  have A (z : ℂ) (n : z.re < c) : 0 < (loc c z).im := by simp [loc,n]
  have T : ∀ z ∈ S, z.im ≠ 0 := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    rintro _ (rfl|rfl)
    · exact (A _ j).ne'
    exact (A _ k).ne'
  let B := rotate (pair p q) c t
  have D : Holomorphic B (univ \ ↑S) := by
    intro z hz
    have n : z ≠ loc c p ∧ z ≠ loc c q := by simpa [S] using hz.2
    have u : DifferentiableAt ℂ (vert c) z := by unfold vert; fun_prop
    exact (differentiableAt_const _).mul ((exponentialGerm c t z).differentiableAt.mul
      ((differentiableAt_const _).div ((u.sub_const p).mul (u.sub_const q))
        (mul_ne_zero (vertNe n.1) (vertNe n.2))))
  have i (z : ℂ) : Isolated B z := by
    filter_upwards [offFinite S.finite_toSet z] with w hw
    exact D w ⟨trivial,hw⟩
  have b : ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im →
      ‖B z‖ ≤ 4*Real.exp (c*t)/R^2 := by
    filter_upwards [eventually_gt_atTop (2*‖loc c p‖),eventually_gt_atTop (2*‖loc c q‖),
      eventually_gt_atTop 0] with R u v r
    intro z hz m
    have L (w) (a : 2*‖loc c w‖ < R) : R/2 ≤ ‖vert c z-w‖ := by
      rw [vertSub,norm_mul,norm_I,one_mul]
      linarith [norm_sub_norm_le z (loc c w)]
    have H : ‖exp (vert c z*t)‖ ≤ Real.exp (c*t) := by
      rw [norm_exp,Real.exp_le_exp]
      simp only [vert,mul_re,ofReal_re,ofReal_im,add_re,I_re,I_im]
      nlinarith
    simp only [B,rotate,pair,norm_mul,norm_I,one_mul,norm_div,norm_one,← div_eq_mul_one_div]
    rw [show 4*Real.exp (c*t)/R^2 = Real.exp (c*t)/(R/2*(R/2)) by field_simp <;> ring]
    exact div_le_div₀ (Real.exp_pos _).le H (by positivity)
      (mul_le_mul (L p u) (L q v) (by positivity) (norm_nonneg _))
  have M := (upperLimit T D _ b).const_mul τ⁻¹
  rw [inv_mul_cancel_left₀ tau_ne] at M
  have E : (∑ z ∈ S, if 0 < z.im then Res B z else 0) =
      (if p = q then t*exp (p*t) else (exp (p*t)-exp (q*t))/(p-q)) := by
    by_cases l : p = q
    · subst q
      simpa only [S,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.sum_singleton,
        if_pos (A p j),if_pos rfl,if_true] using doubleResidue p c t (i (loc c p))
    have N : loc c p ≠ loc c q := fun e => l (by simpa only [vertLoc] using congrArg (vert c) e)
    have X : pair p q = pair q p := funext fun z => by simp [pair,mul_comm]
    have Y : Res B (loc c q) = exp (q*t)/(q-p) := by
      have Z : B = rotate (pair q p) c t := by unfold B; rw [X]
      rw [Z]
      exact singleResidue (Ne.symm l) c t (Z ▸ i (loc c q))
    rw [show S = {loc c p,loc c q} from rfl,Finset.sum_insert (by simpa using N),
      Finset.sum_singleton,if_pos (A p j),if_pos (A q k),if_neg l,Y,
      show Res B (loc c p) = _ from singleResidue l c t (i (loc c p))]
    field_simp; ring
  rw [E] at M
  refine ⟨h,fun z hz => analyticAt_const.div
    ((analyticAt_id.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const))
    (mul_ne_zero (sub_ne_zero.mpr (fun e => (j.trans_le hz).ne (congrArg re e.symm)))
      (sub_ne_zero.mpr (fun e => (k.trans_le hz).ne (congrArg re e.symm)))),?_⟩
  exact M.congr' (Eventually.of_forall fun r => congrArg (τ⁻¹ * ·) (rotateLine _ _ _ _).symm)

theorem exercise_5_3_6_a (h : 0 ≤ t) (u : 0 < c) :
    BromwichValue (fun s => 1/(s*(s+1))) c t (1-exp (-(t:ℂ))) := by
  rw [show (fun s : ℂ => 1/(s*(s+1))) = pair 0 (-1) by funext z; simp [pair]]
  simpa using pairLimit (p := 0) (q := -1) h (by simpa using u) (by simp; linarith)
abbrev InvertConsecutivePoles := @exercise_5_3_6_a

theorem exercise_5_3_6_b (h : 0 ≤ t) (u : 0 < c) :
    BromwichValue (fun s => s^2/((s+2)^2*(s^2+1))) c t
      (4/5*((t:ℂ)*exp (-2*t)) +
        ((1+2*I)/10*((exp (-2*t)-exp (I*t))/(-2-I)) +
         (1-2*I)/10*((exp (-2*t)-exp (-I*t))/(-2- -I)))) := by
  have n : (-2:ℂ).re < c := by norm_num; linarith
  have v : (-2:ℂ) ≠ I := by intro e; have := congrArg re e; norm_num at this
  have w : (-2:ℂ) ≠ -I := by intro e; have := congrArg re e; norm_num at this
  have A := pairLimit (p := -2) (q := -2) h n n
  have B := pairLimit (p := -2) (q := I) h n (by simpa using u)
  have C := pairLimit (p := -2) (q := -I) h n (by simpa using u)
  rw [if_pos rfl] at A
  rw [if_neg v] at B
  rw [if_neg w] at C
  have L := combine A (combine B C ((1+2*I)/10) ((1-2*I)/10)) (4/5) 1
  simp only [one_mul] at L
  have N (s : ℂ) (l : c ≤ s.re) : s+2 ≠ 0 ∧ s-I ≠ 0 ∧ s+I ≠ 0 := by
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have j := congrArg re e <;> norm_num at j <;> linarith
  have P (s : ℂ) : s^2+1 = (s-I)*(s+I) := by linear_combination I_sq
  refine replaceKernel L ?_ ?_
  · intro z hz
    obtain ⟨a,b,d⟩ := N z hz
    simp only [pair,sub_neg_eq_add,one_mul,P]
    field_simp
    <;> ring_nf
    <;> simp [I_sq]
    <;> ring
  intro z hz
  obtain ⟨a,b,d⟩ := N z hz
  exact (analyticAt_id.pow 2).div (((analyticAt_id.add analyticAt_const).pow 2).mul
    ((analyticAt_id.pow 2).add analyticAt_const))
    (mul_ne_zero (pow_ne_zero _ a) (by rw [P]; exact mul_ne_zero b d))
abbrev InvertMixedPoles := @exercise_5_3_6_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
