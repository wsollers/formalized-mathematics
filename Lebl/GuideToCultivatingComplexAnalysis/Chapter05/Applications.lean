import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Extensions
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Polynomials

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {p z : ℂ}

theorem exercise_5_2_10 (o : IsOpen U) (s : closedBall (0:ℂ) 1 ⊆ U)
    (d : Holomorphic f (U \ {0})) (v : SimplePole f 0)
    (hz : z ∈ ball (0:ℂ) 1) (n : z ≠ 0) :
    f z = transform 0 1 f z + 1/z * (τ⁻¹ * circleIntegral f 0 1) := by
  have h : Holomorphic (fun w => w*f w) (U \ {0}) :=
    fun w hw => differentiableAt_fun_id.mul (d w hw)
  have b : BoundedNear (fun w => w*f w) 0 := by simpa [clearPower,BoundedNear] using v.2.1
  obtain ⟨G,D,E⟩ := theorem_5_2_2 o (s (mem_closedBall_self zero_le_one)) h b
  have H := theorem_3_2_15 (((p027_l15 o).mp D).mono s) hz
  have a (w) (hw : w ∈ sphere (0:ℂ) 1) : w ∈ U \ {0} :=
    ⟨s (sphere_subset_closedBall hw),by rintro rfl; simp at hw⟩
  have k (w) (hw : w ∈ sphere (0:ℂ) 1) : w-z ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_ball.mp hz).ne (e ▸ mem_sphere.mp hw)
  have C := (proposition_2_1_3 d).mono (show sphere (0:ℂ) 1 ⊆ U \ {0} from fun _ hw => a _ hw)
  have T : circleIntegral (fun w => G w/(w-z)) 0 1 =
      circleIntegral f 0 1 + z*circleIntegral (fun w => f w/(w-z)) 0 1 := by
    erw [← circleIntegral.integral_const_mul,← circleIntegral.integral_add
      (C.circleIntegrable zero_le_one)
      ((continuousOn_const.mul (C.div (continuousOn_id.sub continuousOn_const) k)).circleIntegrable
        zero_le_one)]
    apply circleIntegral.integral_congr zero_le_one
    intro w hw
    simp only [Pi.mul_apply,Pi.div_apply,Pi.sub_apply,id_eq]
    erw [← E (a w hw)]
    field_simp [k w hw]
    <;> ring
  rw [transform,T,← E ⟨s (ball_subset_closedBall hz),n⟩] at H
  unfold transform
  field_simp [n]
  <;> linear_combination H
abbrev CauchyWithSimplePole := @exercise_5_2_10

theorem exercise_5_2_21 (h : Isolated f p) :
    (Removable (fun z => exp (f z)) p ∧ Removable f p) ∨ Essential (fun z => exp (f z)) p := by
  by_cases b : Removable f p
  · obtain ⟨g,a,e⟩ := b
    exact .inl ⟨⟨fun z => exp (g z),a.cexp,e.mono fun _ t => congrArg exp t⟩,g,a,e⟩
  right
  by_cases k : Pole f p
  · exact exercise_5_2_17 k
  have E : Essential f p := ⟨h,b,k⟩
  have B (t : ℝ) : ∃ᶠ z in 𝓝[≠] p, ‖f z-(t:ℂ)‖ < 1 := by
    intro j
    obtain ⟨r,m,s⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp j)
    obtain ⟨_,u,w,hw,rfl⟩ := Metric.dense_iff.mp (theorem_5_2_7 E m) (t:ℂ) 1 one_pos
    exact s hw.1 hw.2 (by simpa [mem_ball,dist_eq_norm] using u)
  have d : Isolated (fun z => exp (f z)) p := h.mono fun _ j => j.cexp
  refine ⟨d,?_,?_⟩
  · intro a
    obtain ⟨M,m⟩ := (boundedExtension d).mpr a
    obtain ⟨z,l,t⟩ := ((B M).and_eventually m).exists
    have V := (abs_re_le_norm (f z-(M:ℂ))).trans_lt l
    rw [sub_re,ofReal_re,abs_lt] at V
    rw [norm_exp] at t
    linarith [Real.add_one_le_exp (f z).re]
  intro a
  obtain ⟨z,l,t⟩ := ((B (-1)).and_eventually
    ((tendsto_norm_cobounded_atTop.comp a.2).eventually (eventually_gt_atTop 1))).exists
  have V := (abs_re_le_norm (f z-((-1:ℝ):ℂ))).trans_lt l
  rw [sub_re,ofReal_re,abs_lt] at V
  change 1 < ‖exp (f z)‖ at t
  rw [norm_exp,Real.one_lt_exp_iff] at t
  linarith
abbrev ExponentialSingularityDichotomy := @exercise_5_2_21

theorem p134_l13 {z : ℂ} (a : z ≠ I) (b : z ≠ -I) :
    1/(1+z^2) = I/2*(1/(z+I))-I/2*(1/(z-I)) := by
  have m := sub_ne_zero.mpr a
  have n : z+I ≠ 0 := by simpa using sub_ne_zero.mpr b
  rw [show 1+z^2 = (z+I)*(z-I) by linear_combination I_sq]
  field_simp [m,n]
  <;> linear_combination 2 * I_sq
abbrev SemicirclePartialFractions := @p134_l13

theorem p134_l31 : Res (fun z : ℂ => 1/(1+z^2)) I = -I/2 := by
  let g := fun z : ℂ => 1+z^2
  have D : HasDerivAt g (2*I) I := by
    simpa [g] using ((hasDerivAt_id' I).pow 2).const_add 1
  have A : AnalyticAt ℂ g I := analyticAt_const.add (analyticAt_id.pow 2)
  have B : SimpleZero g I := ⟨one_pos,A,by
    simpa using A.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [g,I_sq]) (by rw [D.deriv]; exact mul_ne_zero (by norm_num) I_ne_zero)⟩
  refine (proposition_5_3_5 (f := fun _ => 1) analyticAt_const B).trans ?_
  rw [D.deriv,div_eq_iff (mul_ne_zero (by norm_num) I_ne_zero)]
  linear_combination I_sq
abbrev UpperQuadraticResidue := p134_l31

theorem p135_l04 (t : ℝ) :
    let z := exp (t*I)
    conj z = 1/z ∧ (Real.cos t:ℂ) = (z+1/z)/2 ∧
      (Real.sin t:ℂ) = (z-1/z)/(2*I) := by
  intro z
  have E : 1/z = exp (-(t*I)) := by simp [z,one_div,exp_neg]
  rw [E]
  refine ⟨by simp [z,← exp_conj],?_,?_⟩
  · rw [ofReal_cos,Complex.cos]
    simp [z,mul_comm]
  rw [ofReal_sin,Complex.sin]
  unfold z
  field_simp [I_ne_zero]
  <;> ring_nf <;> simp [I_sq]
abbrev TrigCircleIdentities := p135_l04

theorem p135_l54 (x : ℝ) : Real.cos (3*x) = (exp (I*(3*x))).re := by
  simpa [exp_re] using (rfl : Real.cos (3*x) = Real.cos (3*x))
abbrev FourierCosineHint := p135_l54

def cubicMoment (P : Polynomial ℂ) (a : ℂ) (r : ℝ) :=
  τ⁻¹ * circleIntegral (fun z => z * (deriv (fun w => P.eval w) z / P.eval z)) a r

private lemma rootFromMoment {P : Polynomial ℂ} {a : ℂ} {r : ℝ} (h : 0 < r)
    (v : ∀ z ∈ sphere a r, P.eval z ≠ 0) (n : cubicMoment P a r ≠ 0) :
    ∃ z ∈ ball a r, P.eval z = 0 := by
  let f := fun w => P.eval w
  have d : Holomorphic f univ := proposition_2_1_2 P
  obtain ⟨b,c,l⟩ := circleData h (subset_univ (closedBall a r))
  have H := p138_l08 isOpen_univ b c d (by rw [roundTrace]; exact v) 1
  rw [roundAlong,l] at H
  by_contra! e
  have E : support f (ball a r) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨t,k⟩ := (discSupport isOpen_univ h (subset_univ _) d v).2.1 z |>.mp hz
    exact e z t k
  exact n (by simpa [E,cubicMoment,f] using H)

private lemma singleCubicMoment {P : Polynomial ℂ} {a x y z C : ℂ} {r : ℝ}
    (h : 0 < r) (v : ∀ w ∈ sphere a r, P.eval w ≠ 0)
    (i : x ∈ ball a r) (j : y ∉ ball a r) (k : z ∉ ball a r)
    (n : C ≠ 0) (F : ∀ w, P.eval w = C*(w-x)*(w-y)*(w-z)) :
    cubicMoment P a r = x := by
  let f := fun w => P.eval w
  have d : Holomorphic f univ := proposition_2_1_2 P
  have u : SimpleZero f x := by
    refine ⟨one_pos,analytic isOpen_univ d _ trivial,(factorIff isOpen_univ d trivial).mpr
      ⟨fun w => C*(w-y)*(w-z),fun _ _ => by fun_prop,?_,fun w _ => ?_⟩⟩
    · exact mul_ne_zero (mul_ne_zero n (sub_ne_zero.mpr (ne_of_mem_of_not_mem i j)))
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem i k))
    unfold f
    rw [F]; ring
  obtain ⟨b,c,l⟩ := circleData h (subset_univ (closedBall a r))
  have W : ∀ w ∈ ball a r, f w = 0 → w = x := by
    intro w hw e
    simpa [f,F,n,sub_eq_zero,ne_of_mem_of_not_mem hw j,ne_of_mem_of_not_mem hw k] using e
  have H := p138_l18 isOpen_univ b c d (by rw [roundTrace]; exact v)
    (by rwa [l]) u (by rwa [l])
  rw [roundAlong] at H
  exact H

theorem exercise_5_4_5 (P : Polynomial ℂ) (d : P.natDegree = 3) (v : P.eval 0 = 1)
    (a : ∀ z ∈ sphere (2*I) 2, P.eval z ≠ 0)
    (b : ∀ z ∈ sphere (-2*I) 2, P.eval z ≠ 0)
    (c : ∀ z ∈ sphere (5:ℂ) 1, P.eval z ≠ 0)
    (u : cubicMoment P (2*I) 2 = 2*I+1) (w : cubicMoment P (-2*I) 2 = -I)
    (t : cubicMoment P 5 1 = 5) :
    ∀ z, P.eval z = (z-(2*I+1))*(z+I)*(z-5) / ((0-(2*I+1))*I*(-5)) := by
  obtain ⟨x,hx,px⟩ := rootFromMoment (by norm_num) a (by
    rw [u]; intro m; have := congrArg re m; norm_num at this)
  obtain ⟨y,hy,py⟩ := rootFromMoment (by norm_num) b (by rw [w]; simp)
  obtain ⟨z,hz,pz⟩ := rootFromMoment one_pos c (by rw [t]; norm_num)
  have A (p : ℂ) (hp : p ∈ ball (2*I) 2) : 0 < p.im ∧ p.re < 2 := by
    rw [mem_ball,dist_eq] at hp
    have l := abs_lt.mp ((abs_im_le_norm _).trans_lt hp)
    have m := abs_lt.mp ((abs_re_le_norm _).trans_lt hp)
    norm_num at l m
    constructor <;> linarith
  have B (p : ℂ) (hp : p ∈ ball (-2*I) 2) : p.im < 0 ∧ p.re < 2 := by
    rw [mem_ball,dist_eq] at hp
    have l := abs_lt.mp ((abs_im_le_norm _).trans_lt hp)
    have m := abs_lt.mp ((abs_re_le_norm _).trans_lt hp)
    norm_num at l m
    constructor <;> linarith
  have D (p : ℂ) (hp : p ∈ ball (5:ℂ) 1) : 2 < p.re := by
    rw [mem_ball,dist_eq] at hp
    have m := abs_lt.mp ((abs_re_le_norm _).trans_lt hp)
    norm_num at m
    linarith
  have xy : y ∉ ball (2*I) 2 := fun l => (B y hy).1.not_ge (A y l).1.le
  have xz : z ∉ ball (2*I) 2 := fun l => (D z hz).not_ge (A z l).2.le
  have yz : z ∉ ball (-2*I) 2 := fun l => (D z hz).not_ge (B z l).2.le
  have n : P ≠ 0 := by rintro rfl; simp at v
  have e : P.roots = x ::ₘ y ::ₘ z ::ₘ 0 := by
    have H := (IsAlgClosed.splits P).natDegree_eq_card_roots
    have j := (Polynomial.mem_roots n).mpr py
    have k := (Polynomial.mem_roots n).mpr pz
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((Polynomial.mem_roots n).mpr px)
    rw [hs,Multiset.mem_cons] at j k
    obtain ⟨l,hl⟩ := Multiset.exists_cons_of_mem (j.resolve_left (ne_of_mem_of_not_mem hx xy).symm)
    have m := k.resolve_left (ne_of_mem_of_not_mem hx xz).symm
    rw [hl,Multiset.mem_cons] at m
    obtain ⟨r,hr⟩ := Multiset.exists_cons_of_mem (m.resolve_left (ne_of_mem_of_not_mem hy yz).symm)
    rw [d,hs,hl,hr] at H
    simp only [Multiset.card_cons] at H
    rw [hs,hl,hr,Multiset.card_eq_zero.mp (show r.card = 0 by omega)]
  have f (q : ℂ) : P.eval q = P.leadingCoeff*(q-x)*(q-y)*(q-z) := by
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots,e]
    simp only [Multiset.map_cons,Multiset.map_zero,Multiset.prod_cons,Multiset.prod_zero]
    ring
  have l := Polynomial.leadingCoeff_ne_zero.mpr n
  have X : x = 2*I+1 := (singleCubicMoment (by norm_num) a hx xy xz l f).symm.trans u
  have Y : y = -I := (singleCubicMoment (by norm_num) b hy
    (fun j => (A x hx).1.not_ge (B x j).1.le) yz l
    (fun q => by rw [f]; ring)).symm.trans w
  have Z : z = 5 := (singleCubicMoment one_pos c hz
    (fun j => (D x j).not_ge (A x hx).2.le) (fun j => (D y j).not_ge (B y hy).2.le) l
    (fun q => by rw [f]; ring)).symm.trans t
  subst x; subst y; subst z
  have L : P.leadingCoeff*((0-(2*I+1))*I*(-5)) = 1 := by rw [f 0] at v; linear_combination v
  intro q
  rw [f,eq_div_iff (right_ne_zero_of_mul_eq_one L)]
  linear_combination (q-(2*I+1))*(q+I)*(q-5)*L
abbrev ReconstructCubic := exercise_5_4_5

theorem exercise_5_4_3_hint (z : ℂ) :
    z^3/(2*z^2+1) = z^2/4 * (4*z/(2*z^2+1)) := by ring
abbrev LogDerivativeIntegrand := exercise_5_4_3_hint

theorem p136_l56 :
    let f := fun z : ℂ => z^2*(z-1)^3
    ZeroOfOrder f 0 2 ∧ ZeroOfOrder f 1 3 ∧ ∀ z, f z = 0 ↔ z = 0 ∨ z = 1 := by
  intro f
  have D : Holomorphic f univ := by intro z _; unfold f; fun_prop
  refine ⟨⟨by decide,analytic isOpen_univ D 0 trivial,?_⟩,
    ⟨by decide,analytic isOpen_univ D 1 trivial,?_⟩,by simp [f,sub_eq_zero]⟩
  · exact (factorIff isOpen_univ D trivial).mpr ⟨fun z => (z-1)^3,
      fun _ _ => (differentiableAt_fun_id.sub_const _).pow _,by norm_num,by simp [f]⟩
  exact (factorIff isOpen_univ D trivial).mpr ⟨fun z => z^2,
    fun _ _ => differentiableAt_fun_id.pow _,by norm_num,by simp [f,mul_comm]⟩
abbrev RepeatedRootExample := p136_l56

theorem p139_l35 (x y : ℂ) : ‖x-y‖ ≤ ‖x‖+‖y‖ := norm_sub_le _ _
abbrev NonstrictComparisonAutomatic := p139_l35

theorem p139_l13 {ε : ℂ} (h : ‖ε‖ < 1) :
    count (fun z : ℂ => (z-ε)*(z+ε)) (ball 0 1) = 2 := by
  have E := strictDisc (p := 0) isOpen_univ one_pos (subset_univ _)
    (f := fun z => z^2) (g := fun z => (z-ε)*(z+ε))
    (fun _ _ => differentiableAt_fun_id.pow _) (by intro z _; fun_prop) (by
      intro z hz
      rw [show z^2-(z-ε)*(z+ε) = ε^2 by ring,norm_pow,norm_pow,
        show ‖z‖ = 1 by simpa [mem_sphere] using hz,one_pow]
      exact pow_lt_one₀ (norm_nonneg _) h (by decide))
  rw [← E,originPower one_pos (by decide : 0 < 2)]
  norm_num
abbrev SplitDoubleZero := @p139_l13

theorem exercise_5_6_5_b_reduction {x y : ℂ → ℂ} (s : Holomorphic (fun w => x w+y w) U)
    (t : Holomorphic (fun w => x w*y w) U) :
    ∃ b c : ℂ → ℂ, Holomorphic b U ∧ Holomorphic c U ∧
      ∀ w ∈ U, ∀ z : ℂ, z^2+b w*z+c w = 0 ↔ z = x w ∨ z = y w := by
  refine ⟨fun w => -(x w+y w),_,fun w hw => (s w hw).neg,t,fun w _ z => ?_⟩
  rw [show z^2+ -(x w+y w)*z+x w*y w = (z-x w)*(z-y w) by ring,
    mul_eq_zero,sub_eq_zero,sub_eq_zero]
abbrev QuadraticFromSymmetricData := @exercise_5_6_5_b_reduction

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
