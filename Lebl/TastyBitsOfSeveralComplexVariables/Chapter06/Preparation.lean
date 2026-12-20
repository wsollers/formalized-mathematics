import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticDivision
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Inverse

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Metric Chapter01 Polynomial Function
open scoped Topology
variable {n k : ℕ} {f : Space n × ℂ → ℂ}

lemma low_neg (c : Space k) : low (-c) = -low c := by simp [low,Finset.sum_neg_distrib]

-- On the central fiber, division of w^k by w^k + c has remainder -c.
-- Thus the implicit system has invertible vertical derivative without
-- differentiating the contour integral a second time.
lemma prepare_normalized (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    (e : ∀ᶠ w in 𝓝 (0:ℂ), f (0,w) = w^k) :
    ∃ (c : Space n → Space k) (u : Space n × ℂ → ℂ),
      c 0 = 0 ∧ (∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) ∧ u 0 = 1 ∧
      ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ u y ∧ f y = u y * (universal (c y.1)).eval y.2 := by
  obtain ⟨V,r,Q,R,o,m,rp,d,b,a⟩ := p175_l19 k h
  obtain ⟨s,sp,j⟩ := Metric.mem_nhds_iff.mp (inter_mem e (ball_mem_nhds (0:ℂ) rp))
  have t : Tendsto (fun c : Space k => ((0 : Space n),c)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : ∀ᶠ c : Space k in 𝓝 0, R (0,c) = -c ∧ Q ((0,c),0) = 1 := by
    filter_upwards [t.eventually (o.eventually_mem m),p170_l18 (universal_distinguished k) sp]
      with c hc roots
    have q : DifferentiableOn ℂ (fun w => Q ((0,c),w)) (ball 0 s) :=
      d.comp (differentiableOn_const _ |>.prodMk differentiableOn_id) (fun _ l => ⟨hc,(j l).2⟩)
    have fct (w) (l : w ∈ ball (0:ℂ) s) :
        Q ((0,c),w) * (universal c).eval w + (low (R (0,c))).eval w =
          (1:ℂ) * (universal c).eval w + (low (-c)).eval w := by
      refine ((a _ hc).2 w (j l).2).symm.trans ?_
      rw [show f (0,w) = w^k from (j l).1,universal,low_neg]
      simp
    have y := remainder_unique isOpen_ball ((universal_distinguished k).2.2.1 _ trivial).1
      roots ((low_degree _).trans_eq (universal_deg c).symm)
      ((low_degree _).trans_eq (universal_deg c).symm) q (differentiableOn_const (1:ℂ)) fct
    exact ⟨low_injective y.1,y.2 (mem_ball_self sp)⟩
  have z : R (0,0) = 0 := eq.self_of_nhds.1.trans neg_zero
  have ider (v : Space k) : fderiv ℂ R (0,0) (0,v) = -v := by
    let L (t : ℂ) := ((0 : Space n),t • v)
    have dv : HasDerivAt (fun t : ℂ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℂ)).smul_const v
    have l : HasDerivAt L (0,v) 0 :=
      (hasDerivAt_const (0:ℂ) (0 : Space n)).prodMk dv
    have g := (b.differentiableAt (o.mem_nhds m)).hasFDerivAt.comp_hasDerivAt_of_eq 0 l
      (by simp [L])
    have lim : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
      simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).continuousAt.tendsto
    exact g.unique (dv.neg.congr_of_eventuallyEq
      ((lim.eventually eq).mono fun _ i => i.1))
  obtain ⟨W,T,c,ow,_,mw,_,sub,dc,cz,mt,solve⟩ := exercise_1_3_5 o b m z
    (fun v w l => neg_injective ((ider v).symm.trans (l.trans (ider w))))
  let G (y : Space n × ℂ) := ((y.1,c y.1),y.2)
  have dg : DifferentiableOn ℂ G (W ×ˢ ball (0:ℂ) r) :=
    (differentiableOn_fst.prodMk (((map_iff ow).mp dc).comp differentiableOn_fst
      (fun _ l => l.1))).prodMk differentiableOn_snd
  have dq := d.comp dg (show MapsTo G (W ×ˢ ball (0:ℂ) r) (V ×ˢ ball 0 r) from
    fun y l => ⟨sub ⟨l.1,mt l.1⟩,l.2⟩)
  refine ⟨c,Q ∘ G,cz,(ow.eventually_mem mw).mono fun _ i =>
    ((map_iff ow).mp dc).differentiableAt (ow.mem_nhds i),?_,?_⟩
  · change Q ((0,c 0),0) = 1
    rw [cz]; exact eq.self_of_nhds.2
  filter_upwards [(ow.prod isOpen_ball).mem_nhds
    (show (0 : Space n × ℂ) ∈ W ×ˢ ball 0 r from ⟨mw,mem_ball_self rp⟩)] with y hy
  refine ⟨dq.differentiableAt ((ow.prod isOpen_ball).mem_nhds hy),?_⟩
  have l := (a (y.1,c y.1) (sub ⟨hy.1,mt hy.1⟩)).2 y.2 hy.2
  rw [(solve _ hy.1 _ (mt hy.1)).mpr rfl,low_zero,eval_zero,add_zero] at l
  exact l

def Prepared (f : Space n × ℂ → ℂ) (c : Space n → Space k) (u : Space n × ℂ → ℂ) :=
  c 0 = 0 ∧ (∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x) ∧
  ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ u y ∧ u y ≠ 0 ∧ f y = u y * (universal (c y.1)).eval y.2

theorem exercise_6_2_9 (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    (a : analyticOrderAt (fun w => f (0,w)) 0 = k) :
    ∃ (c : Space n → Space k), ∃ u, Prepared f c u ∧
      ∀ (b : Space n → Space k) v, Prepared f b v → b =ᶠ[𝓝 0] c ∧ v =ᶠ[𝓝 0] u := by
  have l : Tendsto (fun w : ℂ => ((0:Space n),w)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have g : AnalyticAt ℂ (fun w => f (0,w)) 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((l.eventually h).mono fun _ q => q.comp _ (by fun_prop))
  obtain ⟨p,ap,e⟩ := p169_l30 g a
  have hp := Complex.analyticAt_iff_eventually_differentiableAt.mp ap
  have t : ∀ᶠ y : Space n × ℂ in 𝓝 0, DifferentiableAt ℂ (fun y => p y.2) y ∧ p y.2 ≠ 0 :=
    (continuous_snd.continuousAt.eventually (hp.and e)).mono fun _ q =>
      ⟨q.1.comp _ differentiableAt_snd,q.2.1⟩
  let F (y : Space n × ℂ) := f y / p y.2
  obtain ⟨c,q,cz,dc,qz,dq⟩ := prepare_normalized
    (f := F) ((h.and t).mono fun _ m => by unfold F; simp only [div_eq_mul_inv]; exact m.1.mul (m.2.1.inv m.2.2))
    (e.mono fun _ m => (div_eq_iff m.1).mpr m.2)
  let u (y : Space n × ℂ) := q y * p y.2
  have uo : Prepared f c u := by
    refine ⟨cz,dc,?_⟩
    filter_upwards [t,dq,dq.self_of_nhds.1.continuousAt.eventually_ne
      (show q 0 ≠ 0 by rw [qz]; exact one_ne_zero)] with y m i j
    refine ⟨i.1.mul m.1,mul_ne_zero j m.2,?_⟩
    rw [(div_eq_iff m.2).mp i.2]
    unfold u; ring
  refine ⟨c,u,uo,?_⟩
  rintro b v ⟨bz,db,dv⟩
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (dv.and uo.2.2)
  have roots := p170_l18 (universal_distinguished k) rp
  have bc : Tendsto b (𝓝 0) (𝓝 0) := bz ▸ db.self_of_nhds.continuousAt.tendsto
  have cc : Tendsto c (𝓝 0) (𝓝 0) := cz ▸ dc.self_of_nhds.continuousAt.tendsto
  have eq : ∀ᶠ x in 𝓝 (0:Space n), b x = c x ∧ ∀ w ∈ ball (0:ℂ) r, v (x,w) = u (x,w) := by
    filter_upwards [bc.eventually roots,cc.eventually roots,ball_mem_nhds (0:Space n) rp]
      with x bx cx hx
    have j (w) (hw : w ∈ ball (0:ℂ) r) := s (show (x,w) ∈ ball (0:Space n × ℂ) r by
      rw [mem_ball,Prod.dist_eq]; exact max_lt hx hw)
    have dg : Differentiable ℂ (fun w : ℂ => (x,w)) := by fun_prop
    have m := theorem_6_2_3_unique (f := fun w => f (x,w)) (u := fun w => v (x,w))
      (v := fun w => u (x,w)) isOpen_ball ((universal_distinguished k).2.2.1 _ trivial).1
      ((universal_distinguished k).2.2.1 _ trivial).1 bx cx
      (fun w hw => ((j w hw).1.1.comp w (dg w)).differentiableWithinAt)
      (fun w hw => ((j w hw).2.1.comp w (dg w)).differentiableWithinAt)
      (fun w hw => (j w hw).1.2.1) (fun w hw => (j w hw).2.2.1)
      (fun w hw => (j w hw).1.2.2) (fun w hw => (j w hw).2.2.2)
    exact ⟨low_injective (add_left_cancel m.1),fun _ hw => m.2 hw⟩
  exact ⟨eq.mono fun _ m => m.1,
    ((continuous_fst.continuousAt.eventually eq).and
     (continuous_snd.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self rp)))).mono
      fun _ m => m.1.2 _ m.2⟩
abbrev PreparationOfGerms := @exercise_6_2_9

theorem theorem_6_2_3 (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    (a : analyticOrderAt (fun w => f (0,w)) 0 = k) :
    ∃ (s r : ℝ) (P : Space n → ℂ[X]) (u : Space n × ℂ → ℂ),
      0 < s ∧ 0 < r ∧ definition_6_2_2 (ball 0 s) k P ∧
      (∀ x ∈ ball (0:Space n) s, ∀ t ∈ (P x).roots, t ∈ ball (0:ℂ) r) ∧
      DifferentiableOn ℂ u (ball 0 s ×ˢ ball 0 r) ∧
      ∀ y ∈ ball (0:Space n) s ×ˢ ball (0:ℂ) r, u y ≠ 0 ∧ f y = u y * (P y.1).eval y.2 := by
  obtain ⟨c,u,⟨z,d,e⟩,_⟩ := exercise_6_2_9 h a
  obtain ⟨r,rp,j⟩ := Metric.mem_nhds_iff.mp e
  have cc : Tendsto c (𝓝 0) (𝓝 0) := z ▸ d.self_of_nhds.continuousAt.tendsto
  have p := universal_distinguished k
  obtain ⟨s,sp,t⟩ := Metric.mem_nhds_iff.mp (inter_mem d
    (inter_mem (cc.eventually (p170_l18 p rp)) (ball_mem_nhds (0:Space n) rp)))
  have m (y : Space n × ℂ) (b : y ∈ ball 0 s ×ˢ ball 0 r) := j (show y ∈ ball 0 r by
    rw [mem_ball,Prod.dist_eq]; exact max_lt (t b.1).2.2 b.2)
  refine ⟨s,r,universal ∘ c,u,sp,rp,⟨isOpen_ball,mem_ball_self sp,
    fun _ _ => p.2.2.1 _ trivial,by rw [comp_apply,z,p.2.2.2.1],?_⟩,
    fun _ i => (t i).2.1,fun _ i => (m _ i).1.differentiableWithinAt,fun _ i => (m _ i).2⟩
  intro i hi
  exact (p.2.2.2.2 i hi).comp (fun _ l => (t l).1.differentiableWithinAt)
    (fun _ _ => trivial)
abbrev WeierstrassPreparation := @theorem_6_2_3

theorem p172_l23 (h : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y)
    (a : analyticOrderAt (fun w => f (0,w)) 0 = k) :
    ∃ (s r : ℝ) (P : Space n → ℂ[X]) (u : Space n × ℂ → ℂ),
      0 < s ∧ 0 < r ∧ definition_6_2_2 (ball 0 s) k P ∧
      DifferentiableOn ℂ u (ball 0 s ×ˢ ball 0 r) ∧
      ∀ᶠ x in 𝓝 (0:Space n), (∀ t ∈ sphere (0:ℂ) r, (P x).eval t ≠ 0) ∧
        ∀ w ∈ ball (0:ℂ) r, u (x,w) ≠ 0 ∧ f (x,w) = u (x,w) * (P x).eval w ∧
          u (x,w) = contour r (fun t => f (x,t) / (P x).eval t / (t-w)) := by
  obtain ⟨s,r,P,u,sp,rp,wp,_,d,e⟩ := theorem_6_2_3 h a
  have y := half_pos rp
  have l := half_lt_self rp
  refine ⟨s,r/2,P,u,sp,y,wp,d.mono (Set.prod_mono Subset.rfl (ball_subset_ball l.le)),?_⟩
  filter_upwards [ball_mem_nhds (0:Space n) sp,p170_l18 wp y] with x hx roots
  have ne (t) (m : t ∈ sphere (0:ℂ) (r/2)) : (P x).eval t ≠ 0 := fun q =>
    (mem_ball.mp (roots t ((mem_roots (wp.2.2.1 x hx).1.ne_zero).mpr q))).ne (mem_sphere.mp m)
  have inside (t) (m : t ∈ closedBall (0:ℂ) (r/2)) :
      (x,t) ∈ ball (0:Space n) s ×ˢ ball (0:ℂ) r := ⟨hx,closedBall_subset_ball l m⟩
  have g : DiffContOnCl ℂ (fun t => u (x,t)) (ball 0 (r/2)) := by
    refine ⟨d.comp (by fun_prop : DifferentiableOn ℂ (fun t : ℂ => (x,t)) _) (fun _ m =>
      inside _ (ball_subset_closedBall m)),?_⟩
    rw [closure_ball _ y.ne']
    exact d.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn fun _ m => inside _ m
  refine ⟨ne,fun w m => ⟨(e _ (inside _ (ball_subset_closedBall m))).1,
    (e _ (inside _ (ball_subset_closedBall m))).2,?_⟩⟩
  rw [Chapter00.p011_l04 g m,contour]
  congr 1
  apply circleIntegral.integral_congr y.le
  intro t ht
  dsimp only
  rw [(e _ (inside _ (sphere_subset_closedBall ht))).2,mul_div_cancel_right₀ _ (ne t ht)]
abbrev PreparedUnitCauchyFormula := @p172_l23

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
