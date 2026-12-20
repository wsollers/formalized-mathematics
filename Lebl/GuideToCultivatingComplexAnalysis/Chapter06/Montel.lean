import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Ascoli
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Hurwitz
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Rigidity

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex Topology Chapter01 Chapter02 Chapter03 Chapter05
open scoped Topology

variable {U K : Set ℂ} {S : Set (ℂ → ℂ)} {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {p : ℂ}

def definition_6_2_1 (S : Set (ℂ → ℂ)) (U : Set ℂ) :=
  IsOpen U ∧ (∀ f ∈ S, Holomorphic f U) ∧
    ∀ F : ℕ → ℂ → ℂ, (∀ n, F n ∈ S) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g, CompactLimit (F ∘ σ) g U
abbrev NormalFamily := definition_6_2_1

def p154_l06 (S : Set (ℂ → ℂ)) (U : Set ℂ) :=
  ∀ x ∈ U, ∃ r > (0:ℝ), ball x r ⊆ U ∧ ∃ M > (0:ℝ), ∀ f ∈ S, ∀ z ∈ ball x r, ‖f z‖ ≤ M
abbrev LocalBound := p154_l06

lemma pointLimit (l : CompactLimit F f U) (hp : p ∈ U) :
    Tendsto (fun n => F n p) atTop (𝓝 (f p)) :=
  (l {p} (singleton_subset_iff.mpr hp) isCompact_singleton).tendsto_at (mem_singleton p)

lemma derivativeLimit (o : IsOpen U) (d : ∀ n, Holomorphic (F n) U) (l : CompactLimit F f U) :
    CompactLimit (fun n => deriv (F n)) (deriv f) U := by
  simpa only [iteratedDeriv_one] using
    (theorem_3_4_5 o l fun n => (p027_l15 o).mp (d n)).2 1

theorem p154_l22 (b : LocalBound S U) (hp : p ∈ U) :
    ∃ M > (0:ℝ), ∀ f ∈ S, ‖f p‖ ≤ M := by
  obtain ⟨r,h,_,M,m,k⟩ := b p hp
  exact ⟨M,m,fun f hf => k f hf _ (mem_ball_self h)⟩
abbrev LocalBoundAtPoint := @p154_l22

theorem p154_l24 {r M : ℝ} (h : 0 < r) (m : 0 < M) (d : Holomorphic f (ball p r))
    (b : ∀ z ∈ ball p r, ‖f z‖ ≤ M) (z) (hz : z ∈ ball p (r/2)) :
    ‖deriv f z‖ ≤ 4*M/r ∧ ‖f z-f p‖ ≤ 4*M/r*‖z-p‖ := by
  have a (w) (hw : w ∈ ball p (r/2)) : ‖deriv f w‖ ≤ 4*M/r := by
    have s : closedBall w (r/2) ⊆ ball p r := by
      intro x hx
      exact mem_ball.mpr (by linarith [dist_triangle x w p,mem_closedBall.mp hx,mem_ball.mp hw])
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos h)
      (DifferentiableOn.diffContOnCl fun x hx =>
        (d x (s (closure_ball_subset_closedBall hx))).differentiableWithinAt)
      (fun x hx => b x (s (sphere_subset_closedBall hx)))).trans ?_
    field_simp; linarith
  exact ⟨a z hz,(convex_ball p (r/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (d w (ball_subset_ball (half_lt_self h).le hw)).hasDerivAt.hasDerivWithinAt)
    a (mem_ball_self (half_pos h)) hz⟩
abbrev InteriorDerivativeAndOscillation := @p154_l24

theorem p154_l93 (d : ∀ f ∈ S, Holomorphic f U) (b : LocalBound S U) :
    Equicontinuous fun i : S => fun x : U => i.val x := by
  intro x
  obtain ⟨r,h,s,M,m,k⟩ := b x x.property
  apply Metric.equicontinuousAt_of_continuity_modulus (fun y : U => (4*M/r)*dist y x)
  · simpa using ((continuous_id.continuousAt (x := x)).tendsto.dist
      (tendsto_const_nhds (x := x))).const_mul (4*M/r)
  filter_upwards [ball_mem_nhds x (half_pos h)] with y hy i
  rw [dist_comm,dist_eq_norm]
  change ‖i.val y-i.val x‖ ≤ 4*M/r*dist y.val x.val
  rw [dist_eq_norm]
  exact (p154_l24 h m (fun z hz => d i i.property z (s hz)) (k i i.property) y.val hy).2
abbrev LocallyBoundedEquicontinuous := @p154_l93

theorem p153_l39 (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U)
    {M : ℝ} (b : ∀ f ∈ S, ∀ x ∈ U, ‖deriv f x‖ ≤ M) :
    Equicontinuous fun i : S => fun x : U => i.val x := by
  intro x
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds x.property)
  apply Metric.equicontinuousAt_of_continuity_modulus (fun y : U => M*dist y x)
  · simpa using ((continuous_id.continuousAt (x := x)).tendsto.dist
      (tendsto_const_nhds (x := x))).const_mul M
  filter_upwards [ball_mem_nhds x h] with y hy i
  rw [dist_comm,dist_eq_norm]
  change ‖i.val y - i.val x‖ ≤ M * dist y.val x.val
  rw [dist_eq_norm]
  exact (convex_ball x.val r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (d i i.property _ (s hw)).hasDerivAt.hasDerivWithinAt)
    (fun w hw => b i i.property _ (s hw)) (mem_ball_self h) hy
abbrev DerivativeBoundGivesModulus := @p153_l39

theorem p153_l40 (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U)
    {M : ℝ} (b : ∀ f ∈ S, ∀ z ∈ U, ‖f z‖ ≤ M) :
    Equicontinuous fun i : S => fun x : U => i.val x := by
  apply p154_l93 d
  intro x hx
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  exact ⟨r,h,s,|M|+1,by positivity,fun f hf z hz =>
    (b f hf z (s hz)).trans (by linarith [le_abs_self M])⟩
abbrev JointBoundGivesModulus := @p153_l40

theorem theorem_6_2_2 (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U) (b : LocalBound S U) :
    NormalFamily S U := by
  refine ⟨o,d,fun F h => corollary_6_1_8 o ?_
    ((p154_l93 d b).comp fun n => (⟨F n,h n⟩ : S))⟩
  intro x
  obtain ⟨M,_,m⟩ := p154_l22 b x.property
  exact ⟨M,fun n => m _ (h n)⟩
abbrev Montel := @theorem_6_2_2

lemma boundedNormal (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U)
    {M : ℝ} (b : ∀ f ∈ S, ∀ z ∈ U, ‖f z‖ ≤ M) : NormalFamily S U := by
  apply theorem_6_2_2 o d
  intro x hx
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds hx)
  exact ⟨r,h,s,|M|+1,by positivity,fun f hf z hz =>
    (b f hf z (s hz)).trans (by linarith [le_abs_self M])⟩

theorem exercise_6_2_2 (o : IsOpen U) :
    LocalBound S U ↔ ∀ K ⊆ U, IsCompact K → ∃ M > (0:ℝ), ∀ f ∈ S, ∀ z ∈ K, ‖f z‖ ≤ M := by
  constructor
  · intro b K s c
    choose r h _ M m k using fun x : K => b x (s x.property)
    obtain ⟨T,t⟩ := c.elim_finite_subcover (fun x : K => ball x.val (r x)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (h _)⟩)
    obtain ⟨L,l⟩ := (T.finite_toSet.image M).bddAbove
    refine ⟨|L|+1,by positivity,fun f hf z hz => ?_⟩
    obtain ⟨x,hx,a⟩ := mem_iUnion₂.mp (t hz)
    exact (k x f hf z a).trans ((l (mem_image_of_mem M hx)).trans (by linarith [le_abs_self L]))
  intro b x hx
  obtain ⟨r,h,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hx)
  obtain ⟨M,m,k⟩ := b _ s (isCompact_closedBall ..)
  exact ⟨r,h,ball_subset_closedBall.trans s,M,m,fun f hf z hz => k f hf z (ball_subset_closedBall hz)⟩
abbrev CompactBoundsIffLocal := @exercise_6_2_2

theorem p154_l25 (o : IsOpen U) (b : LocalBound S U) (hp : p ∈ U) :
    ∃ r > (0:ℝ), closedBall p r ⊆ U ∧ ∃ M > (0:ℝ),
      ∀ f ∈ S, ∀ z ∈ closedBall p r, ‖f z‖ ≤ M := by
  obtain ⟨r,h,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  exact ⟨r,h,s,(exercise_6_2_2 o).mp b _ s (isCompact_closedBall ..)⟩
abbrev BoundUpToTheCircle := @p154_l25

theorem exercise_6_2_1 (h : NormalFamily S U) : LocalBound S U := by
  apply (exercise_6_2_2 h.1).mpr
  intro K s c
  by_contra! n
  choose F hF z hz b using fun i : ℕ => n ((i:ℝ)+1) (by positivity)
  obtain ⟨σ,t,g,l⟩ := h.2.2 F hF
  obtain ⟨M,m⟩ := exercise_6_1_2 (F := fun n (x : K) => F (σ n) x)
    (fun i => by
      obtain ⟨A,a⟩ := c.exists_bound_of_continuousOn
        ((proposition_2_1_3 (h.2.1 _ (hF (σ i)))).mono s)
      exact ⟨A,fun x => a _ x.property⟩)
    (tendstoUniformlyOn_iff_restrict.mp (l K s c))
  obtain ⟨j,w⟩ := ((tendsto_natCast_atTop_atTop.comp t.tendsto_atTop).eventually
    (eventually_gt_atTop M)).exists
  have v : M < (σ j:ℝ) := w
  linarith [b (σ j),show ‖F (σ j) (z (σ j))‖ ≤ M from m j ⟨_,hz (σ j)⟩]
abbrev NormalImpliesLocalBound := @exercise_6_2_1

theorem p154_l08 (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U) :
    let G : S → C(U,ℂ) := fun i => ⟨_,(proposition_2_1_3 (d i i.property)).restrict⟩
    NormalFamily S U ↔ IsCompact (closure (range G)) := by
  classical
  intro G
  letI := o.locallyCompactSpace
  constructor
  · intro h
    have b := exercise_6_2_1 h
    have q : Equicontinuous (fun i : range G => (i.val : U → ℂ)) := by
      choose j hj using fun i : range G => i.property
      have e : Equicontinuous (fun n => (G n : U → ℂ)) := p154_l93 d b
      simpa only [Function.comp_def,hj] using e.comp j
    have c : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact (α := U) (β := ℂ)) := by
      refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding,?_⟩
      rw [ContinuousMap.range_toUniformOnFunIsCompact]
      exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := {K : Set U | IsCompact K})
      (F := fun g : C(U,ℂ) => (g : U → ℂ)) (fun _ a => a) c
      (fun K _ => q.equicontinuousOn K) ?_
    intro _ _ x _
    obtain ⟨M,_,m⟩ := p154_l22 b x.property
    refine ⟨_,isCompact_closedBall (0:ℂ) M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mem_closedBall_zero_iff.mpr (m _ i.property)
  intro c
  refine ⟨o,d,fun F h => ?_⟩
  obtain ⟨g,_,σ,t,l⟩ := c.tendsto_subseq (x := fun n => G ⟨F n,h n⟩)
    fun _ => subset_closure (mem_range_self _)
  refine ⟨σ,t,fun x => if hx : x ∈ U then g ⟨x,hx⟩ else 0,?_⟩
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa [G,Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp l
abbrev RelativeCompactness := @p154_l08

theorem p154_l09 (o : IsOpen U) (d : ∀ f ∈ S, Holomorphic f U) :
    let G : S → C(U,ℂ) := fun i => ⟨_,(proposition_2_1_3 (d i i.property)).restrict⟩
    ∀ g ∈ closure (range G), ∃ f, Holomorphic f U ∧ ∀ x : U, f x = g x := by
  classical
  intro G g hg
  letI := o.locallyCompactSpace
  obtain ⟨u,m,t⟩ := mem_closure_iff_seq_limit.mp hg
  choose F h using m
  let f := fun x => if hx : x ∈ U then g ⟨x,hx⟩ else 0
  have l : CompactLimit (fun n => (F n).val) f U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have j : Tendsto (fun n => G (F n)) atTop (𝓝 g) := by simpa only [h] using t
    simpa [G,f,Function.comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp j
  exact ⟨f,limitHolo o (fun n => d _ (F n).property) l,by simp [f]⟩
abbrev HolomorphicCompactOpenClosure := @p154_l09

theorem exercise_6_2_3 (u : PlaneDomain U) (d : ∀ n, Holomorphic (F n) U)
    (b : LocalBound (range F) U) {E : Set ℂ} (s : E ⊆ U) (hp : p ∈ U) (a : AccPt p (𝓟 E))
    (t : ∀ z ∈ E, ∃ w, Tendsto (fun n => F n z) atTop (𝓝 w)) :
    ∃ g, Holomorphic g U ∧ CompactLimit F g U := by
  have h := theorem_6_2_2 u.1 (S := range F) (by rintro _ ⟨i,rfl⟩; exact d i) b
  obtain ⟨σ,m,g,l⟩ := h.2.2 F mem_range_self
  have dg := limitHolo u.1 (fun i => d (σ i)) l
  refine ⟨g,dg,fun K k c => Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  by_contra j
  obtain ⟨v,vt,vb⟩ := exists_seq_forall_of_frequently (not_eventually.mp j)
  obtain ⟨τ,r,f,w⟩ := h.2.2 (F ∘ v) (fun i => mem_range_self _)
  have df := limitHolo u.1 (fun i => d (v (τ i))) w
  have eq : EqOn g f U := by
    apply (analytic u.1 dg).eqOn_of_preconnected_of_frequently_eq (analytic u.1 df)
      u.2.isPreconnected hp
    apply (accPt_iff_frequently_nhdsNE.mp a).mono
    intro z hz
    obtain ⟨y,q⟩ := t z hz
    exact (tendsto_nhds_unique (pointLimit l (s hz)) (q.comp m.tendsto_atTop)).trans
      (tendsto_nhds_unique (q.comp (vt.comp r.tendsto_atTop)) (pointLimit w (s hz)))
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp (w K k c) ε e).exists
  exact vb (τ i) fun z hz => by rw [eq (k hz)]; exact hi z hz
abbrev Vitali := @exercise_6_2_3

theorem exercise_6_2_4 (h : NormalFamily S U) : NormalFamily (deriv '' S) U := by
  refine ⟨h.1,?_,fun F a => ?_⟩
  · rintro _ ⟨g,hg,rfl⟩ z hz
    exact (analytic h.1 (h.2.1 g hg) z hz).deriv.differentiableAt
  choose G b k using a
  obtain ⟨σ,s,g,l⟩ := h.2.2 G b
  exact ⟨σ,s,deriv g,by simpa [Function.comp_def,k] using derivativeLimit (F := G ∘ σ) h.1 (fun n => h.2.1 _ (b (σ n))) l⟩
abbrev DerivativeFamily := @exercise_6_2_4

theorem exercise_6_2_5_a : ∃ S : Set (ℂ → ℂ), (∀ f ∈ S, Holomorphic f univ) ∧
    NormalFamily (deriv '' S) univ ∧ ¬NormalFamily S univ := by
  let S := range fun c : ℂ => fun _ : ℂ => c
  have d : ∀ f ∈ S, Holomorphic f univ := by
    rintro _ ⟨c,rfl⟩ _ _
    exact differentiableAt_const _
  refine ⟨S,d,boundedNormal isOpen_univ ?_ (M := 0) ?_,?_⟩
  · rintro _ ⟨_,⟨c,rfl⟩,rfl⟩ x _
    simpa using (differentiableAt_const (0:ℂ) (𝕜 := ℂ) (x := x))
  · rintro _ ⟨_,⟨c,rfl⟩,rfl⟩ _ _
    simp
  intro h
  obtain ⟨M,m,k⟩ := p154_l22 (exercise_6_2_1 h) (mem_univ 0)
  have q := k _ (mem_range_self ((M+1 : ℝ):ℂ))
  change ‖((M+1:ℝ):ℂ)‖ ≤ M at q
  rw [norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ M+1)] at q
  linarith
abbrev UnboundedAdditiveConstants := exercise_6_2_5_a

theorem exercise_6_2_5_b (d : ∀ f ∈ S, Holomorphic f U) (h : NormalFamily (deriv '' S) U)
    (a : ∀ z ∈ U, ∃ M : ℝ, ∀ f ∈ S, ‖f z‖ ≤ M) : NormalFamily S U := by
  apply theorem_6_2_2 h.1 d
  intro z hz
  obtain ⟨B,b⟩ := a z hz
  obtain ⟨r,t,s,M,m,k⟩ := exercise_6_2_1 h z hz
  refine ⟨r,t,s,M*r+|B|,by positivity,fun f hf w hw => ?_⟩
  have e := (convex_ball z r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (d f hf x (s hx)).hasDerivAt.hasDerivWithinAt)
    (k _ (mem_image_of_mem _ hf)) (mem_ball_self t) hw
  have p : ‖w-z‖ < r := by simpa [mem_ball,dist_eq_norm] using hw
  nlinarith [b f hf,le_abs_self B,norm_sub_norm_le (f w) (f z)]
abbrev PointBoundsAnchorDerivatives := @exercise_6_2_5_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
