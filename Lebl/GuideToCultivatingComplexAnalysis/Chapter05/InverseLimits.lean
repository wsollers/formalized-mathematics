import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Primitives

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {U V : Set ℂ} {f g : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {a c p : ℂ} {R : ℝ}

-- A large derivative forces the image to contain a large disc. Apply this
-- both to logarithms of injections and to lifts of maps omitting two values.
lemma omissionBound {B : ℝ} (o : IsOpen V) (d : Holomorphic g V) (b₀ : 0 ≤ B)
    (j : ∀ q ∈ V, ∃ w, dist w (g q) ≤ B ∧ w ∉ g '' V)
    (h : 0 < R) (s : closedBall c R ⊆ V) :
    R * ‖deriv g c‖ ≤ 16 * B := by
  by_contra! large
  let W := fun z => (R-dist z c)*‖deriv g z‖
  have C : ContinuousOn W (closedBall c R) :=
    (continuous_const.sub (continuous_id'.dist continuous_const)).continuousOn.mul
      (show ContinuousOn (deriv g) (closedBall c R) from fun z hz =>
        (analytic o d z (s hz)).deriv.continuousAt.continuousWithinAt).norm
  obtain ⟨q,hq,m⟩ := (isCompact_closedBall c R).exists_isMaxOn
    ⟨c,mem_closedBall_self h.le⟩ C
  let r := (R-dist q c)/4
  let D := ‖deriv g q‖
  have M : 16*B < 4*r*D := by
    have v : W c ≤ W q := m (mem_closedBall_self h.le)
    simp only [W,dist_self,sub_zero] at v
    unfold r D
    linarith
  have r₀ : 0 < r := by
    by_contra! t
    linarith [mul_nonpos_of_nonpos_of_nonneg t (show 0 ≤ D from norm_nonneg _)]
  have D₀ : 0 < D := lt_of_le_of_ne (norm_nonneg _) fun l => by
    rw [← l,mul_zero] at M
    exact (by positivity : 0 ≤ 16*B).not_gt M
  have inside (z) (hz : z ∈ closedBall q (2*r)) : z ∈ closedBall c R := by
    rw [mem_closedBall] at hz ⊢
    unfold r at hz r₀
    linarith [dist_triangle z q c]
  have bound (z) (hz : z ∈ closedBall q (2*r)) : ‖deriv g z‖ ≤ 2*D := by
    have l : W z ≤ W q := m (inside z hz)
    have t : 2*r ≤ R-dist z c := by
      have v := mem_closedBall.mp hz
      unfold r at v ⊢
      linarith [dist_triangle z q c]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*r)
    refine (mul_le_mul_of_nonneg_right t (norm_nonneg _)).trans (l.trans_eq ?_)
    unfold W r D; ring
  have b (z) (hz : z ∈ ball q r) : ‖deriv (deriv g) z‖ ≤ 2*D/r := by
    have K : closedBall z r ⊆ closedBall q (2*r) := by
      intro w hw
      rw [mem_closedBall]
      linarith [dist_triangle w z q,mem_closedBall.mp hw,mem_ball.mp hz]
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le r₀ ?_ fun w hw =>
      bound w (K (sphere_subset_closedBall hw))
    exact DifferentiableOn.diffContOnCl fun w hw =>
      (analytic o d w (s (inside w (K (closure_ball_subset_closedBall hw))))).deriv.differentiableAt.differentiableWithinAt
  have u : ball q r ⊆ V := fun z hz => s (inside z
    (mem_closedBall.mpr (by linarith [mem_ball.mp hz])))
  have E := (exercise_5_5_4 isOpen_ball (fun z hz => d z (u hz))
    (by positivity : 0 < 2*D/r) b (half_pos r₀) (closedBall_subset_ball (half_lt_self r₀))
    (show 2*D/r/2*(r/2) < D by field_simp; linarith)).2
  obtain ⟨w,dw,n⟩ := j q (s hq)
  have Y : w ∈ ball (g q) (D*(r/2) - 2*D/r/2*(r/2)^2) := by
    rw [mem_ball,
      show D*(r/2)-2*D/r/2*(r/2)^2 = D*r/4 by field_simp; ring]
    linarith
  obtain ⟨x,hx,e⟩ := E Y
  exact n ⟨x,u (ball_subset_ball (half_lt_self r₀).le hx),e⟩

private lemma logDerivativeBound (o : IsOpen V) (d : Holomorphic g V)
    (j : InjOn (exp ∘ g) V) (h : 0 < R) (s : closedBall c R ⊆ V) :
    R * ‖deriv g c‖ ≤ 16 * ‖τ‖ := by
  refine omissionBound o d (norm_nonneg _) ?_ h s
  intro q hq
  refine ⟨g q + τ,by rw [dist_eq_norm,add_sub_cancel_left],?_⟩
  rintro ⟨x,hx,e⟩
  have t : x = q := j hx hq (by
    simp only [Function.comp_apply,e,exp_add,show exp τ = 1 from exp_two_pi_mul_I,mul_one])
  subst x
  exact tau_ne (add_left_cancel (e.symm.trans (add_zero _).symm))

private lemma relativeMove (d : Holomorphic g (ball c (3*R))) (i : InjOn g (ball c (3*R)))
    (h : 0 < R) (b : a ∈ ball c R) (m : (16*‖τ‖/R)*dist a c < 1/4)
    (u : ∀ z ∈ ball c (3*R), g z ≠ p) : dist (g c) (g a) ≤ dist (g a) p/2 := by
  have H := exercise_4_3_1_a isOpen_ball
    (show StarLike (ball c (3*R)) from
      ⟨c,mem_ball_self (by positivity),(convex_ball _ _).starConvex (mem_ball_self (by positivity))⟩)
  obtain ⟨L,D,E⟩ := corollary_4_3_4 H (fun z => g z-p)
    (fun z hz => (d z hz).sub_const _) (fun z hz => sub_ne_zero.mpr (u z hz))
  have J : InjOn (exp ∘ L) (ball c (3*R)) := by
    intro x hx y hy e
    apply i hx hy
    have j : g x-p = g y-p := (E hx).symm.trans (e.trans (E hy))
    simpa only [sub_add_cancel] using congrArg (· + p) j
  have S : ball c R ⊆ ball c (3*R) := ball_subset_ball (by linarith)
  have B (z) (hz : z ∈ ball c R) : ‖deriv L z‖ ≤ 16*‖τ‖/R := by
    rw [le_div_iff₀ h,mul_comm]
    refine logDerivativeBound isOpen_ball D J h ?_
    intro w hw
    exact mem_ball.mpr (by linarith [dist_triangle w z c,mem_closedBall.mp hw,mem_ball.mp hz])
  have K : ‖L c-L a‖ < 1/4 := by
    have v := (convex_ball c R).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := L) (fun z hz => D z (S hz)) B b (mem_ball_self h)
    rw [← dist_eq_norm c a,dist_comm c a] at v
    exact v.trans_lt m
  have A : exp (L c-L a) - 1 = (g c-g a)/(g a-p) := by
    have e₁ : exp (L c) = g c-p := E (S (mem_ball_self h))
    have e₂ : exp (L a) = g a-p := E (S b)
    rw [exp_sub,e₁,e₂]
    field_simp [sub_ne_zero.mpr (u a (S b))]
    <;> ring
  have Z := Complex.norm_exp_sub_one_le (show ‖L c-L a‖ ≤ 1 by linarith)
  rw [A,norm_div] at Z
  rw [dist_eq_norm,dist_eq_norm]
  have N := norm_pos_iff.mpr (sub_ne_zero.mpr (u a (S b)))
  exact ((div_le_iff₀ N).mp (show ‖g c-g a‖/‖g a-p‖ ≤ 1/2 by linarith)).trans_eq (by ring)

private lemma compactLift (o : PlaneDomain U) (v : PlaneDomain V)
    (b : ∀ n, BijOn (F n) U V) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (n : ¬∃ w, ∀ z ∈ U, f z = w)
    (hc : c ∈ closure (f '' U)) (cv : c ∈ V) : c ∈ f '' U := by
  obtain ⟨p,hp,e⟩ : ∃ p ∈ U, f p ≠ c := by
    by_contra! j
    exact n ⟨c,j⟩
  have P (z) (hz : z ∈ U) : Tendsto (fun i => F i z) atTop (𝓝 (f z)) :=
    (l {z} (singleton_subset_iff.mpr hz) (isCompact_singleton)).tendsto_at (mem_singleton _)
  obtain ⟨r,h,s⟩ := Metric.mem_nhds_iff.mp (v.1.mem_nhds cv)
  let R := min r (dist (f p) c)/4
  have hR : 0 < R := by unfold R; exact div_pos (lt_min h (dist_pos.mpr e)) (by norm_num)
  have S : ball c (3*R) ⊆ V := (ball_subset_ball (by
    unfold R; linarith [min_le_left r (dist (f p) c)])).trans s
  let T := {z | dist z c < R ∧ (16*‖τ‖/R)*dist z c < 1/4}
  have O : IsOpen T :=
    (isOpen_lt (continuous_id'.dist continuous_const) continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_id'.dist continuous_const)) continuous_const)
  obtain ⟨_,ht,x,hx,rfl⟩ := mem_closure_iff_nhds.mp hc T (O.mem_nhds (by simp [T,hR]))
  let K := closedBall x (dist x p/2) ∩ ⋂ q ∈ Uᶜ, closedBall x (dist x q/2)
  have C : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closedBall)
  have k : K ⊆ U := by
    intro z hz
    by_contra u
    have h₀ := mem_closedBall.mp (mem_iInter₂.mp hz.2 z u)
    rw [dist_comm z x] at h₀
    exact u ((dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := z)] : dist x z = 0)) ▸ hx)
  have L : ∀ᶠ i in atTop, ∃ z ∈ K, F i z = c := by
    have A : 3*R < dist (f p) c := by
      unfold R
      linarith [min_le_right r (dist (f p) c),dist_pos.mpr e]
    filter_upwards [(P x hx).eventually (O.mem_nhds ht),
      ((P p hp).dist tendsto_const_nhds).eventually (lt_mem_nhds A)] with i hi pi
    have B := (theorem_5_6_3 o.1 (d i) (b i).injOn).2.2
    rw [(b i).image_eq] at B
    obtain ⟨g,j,G⟩ := B.2.2
    have J : InjOn g (ball c (3*R)) := fun z hz w hw m =>
      (j.2 (S hz)).symm.trans ((congrArg (F i) m).trans (j.2 (S hw)))
    have X (q : ℂ) (e : ∀ z ∈ ball c (3*R), g z ≠ q) : g c ∈ closedBall x (dist x q/2) := by
      have a := relativeMove (fun z hz => G z (S hz)) J hR (a := F i x) hi.1 hi.2 e
      rw [j.1 hx] at a
      exact mem_closedBall.mpr a
    refine ⟨g c,⟨X p ?_,mem_iInter₂.mpr fun q hq => X q ?_⟩,j.2 cv⟩
    · intro z hz u
      rw [← u,j.2 (S hz)] at pi
      exact pi.not_ge (mem_ball.mp hz).le
    intro z hz u
    exact hq (u ▸ (j.1.mapsTo (b i).surjOn (S hz)))
  have M : c ∈ closure (f '' K) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨i,⟨z,hz,ez⟩,m⟩ := (L.and (Metric.tendstoUniformlyOn_iff.mp (l K k C) ε hε)).exists
    exact ⟨_,mem_image_of_mem f hz,by rw [dist_comm,← ez]; exact m z hz⟩
  rw [(C.image_of_continuousOn ((proposition_2_1_3 (limitHolo o.1 d l)).mono k)).isClosed.closure_eq] at M
  exact image_mono k M

theorem exercise_5_6_3 (o : PlaneDomain U) (v : PlaneDomain V)
    (b : ∀ n, BijOn (F n) U V) (d : ∀ n, Holomorphic (F n) U)
    (l : CompactLimit F f U) (n : ¬∃ w, ∀ z ∈ U, f z = w) :
    f '' U = V ∧ CompactLimit (fun i => Function.invFunOn (F i) U) (Function.invFunOn f U) V := by
  have D := limitHolo o.1 d l
  have j := (corollary_5_4_9 o.1 o.2.isPreconnected d l fun i => (b i).injOn).resolve_right n
  have S : f '' U ⊆ V := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,y,hy,e⟩ := (nearbyRoots o.1 o.2.isPreconnected d l hx rfl
      (fun k => n ⟨_,k⟩) univ_mem).exists
    exact e ▸ (b i).mapsTo hy.1
  have t : f '' U = V := by
    obtain ⟨x,hx⟩ := o.2.nonempty
    exact Subset.antisymm S (v.2.isPreconnected.subset_of_closure_inter_subset
      (injectiveOpen o.1 D j) ⟨_,S (mem_image_of_mem f hx),mem_image_of_mem f hx⟩
      fun _ h => compactLift o v b d l n h.1 h.2)
  have B : BijOn f U V := t ▸ j.bijOn_image
  let g := Function.invFunOn f U
  have J : InvOn g f U V := B.invOn_invFunOn
  have C := exercise_5_5_1 o.1 D B J
  refine ⟨t,(tendstoLocallyUniformlyOn_iff_forall_isCompact v.1).mp
    (Metric.tendstoLocallyUniformlyOn_iff.mpr ?_)⟩
  intro ε hε y hy
  let x := g y
  have hx : x ∈ U := J.1.mapsTo B.surjOn hy
  obtain ⟨r,h,s⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (o.1.mem_nhds hx) (ball_mem_nhds x (half_pos hε)))
  have m := s.trans inter_subset_left
  have W (z) (hz : z ∈ sphere x r) : f z-y ≠ 0 := sub_ne_zero.mpr fun u => by
    have q : z = x := j (m (sphere_subset_closedBall hz)) hx (u.trans (J.2 hy).symm)
    rw [q,mem_sphere,dist_self] at hz
    exact h.ne hz
  have A : Holomorphic (fun z => f z-y) U := fun z hz => (D z hz).sub_const _
  obtain ⟨δ,H,M⟩ := lowerNorm (isCompact_sphere _ _)
    ((proposition_2_1_3 A).mono (sphere_subset_closedBall.trans m)) W
  refine ⟨V ∩ (ball y (δ/2) ∩ g ⁻¹' ball x (ε/2)),inter_mem self_mem_nhdsWithin
    (inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos H)))
      (C y hy (ball_mem_nhds _ (half_pos hε)))),?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (l _ (sphere_subset_closedBall.trans m) (isCompact_sphere _ _)) (δ/2) (half_pos H)] with i hi
  intro w hw
  have R := strictDisc o.1 h m A
    (show Holomorphic (fun z => F i z-w) U from fun z hz => (d i z hz).sub_const _) (by
      intro z hz
      rw [show f z-y-(F i z-w) = (f z-F i z)+(w-y) by ring]
      refine (norm_add_le _ _).trans_lt ?_
      rw [← dist_eq_norm,← dist_eq_norm]
      linarith [hi z hz,mem_ball.mp hw.2.1,M z hz])
  have u : SimpleZero (fun z => f z-y) x := by
    have a := exercise_5_6_1_hint (analytic o.1 D x hx) (lemma_5_6_1 o.1 D j x hx)
    rw [show f x = y from J.2 hy] at a
    exact a
  have e := countOnly (mem_ball_self h)
    (fun z hz => analytic o.1 A z (m (ball_subset_closedBall hz))) u
    (fun z hz l => j (m (ball_subset_closedBall hz)) hx ((sub_eq_zero.mp l).trans (J.2 hy).symm))
  obtain ⟨z,hz,k⟩ := countExists
    (f := fun z => F i z-w) (V := ball x r)
    (fun z hz => (analytic o.1 (d i) z (m (ball_subset_closedBall hz))).sub analyticAt_const)
    (by rw [← R,e]; norm_num)
  have K := s (ball_subset_closedBall hz)
  have G : Function.invFunOn (F i) U w = z := by
    rw [← sub_eq_zero.mp k]
    exact (b i).invOn_invFunOn.1 K.1
  rw [G]
  exact (dist_triangle _ x _).trans_lt (by
    rw [dist_comm x z]
    linarith [mem_ball.mp (show g w ∈ ball x (ε/2) from hw.2.2),mem_ball.mp K.2])
abbrev BiholomorphicLimit := @exercise_5_6_3

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
