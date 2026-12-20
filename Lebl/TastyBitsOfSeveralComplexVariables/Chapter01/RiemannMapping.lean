import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Automorphisms
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.NormalFamilies
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Rank
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IsLUB

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Metric Complex
open scoped Topology ComplexConjugate
local notation "D" => ball (0 : ℂ) 1
variable {U : Set ℂ} {a b : ℂ} {f : ℂ → ℂ}

private structure Embeds (U : Set ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f U
  maps : MapsTo f U D
  inj : InjOn f U

private lemma shift_embeds (ha : a ∈ D) : Embeds D (p039_l44 a) := by
  have h (z) (hz : z ∈ D) := disc_shift (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hz)
  refine ⟨?_,fun _ hz => mem_ball_zero_iff.mpr (h _ hz).2.1,?_⟩
  · unfold p039_l44
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) (fun _ hz => (h _ hz).1)
  · intro x hx y hy e
    exact (h _ hx).2.2.symm.trans ((congrArg (p039_l44 a) e).trans (h _ hy).2.2)

private lemma normalized (hf : Embeds U f) (ha : a ∈ U) :
    Embeds U (p039_l44 (f a) ∘ f) ∧ (p039_l44 (f a) ∘ f) a = 0 := by
  have hs := shift_embeds (hf.maps ha)
  exact ⟨⟨hs.diff.comp hf.diff hf.maps,hs.maps.comp hf.maps,hs.inj.comp hf.inj hf.maps⟩,
    by simp [p039_l44]⟩

-- If the limit identifies x and y, a zero of f(·)-f(y) near x must
-- persist for the approximants. Choose the testing circle away from y.
private lemma limit_inj (hu : Chapter00.p006_l08 U) {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, Embeds U (F n)) (ht : TendstoLocallyUniformlyOn F f atTop U)
    (hf : DifferentiableOn ℂ f U) (ha : a ∈ U) (hb : b ∈ U) (hn : f a ≠ f b) :
    InjOn f U := by
  intro x hx y hy he
  by_contra hxy
  have A := hf.analyticOnNhd hu.1
  rcases (A x hx).eventually_eq_or_eventually_ne (analyticAt_const (v := f y)) with e|e
  · have h := A.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
      hu.2.isPreconnected hx e
    exact hn ((h ha).trans (h hb).symm)
  obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hu.1.mem_nhds hx) (inter_mem hW (isOpen_compl_singleton.mem_nhds hxy)))
  have sub : closedBall x r ⊆ U := fun _ h => (hs h).1
  obtain ⟨d,hd,hmin⟩ := min_circle hr (h := fun z => f z - f y)
    ((hf.continuousOn.mono (sphere_subset_closedBall.trans sub)).sub continuousOn_const)
    (fun z hz => sub_ne_zero.mpr (hw ⟨(hs (sphere_subset_closedBall hz)).2.1,
      fun h => by change z = x at h; simp [mem_sphere,h,hr.ne] at hz⟩))
  have hc := (tendstoLocallyUniformlyOn_iff_forall_isCompact hu.1).mp ht
    _ (insert_subset hy sub) ((isCompact_closedBall x r).insert y)
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp hc (d/2) (half_pos hd)).exists
  have bound (z) (hz : z ∈ closedBall x r) :
      ‖(f z - f y) - (F k z - F k y)‖ < d := by
    rw [sub_sub_sub_comm]
    have h₁ := hk _ (mem_insert_of_mem _ hz)
    have h₂ := hk _ (mem_insert _ _)
    rw [dist_eq_norm_sub] at h₁ h₂
    exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨z,hz,hz'⟩ := zero_inside hr (h := fun z => F k z - F k y)
    (((hF k).diff.mono sub).sub_const _)
    (by simpa [he,norm_sub_rev (F k y)] using bound x (mem_closedBall_self hr.le))
    (fun z hz => by
      have h := norm_sub_norm_le (f z - f y) (F k z - F k y)
      linarith [hmin z hz,bound z (sphere_subset_closedBall hz)])
  exact (hs hz).2.2 ((hF k).inj (sub hz) hy (sub_eq_zero.mp hz'))

-- Maximize the distance from zero of a second marked point. This avoids
-- passing the derivative through the normal-family limit.
private lemma extremal (hu : Chapter00.p006_l08 U) (ha : a ∈ U) (hb : b ∈ U)
    (hne : b ≠ a) (h : ∃ f, Embeds U f) :
    ∃ f, Embeds U f ∧ f a = 0 ∧ ∀ g, Embeds U g → g a = 0 → ‖g b‖ ≤ ‖f b‖ := by
  let S := {t : ℝ | ∃ f, Embeds U f ∧ f a = 0 ∧ ‖f b‖ = t}
  obtain ⟨u,hu'⟩ := h
  obtain ⟨hv,hv₀⟩ := normalized hu' ha
  let v := p039_l44 (u a) ∘ u
  have hvS : ‖v b‖ ∈ S := ⟨_,hv,hv₀,rfl⟩
  have bdd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro _ ⟨g,hg,_,rfl⟩
    exact (mem_ball_zero_iff.mp (hg.maps hb)).le
  obtain ⟨s,_,hs,hm⟩ := exists_seq_tendsto_sSup ⟨_,hvS⟩ bdd
  choose F hF h₀ he using fun i => (show ∃ g, Embeds U g ∧ g a = 0 ∧ ‖g b‖ = s i from hm i)
  obtain ⟨φ,g,hφ,ht⟩ := normalSubsequence hu.1 F (fun k => (hF k).diff)
    (M := 1) (fun k _ hz => (mem_ball_zero_iff.mp ((hF k).maps hz)).le)
  have hg := ht.differentiableOn (Eventually.of_forall fun k => (hF (φ k)).diff) hu.1
  have hga : g a = 0 := tendsto_nhds_unique (ht.tendsto_at ha)
    (by simp only [comp_apply,h₀]; exact tendsto_const_nhds)
  have hgb : ‖g b‖ = sSup S := tendsto_nhds_unique (ht.tendsto_at hb).norm
    (by simpa only [comp_def,he] using hs.comp hφ.tendsto_atTop)
  have hne' : g a ≠ g b := by
    have hp : 0 < ‖v b‖ := norm_pos_iff.mpr fun e => hne (hv.inj hb ha (e.trans hv₀.symm))
    intro e
    have hlt := hp.trans_le (le_csSup bdd hvS)
    rw [← hgb,← e,hga,norm_zero] at hlt
    exact lt_irrefl _ hlt
  have bound (x) (hx : x ∈ U) : ‖g x‖ ≤ 1 :=
    le_of_tendsto (ht.tendsto_at hx).norm (Eventually.of_forall fun k =>
      (mem_ball_zero_iff.mp ((hF (φ k)).maps hx)).le)
  have mg : MapsTo g U D := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    refine lt_of_le_of_ne (bound x hx) fun e => ?_
    have hmax : IsMaxOn (norm ∘ g) U x := fun y hy => (bound y hy).trans_eq e.symm
    have c := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hu.2.isPreconnected hu.1 hg hx hmax
    exact hne' ((c ha).trans (c hb).symm)
  refine ⟨g,⟨hg,mg,limit_inj hu (fun k => hF (φ k)) ht hg ha hb hne'⟩,hga,
    fun w hw he => ?_⟩
  rw [hgb]
  exact le_csSup bdd ⟨w,hw,he,rfl⟩

private lemma plane_inverse (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (ha : a ∈ U) (hn : deriv f a ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ᶠ x in 𝓝 a, G (f x) = x) ∧
      (∀ᶠ y in 𝓝 (f a), f (G y) = y ∧ DifferentiableAt ℂ G y) := by
  let L := deriv f a • (1 : ℂ →L[ℂ] ℂ)
  have hL : HasFDerivAt f L a := hasFDerivAt_iff_hasDerivAt.mpr
    (by simpa [L] using (hf.differentiableAt (ho.mem_nhds ha)).hasDerivAt)
  exact local_inverse ho hf ha hL fun x y e => mul_left_cancel₀ hn (by simpa [L] using e)

private lemma lift_square (ho : IsOpen U) (hs : IsSimplyConnected U)
    (hf : Embeds U f) (hz : 0 ∉ f '' U) :
    ∃ g, Embeds U g ∧ ∀ x, g x ^ 2 = f x := by
  obtain ⟨g,hg,e⟩ := Complex.exists_continuousOn_pow_eq hs ho hf.diff.continuousOn hz two_ne_zero
  refine ⟨g,⟨?_,?_,?_⟩,e⟩
  · intro x hx
    have hn : g x ≠ 0 := fun h => hz ⟨x,hx,by rw [← e,h]; norm_num⟩
    obtain ⟨G,hl,hr⟩ := plane_inverse (f := fun w : ℂ => w^2) isOpen_univ
      (by fun_prop) (mem_univ (g x)) (by simp [hn])
    rw [e x] at hr
    refine ((hr.self_of_nhds.2.comp x (hf.diff.differentiableAt (ho.mem_nhds hx))
      ).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(hg.continuousAt (ho.mem_nhds hx)).eventually hl] with z hz
    rw [comp_apply,← e]; exact hz.symm
  · intro x hx
    rw [mem_ball_zero_iff,← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,← norm_pow,e]
    exact mem_ball_zero_iff.mp (hf.maps hx)
  · intro x hx y hy h
    exact hf.inj hx hy (by rw [← e,← e,h])

-- Squaring strictly contracts the pseudohyperbolic distance between
-- distinct points: the extra factor is the distance to the reflected point.
private lemma square_contraction {s t : ℂ} (hs : s ∈ D) (ht : t ∈ D) (hne : t ≠ s) :
    ‖p039_l44 (s^2) (t^2)‖ < ‖p039_l44 s t‖ := by
  have hm := disc_shift (mem_ball_zero_iff.mp hs) (mem_ball_zero_iff.mp ht)
  have hp := disc_shift (a := -s) (by simpa using mem_ball_zero_iff.mp hs)
    (mem_ball_zero_iff.mp ht)
  have hn : ‖p039_l44 s t‖ > 0 :=
    norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr hne.symm) hm.1)
  have e : p039_l44 (s^2) (t^2) = -(p039_l44 s t * p039_l44 (-s) t) := by
    simp only [p039_l44,map_pow,map_neg,div_mul_div_comm,← neg_div]
    congr 1 <;> ring
  rw [e,norm_neg,norm_mul]
  exact mul_lt_of_lt_one_right hn hp.2.1

-- The square-root argument from Mathlib.Analysis.Complex.RiemannMapping
-- (Yury Kudryashov), specialized to Embeds since its lemmas are private.
private lemma initialEmbedding (ho : IsOpen U) (hs : IsSimplyConnected U) (hne : U ≠ univ) :
    ∃ u, Embeds U u := by
  obtain ⟨a,ha⟩ := (ne_univ_iff_exists_notMem U).mp hne
  have nz : 0 ∉ (fun z => z-a) '' U := by
    rintro ⟨z,hz,e⟩
    exact ha ((sub_eq_zero.mp e) ▸ hz)
  obtain ⟨g,c,e⟩ := Complex.exists_continuousOn_pow_eq hs ho
    (show ContinuousOn (fun z => z-a) U by fun_prop) nz two_ne_zero
  have inv : LeftInverse (fun t : ℂ => t^2+a) g := fun z => by dsimp only; rw [e]; ring
  have n (z) (hz : z ∈ U) : g z ≠ 0 := fun h => nz ⟨z,hz,by dsimp only; rw [← e,h]; norm_num⟩
  have d (z) (hz : z ∈ U) : HasStrictDerivAt g (2*g z)⁻¹ z := by
    apply HasStrictDerivAt.of_local_left_inverse (f := fun t : ℂ => t^2+a)
    · exact c.continuousAt (ho.mem_nhds hz)
    · simpa using (hasStrictDerivAt_pow 2 (g z)).add_const a
    · simpa using n z hz
    · exact .of_forall inv
  obtain ⟨x,hx⟩ := hs.nonempty
  have near : g '' U ∈ 𝓝 (g x) := by
    rw [← (d x hx).map_nhds_eq (by simpa using n x hx)]
    exact Filter.image_mem_map (ho.mem_nhds hx)
  obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp near
  have far (z) (hz : z ∈ U) : r ≤ ‖g z + g x‖ := by
    by_contra! h
    have m : -g z ∈ ball (g x) r := by
      rw [mem_ball,dist_eq_norm,show -g z - g x = -(g z + g x) by ring,norm_neg]; exact h
    obtain ⟨w,hw,eq⟩ := s m
    have l : w = z := by
      calc
        w = g w ^ 2 + a := (inv w).symm
        _ = z := by rw [eq,neg_sq]; exact inv z
    subst w
    exact n z hz (by linear_combination eq / 2)
  have b (z) (hz : z ∈ U) := hr.trans_le (far z hz)
  refine ⟨fun z => (r/2:ℝ) / (g z + g x), ?_, ?_, ?_⟩
  · intro z hz
    exact (differentiableWithinAt_const _).div
      ((d z hz).hasDerivAt.differentiableAt.differentiableWithinAt.add_const _)
      (norm_pos_iff.mp (b z hz))
  · intro z hz
    rw [mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      div_lt_one₀ (b z hz)]
    linarith [far z hz]
  · intro z hz w hw h
    simpa [div_eq_mul_inv,hr.ne',inv.injective.eq_iff] using h

theorem theorem_1_4_2 (ho : IsOpen U) (hs : IsSimplyConnected U) (hne : U ≠ univ) :
    ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g D ∧
      MapsTo f U D ∧ MapsTo g D U ∧ LeftInvOn g f U ∧ LeftInvOn f g D := by
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨b,hb,hba⟩ := ((eventually_mem_set.mpr
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha))).and
    (eventually_mem_set.mpr (self_mem_nhdsWithin (s := {a}ᶜ)))).exists
  obtain ⟨f,hf,h₀,hmax⟩ := extremal ⟨ho,hs.isPathConnected.isConnected⟩ ha hb hba
    (initialEmbedding ho hs hne)
  have onto : SurjOn f U D := by
    intro c hc
    by_contra h
    have T := shift_embeds hc
    have hT : Embeds U (p039_l44 c ∘ f) :=
      ⟨T.diff.comp hf.diff hf.maps,T.maps.comp hf.maps,T.inj.comp hf.inj hf.maps⟩
    have omits : 0 ∉ (p039_l44 c ∘ f) '' U := by
      rintro ⟨x,hx,e⟩
      exact h ⟨x,hx,T.inj (hf.maps hx) hc (by simpa [p039_l44] using e)⟩
    obtain ⟨g,hg,e⟩ := lift_square ho hs hT omits
    obtain ⟨hG,hG₀⟩ := normalized hg ha
    have lt := square_contraction (hg.maps ha) (hg.maps hb) (fun he => hba (hg.inj hb ha he))
    have eq : g a ^ 2 = c := by simp [e,h₀,p039_l44]
    rw [eq,e b,comp_apply,(disc_shift (mem_ball_zero_iff.mp hc)
      (mem_ball_zero_iff.mp (hf.maps hb))).2.2] at lt
    exact lt.not_ge (hmax _ hG hG₀)
  refine ⟨f,invFunOn f U,hf.diff,?_,hf.maps,onto.mapsTo_invFunOn,
    hf.inj.leftInvOn_invFunOn,onto.rightInvOn_invFunOn⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := onto hy
  obtain ⟨G,hl,hr⟩ := plane_inverse ho hf.diff hx (p044_l19 ho hf.diff hf.inj hx)
  have d := hr.self_of_nhds.2
  refine (d.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hr,d.continuousAt.preimage_mem_nhds (ho.mem_nhds
    (by rw [hl.self_of_nhds]; exact hx))] with z hz hz'
  exact hf.inj (invFunOn_mem ⟨G z,hz',hz.1⟩) hz'
    ((invFunOn_eq ⟨G z,hz',hz.1⟩).trans hz.1.symm)
abbrev PlaneRiemannMapping := @theorem_1_4_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
