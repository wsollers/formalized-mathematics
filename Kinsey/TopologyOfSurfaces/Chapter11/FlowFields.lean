import Kinsey.TopologyOfSurfaces.Chapter11.SiteIndex

/-! The tangent field that points from each point of a submanifold toward its
image under a map close to the identity, and its index at a fixed point. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set Filter
open scoped Topology ContDiff
noncomputable section

variable {n m N : ℕ} {M : Set (Point N)}

private lemma Window.secants (W : Window n M) {κ : ℝ} (hκ : 0 < κ) : ∃ η : ℝ, 0 < η ∧ ∀ y z : Point n,
    ‖y‖ < η → ‖z‖ < η → ‖(W.map z).val - (W.map y).val - W.slope 0 (z-y)‖ ≤ κ * ‖z-y‖ := by
  have strict : HasStrictFDerivAt (fun y => (W.map y).val) (W.slope 0) 0 :=
    (W.smooth.contDiffAt (x := 0)).hasStrictFDerivAt (by simp)
  have a := (hasStrictFDerivAt_iff_isLittleO.mp strict).def hκ
  rw [nhds_prod_eq] at a
  obtain ⟨p,hp,q,hq,k⟩ := eventually_prod_iff.mp a
  obtain ⟨η,hη,sub⟩ := Metric.eventually_nhds_iff.mp (hp.and hq)
  refine ⟨η,hη,fun y z hy hz => ?_⟩
  exact k (sub (by rwa [dist_zero_right])).1 (sub (by rwa [dist_zero_right])).2

private def Window.drift (W : Window n M) (y : Point n) : Point n →L[ℝ] Point n :=
  (W.read y).comp (W.slope 0) - ContinuousLinearMap.id ℝ (Point n)

private lemma Window.drift_cont (W : Window n M) : Continuous W.drift :=
  (W.read_cont.clm_comp continuous_const).sub continuous_const

private lemma Window.drift_zero (W : Window n M) : W.drift 0 = 0 :=
  sub_eq_zero.mpr (ContinuousLinearMap.ext fun c => W.read_slope 0 c)

private lemma Window.drift_at (W : Window n M) (y c : Point n) :
    W.drift y c = W.read y (W.slope 0 c) - c := rfl

/-- In a chart, short secants read almost as coordinate differences. -/
lemma Window.near_flat (W : Window n M) : ∃ η : ℝ, 0 < η ∧ ∀ y z : Point n, ‖y‖ < η → ‖z‖ < η →
    ‖W.read y ((W.map z).val - (W.map y).val) - (z-y)‖ ≤ 1/2 * ‖z-y‖ := by
  have C0 : 0 < ‖W.read 0‖+1 := by positivity
  generalize hC : ‖W.read 0‖+1 = C at C0
  obtain ⟨t,ht,a⟩ := W.secants (show (0:ℝ) < 1/(4*C) by positivity)
  have b : ∀ᶠ y in 𝓝 (0 : Point n), ‖W.read y‖ < C :=
    W.read_cont.norm.continuousAt.eventually_lt_const (by rw [← hC]; exact lt_add_one _)
  have c : ∀ᶠ y in 𝓝 (0 : Point n), ‖W.drift y‖ < 1/4 :=
    W.drift_cont.norm.continuousAt.eventually_lt_const (by
      change ‖W.drift 0‖ < _
      rw [W.drift_zero,norm_zero]; norm_num)
  obtain ⟨η,hη,sub⟩ := Metric.eventually_nhds_iff.mp (b.and c)
  refine ⟨min t η,lt_min ht hη,fun y z hy hz => ?_⟩
  obtain ⟨by',cy⟩ := sub (show dist y 0 < η by
    rw [dist_zero_right]; exact hy.trans_le (min_le_right _ _))
  have l := a y z (hy.trans_le (min_le_left _ _)) (hz.trans_le (min_le_left _ _))
  have e : W.read y ((W.map z).val - (W.map y).val) - (z-y) =
      W.read y ((W.map z).val - (W.map y).val - W.slope 0 (z-y)) + W.drift y (z-y) := by
    rw [W.drift_at,map_sub (W.read y) _ (W.slope 0 (z-y))]
    abel
  rw [e]
  have p := (W.read y).le_of_opNorm_le_of_le (le_of_lt by') l
  have q := (W.drift y).le_of_opNorm_le (le_of_lt cy) (z-y)
  have r : C * (1/(4*C) * ‖z-y‖) = 1/4*‖z-y‖ := by field_simp
  rw [r] at p
  refine (norm_add_le _ _).trans ?_
  linarith

/-- The direction toward the image, projected to the tangent plane. -/
def toward (G : M → M) (p : M) : Point N :=
  (Submodule.span ℝ (velocities M p.val)).starProjection ((G p).val - p.val)

variable {G : M → M}

lemma toward_read (W : Window n M) (y : Point n) :
    toward G (W.map y) = W.slope y (W.read y ((G (W.map y)).val - (W.map y).val)) :=
  (W.slope_read y _).symm

lemma toward_pull (W : Window n M) (y : Point n) :
    W.pull (toward G) y = W.read y ((G (W.map y)).val - (W.map y).val) := by
  rw [Window.pull,toward_read,W.read_slope]

lemma toward_tangent (h : SmoothSubmanifold n M) (hG : Continuous G) :
    TangentVectorField h (toward G) := by
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_,fun p => ?_⟩
  · obtain ⟨W,rfl⟩ := window_exists h p
    refine W.opened.continuousAt_iff.mp ?_
    have : toward G ∘ W.map = fun y => W.slope y (W.read y ((G (W.map y)).val - (W.map y).val)) :=
      funext (toward_read W)
    rw [this]
    have c := W.opened.continuous
    exact (W.slope_cont.clm_apply (W.read_cont.clm_apply
      ((continuous_subtype_val.comp (hG.comp c)).sub (continuous_subtype_val.comp c)))).continuousAt
  · obtain ⟨W,rfl⟩ := window_exists h p
    rw [toward_read,W.planes]
    exact ⟨_,rfl⟩

/-- For a map close to the identity the field vanishes at fixed points only. -/
theorem toward_zero [CompactSpace M] (h : SmoothSubmanifold n M) : ∃ δ : ℝ, 0 < δ ∧
    ∀ G : M → M, (∀ p, dist (G p) p < δ) → ∀ p, toward G p = 0 ↔ G p = p := by
  choose W hW using window_exists h
  choose η hη flat using fun p => (W p).near_flat
  let c (p : M) : Set M := (W p).map '' ball 0 (η p)
  have oc (p) : IsOpen (c p) := (W p).opened.isOpenMap _ isOpen_ball
  obtain ⟨δ,hδ,leb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := M)) oc fun p _ =>
    mem_iUnion.mpr ⟨p,0,mem_ball_self (hη p),hW p⟩
  refine ⟨δ,hδ,fun G near p => ⟨fun z => ?_,fun e => ?_⟩⟩
  · obtain ⟨q,hq⟩ := leb p (mem_univ p)
    obtain ⟨y,hy,ey⟩ := hq (mem_ball_self hδ)
    obtain ⟨x,hx,ex⟩ := hq (mem_ball.mpr (near p))
    have k := flat q y x (mem_ball_zero_iff.mp hy) (mem_ball_zero_iff.mp hx)
    have r : (W q).read y (((W q).map x).val - ((W q).map y).val) = 0 := by
      have a := toward_read (G := G) (W q) y
      rw [ey,z] at a
      have b := (W q).slope_inj y (a.symm.trans (map_zero _).symm)
      rw [ex,ey]
      exact b
    rw [r,zero_sub,norm_neg] at k
    have : x - y = 0 := norm_le_zero_iff.mp (by linarith)
    rw [← ex,← ey,sub_eq_zero.mp this]
  · rw [toward,e,sub_self,map_zero]

/-- The index at a fixed point is the winding of the displacement in any
topological chart in which the map is known. -/
theorem toward_index (h : SmoothSubmanifold (m+1+1) M) (hG : Continuous G)
    (fin : {p | toward G p = 0}.Finite) {K : Space m → M} {g : Space m → Space m}
    (cK : ContinuousOn K (closedBall 0 1)) (iK : InjOn K (closedBall 0 1)) (cg : Continuous g)
    (g0 : g 0 = 0) (comm : ∀ y ∈ closedBall (0 : Space m) 1, g y ∈ closedBall (0 : Space m) 1 →
      G (K y) = K (g y)) {c : ℝ} (hc : 0 < c) {k : ℤ}
    (ne : ∀ y, 0 < ‖y‖ → ‖y‖ < c → g y ≠ y)
    (hk : ∀ r : ℝ, 0 < r → r < c → spin (fun x : Rim m => g (r•x.val) - r•x.val) = k) :
    site h (toward G) (K 0) = k := by
  have hw := toward_tangent h hG
  obtain ⟨W,hW⟩ := window_exists h (K 0)
  obtain ⟨η,hη,flat⟩ := W.near_flat
  have open' : IsOpen (W.map '' ball 0 η) := W.opened.isOpenMap _ isOpen_ball
  have at0 : ContinuousAt K 0 := cK.continuousAt (closedBall_mem_nhds _ one_pos)
  obtain ⟨ρ₀,hρ₀,sub⟩ := nhds_basis_closedBall.mem_iff.mp
    (at0.preimage_mem_nhds (open'.mem_nhds ⟨0,mem_ball_self hη,hW⟩))
  let ρ := min ρ₀ 1
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have ρ1 : ρ ≤ 1 := min_le_right _ _
  have len (b : Ball m) : ‖ρ • b.val‖ ≤ ρ := by
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (Chapter10.bound b)
  have inb (b : Ball m) : ρ • b.val ∈ closedBall (0 : Space m) 1 :=
    mem_closedBall_zero_iff.mpr ((len b).trans ρ1)
  choose q hq eq using fun b : Ball m => show K (ρ • b.val) ∈ W.map '' ball 0 η from
    sub (mem_closedBall_zero_iff.mpr ((len b).trans (min_le_left _ _)))
  have cq : Continuous q := by
    refine W.opened.isInducing.continuous_iff.mpr ?_
    have : W.map ∘ q = fun b : Ball m => K (ρ • b.val) := funext eq
    rw [this]
    exact cK.comp_continuous (by fun_prop) inb
  have iq : Function.Injective q := fun a b e => by
    have := iK (inb a) (inb b) (by rw [← eq,← eq,e])
    exact Subtype.ext (smul_right_injective _ hρ.ne' this)
  have q0 : q (clip 0) = 0 := by
    refine W.opened.injective ?_
    rw [eq,hW,clip_small (by rw [norm_zero]; exact zero_le_one),smul_zero]
  let U := W.pull (toward G)
  have cU : Continuous U := W.pull_cont hw.1
  have lone := lone_of fin (W.map 0)
  obtain ⟨r₁,hr₁,al⟩ := W.alone hw.2 lone
  have thr := index_through cq iq cU (z := 0) (by rw [norm_zero]; exact one_pos) hr₁
    (by rw [q0]; exact al)
  rw [q0] at thr
  obtain ⟨t,ht,small⟩ := nhds_basis_closedBall.mem_iff.mp
    (cg.continuousAt.preimage_mem_nhds (x := (0 : Space m)) (by
      rw [g0]; exact closedBall_mem_nhds _ hρ))
  obtain ⟨r,hr,rl⟩ := exists_between (lt_min one_pos (lt_min hc ht))
  have r1 : r ≤ 1 := (rl.trans_le (min_le_left _ _)).le
  have rc : r < c := rl.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have rt : r ≤ t := (rl.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  let e (y : Space m) : Ball m := clip (ρ⁻¹ • g (ρ • y))
  have ce : Continuous e := clip_cont.comp (by fun_prop)
  have short (y : Space m) (hy : ‖y‖ ≤ r) : ‖ρ • y‖ ≤ r := by
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ρ1).trans hy
  have gs (y : Space m) (hy : ‖y‖ ≤ r) : ‖g (ρ • y)‖ ≤ ρ :=
    mem_closedBall_zero_iff.mp (small (mem_closedBall_zero_iff.mpr ((short y hy).trans rt)))
  have ev (y : Space m) (hy : ‖y‖ ≤ r) : (e y).val = ρ⁻¹ • g (ρ • y) := by
    refine clip_small ?_
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hρ).le,inv_mul_le_iff₀ hρ,mul_one]
    exact gs y hy
  have move (y : Space m) (hy : ‖y‖ ≤ r) : W.map (q (e y)) = G (W.map (q (clip y))) := by
    rw [eq,eq,ev y hy,smul_inv_smul₀ hρ.ne',clip_small (hy.trans r1)]
    exact (comm _ (mem_closedBall_zero_iff.mpr ((short y hy).trans r1))
      (mem_closedBall_zero_iff.mpr ((gs y hy).trans ρ1))).symm
  have close (y : Space m) (hy : ‖y‖ ≤ r) :
      ‖U (q (clip y)) - (q (e y) - q (clip y))‖ ≤ 1/2 * ‖q (e y) - q (clip y)‖ := by
    have := flat (q (clip y)) (q (e y)) (mem_ball_zero_iff.mp (hq _)) (mem_ball_zero_iff.mp (hq _))
    rw [move y hy] at this
    change ‖W.pull (toward G) _ - _‖ ≤ _
    rwa [toward_pull]
  have apart (y : Space m) (y0 : 0 < ‖y‖) (hy : ‖y‖ ≤ r) : e y ≠ clip y := by
    intro k
    have a := congrArg Subtype.val k
    rw [ev y hy,clip_small (hy.trans r1)] at a
    refine ne (ρ • y) ?_ ((short y hy).trans_lt rc) ?_
    · rw [norm_smul,Real.norm_of_nonneg hρ.le]; positivity
    · exact (inv_smul_eq_iff₀ hρ.ne').mp a
  have strictly (y : Space m) (y0 : 0 < ‖y‖) (hy : ‖y‖ ≤ r) :
      ‖U (q (clip y)) - (q (e y) - q (clip y))‖ < ‖q (e y) - q (clip y)‖ := by
    have : 0 < ‖q (e y) - q (clip y)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun k => apart y y0 hy (iq k))
    linarith [close y hy]
  have cUq : Continuous fun y => U (q (clip y)) := cU.comp (cq.comp clip_cont)
  have alone : Alone (fun y => U (q (clip y))) 0 r := by
    intro y hy z
    by_contra k
    have := strictly y (norm_pos_iff.mpr k) (mem_closedBall_zero_iff.mp hy)
    have z' : U (q (clip y)) = 0 := z
    rw [z',zero_sub,norm_neg] at this
    exact lt_irrefl _ this
  rw [index_eq cUq hr alone] at thr
  let a (x : Rim m) : Space m := 0 + r • x.val
  have av (x : Rim m) : a x = r • x.val := zero_add _
  have ca : Continuous a := by fun_prop
  have na (x : Rim m) : ‖a x‖ = r := by rw [av]; exact size x hr.le
  have pos (x : Rim m) : 0 < ‖a x‖ := by rw [na]; exact hr
  have one : round (fun y => U (q (clip y))) 0 r =
      spin fun x => q (e (a x)) - q (clip (a x)) := by
    refine spin_near (u := fun x => U (q (clip (a x)))) (cUq.comp ca)
      ((cq.comp (ce.comp ca)).sub (cq.comp (clip_cont.comp ca))) fun x => strictly _ (pos x) (na x).le
  have two := spin_pair cq iq (clip_cont.comp ca) (ce.comp ca) fun x => apart _ (pos x) (na x).le
  have three : spin (fun x => (e (a x)).val - (clip (a x)).val) = k := by
    rw [← hk (ρ*r) (mul_pos hρ hr) ((mul_le_of_le_one_left hr.le ρ1).trans_lt rc)]
    have e' : (fun x => (e (a x)).val - (clip (a x)).val) =
        fun x : Rim m => ρ⁻¹ • (g ((ρ*r)•x.val) - (ρ*r)•x.val) := funext fun x => by
      rw [ev _ (na x).le,clip_small ((na x).le.trans r1),av,smul_sub,mul_smul,inv_smul_smul₀ hρ.ne']
    rw [e']
    refine spin_scale (c := fun _ => ρ⁻¹) (by fun_prop) (fun x k => ?_) continuous_const
      fun _ => inv_pos.mpr hρ
    have s : ‖(ρ*r)•x.val‖ = ρ*r := size x (mul_pos hρ hr).le
    exact ne _ (by rw [s]; exact mul_pos hρ hr)
      (by rw [s]; exact (mul_le_of_le_one_left hr.le ρ1).trans_lt rc) (sub_eq_zero.mp k)
  have total : index U 0 * turn q = turn q * k := by
    rw [← thr,one]
    exact two.trans (congrArg _ three)
  rw [← hW,site_eq h hw W 0 lone]
  rcases turn_sign cq iq with o | o <;> rw [o] at total <;> change index U 0 = k <;> linarith

end
end Kinsey.TopologyOfSurfaces.Chapter11
