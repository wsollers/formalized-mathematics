import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.CartanThullen
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Transport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Complex Metric Set Filter InnerProductSpace
open scoped Topology ComplexConjugate ContDiff
variable {n : ℕ} {U K : Set (Space n)}

-- Choose the two-coordinate projection before maximizing. No change of
-- norm on the ambient product, and no regularity of the hole, is needed.
private lemma exterior_plane (hn : 2 ≤ n) (k : IsCompact K) (e : K.Nonempty) :
    ∃ p ∈ K, ∃ w v : Space n, ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ,
      0 < t ∨ z ≠ 0 → line (p + t • w) v z ∉ K := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  let Q (x : Space n) := ‖x i‖^2 + ‖x j‖^2
  obtain ⟨p,hp,m⟩ := k.exists_isMaxOn e (show ContinuousOn Q K by unfold Q; fun_prop)
  refine ⟨p,hp,?_⟩
  by_cases h : Q p = 0
  · have a : p i = 0 := norm_eq_zero.mp (by unfold Q at h; nlinarith [sq_nonneg ‖p j‖])
    have b : p j = 0 := norm_eq_zero.mp (by unfold Q at h; nlinarith [sq_nonneg ‖p i‖])
    refine ⟨Pi.single i 1,Pi.single j 1,fun t ht z pos hz => ?_⟩
    have r := (m hz).trans_eq h
    simp [Q,line,a,b,Pi.single_apply,ne,ne.symm,Complex.real_smul] at r
    rcases pos with l|l
    · nlinarith [sq_nonneg ‖z‖]
    · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr l),sq_nonneg t]
  · let v : Space n := Pi.single i (-conj (p j)) + Pi.single j (conj (p i))
    have pp : 0 < Q p := lt_of_le_of_ne (by unfold Q; positivity) (Ne.symm h)
    refine ⟨p,v,fun t ht z pos hz => ?_⟩
    have eq : Q (line (p + t • p) v z) = ((1+t)^2 + ‖z‖^2) * Q p := by
      simp only [Q,line,v,Pi.add_apply,Pi.smul_apply,Pi.single_apply,ne,ne.symm,
        if_false,if_true,add_zero,zero_add,smul_eq_mul,Complex.real_smul,
        ← normSq_eq_norm_sq,normSq_apply,add_re,add_im,mul_re,mul_im,
        neg_re,neg_im,conj_re,conj_im,ofReal_re,ofReal_im]
      ring
    have a : 1 < (1+t)^2 + ‖z‖^2 := by
      rcases pos with l|l
      · nlinarith [sq_nonneg ‖z‖]
      · nlinarith [sq_pos_of_pos (norm_pos_iff.mpr l)]
    exact (lt_mul_of_one_lt_left pp a).not_ge (eq.symm.trans_le (m hz))

private lemma affine_hull {p v : Space n} {r : ℝ} (hr : 0 < r)
    (s : MapsTo (line p v) (closedBall 0 r) U) (edge : MapsTo (line p v) (sphere 0 r) K) :
    p ∈ definition_2_5_1 U {f | p084_l03 U f} K := by
  have p0 : line p v 0 = p := by simp [line]
  refine ⟨p0 ▸ s (mem_closedBall_self hr.le),fun f hf => ?_⟩
  by_contra! h
  obtain ⟨a,b,c⟩ := EReal.exists_between_coe_real h
  have t := ((show p084_l03 U f from hf).2.2 p v).2.2 0 r hr s (fun _ => a)
    continuousOn_const (harmonicOnNhd_const a)
    (fun z hz => (le_sSup (mem_image_of_mem f (edge hz))).trans b.le) 0 (mem_ball_self hr)
  exact c.not_ge (by simpa only [Function.comp_apply,p0] using t)

theorem exercise_2_5_3_higher (hn : 2 ≤ n) (o : IsOpen U)
    (k : IsCompact K) (e : K.Nonempty) (s : K ⊆ U) :
    ¬ p090_l22 (U \ K) {f | p084_l03 (U \ K) f} := by
  intro h
  obtain ⟨p,hp,w,v,avoid⟩ := exterior_plane hn k e
  let F (q : ℝ × ℂ) := line (p + q.1 • w) v q.2
  have c : Continuous F := by unfold F line; fun_prop
  have h0 : F 0 ∈ U := by simpa [F,line] using s hp
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((o.preimage c).mem_nhds (show (0 : ℝ × ℂ) ∈ F ⁻¹' U from h0))
  have sub (t) (ht : t ∈ Icc (0:ℝ) r) (z) (hz : z ∈ closedBall (0:ℂ) r) :
      F (t,z) ∈ U := by
    apply b
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact max_le ht.2 (by simpa using hz)
  let A := F '' (Icc (0:ℝ) r ×ˢ sphere (0:ℂ) r)
  have ka : IsCompact A := (isCompact_Icc.prod (isCompact_sphere _ _)).image c
  have a : p090_l48 A (U \ K) := by
    rw [p090_l48,ka.isClosed.closure_eq]
    refine ⟨ka,?_⟩
    rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    refine ⟨sub t ht z (sphere_subset_closedBall hz),avoid t ht.1 z (Or.inr ?_)⟩
    rintro rfl
    exact hr.ne (by simpa using mem_sphere.mp hz)
  have lim : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => p + t • w) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
  suffices m : p ∈ closure (definition_2_5_1 (U \ K) {f | p084_l03 (U \ K) f} A) from
    ((h.2 _ a).2 m).2 hp
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht lt
  have ti : t ∈ Icc (0:ℝ) r := ⟨(show 0 < t from ht).le,lt.le⟩
  exact affine_hull (v := v) hr (fun z hz => ⟨sub t ti z hz,avoid t ti.1 z (Or.inl ht)⟩)
    (fun z hz => ⟨(t,z),⟨ti,hz⟩,rfl⟩)
abbrev CompactHoleObstructsPshHulls := @exercise_2_5_3_higher

-- Shrink the parameter disc about its point of contact first. The same
-- inward vector then decreases the definer throughout the resulting tube.
private lemma translateContact {p v : Space n} {g : Space n → ℝ}
    (definer : oriented ∞ U p g)
    (contact : ∀ᶠ u : ℂ in 𝓝 0, u ≠ 0 → p + u • v ∈ U) :
    ∃ w : Space n, fderiv ℝ g p w = -1 ∧ ∃ r > 0,
      ∀ t ∈ Icc (0:ℝ) r, ∀ u ∈ closedBall (0:ℂ) r,
      0 < t ∨ u ≠ 0 → line (p + t • w) v u ∈ U := by
  obtain ⟨level,side⟩ := definer
  obtain ⟨dg,ne,gp,_⟩ := local_data level
  have hn : (fderiv ℝ g p).toLinearMap ≠ 0 :=
    fun e => ne (ContinuousLinearMap.ext fun x => DFunLike.congr_fun e x)
  obtain ⟨w,hw⟩ := LinearMap.surjective hn (-1)
  change fderiv ℝ g p w = -1 at hw
  have c : ContinuousAt (fun y => fderiv ℝ g y w) p :=
    (dg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have dec : ∀ᶠ y in 𝓝 p, fderiv ℝ g y w < 0 :=
    c.eventually (gt_mem_nhds (by simp [hw] : fderiv ℝ g p w < 0))
  let F (q : ℝ × ℂ) := line (p + q.1 • w) v q.2
  have cf : Continuous F := by unfold F line; fun_prop
  have f0 : F 0 = p := by simp [F,line]
  have tube : ∀ᶠ q in 𝓝 (0 : ℝ × ℂ), (q.2 ≠ 0 → p + q.2 • v ∈ U) ∧
      (F q ∈ U ↔ g (F q) < 0) ∧ DifferentiableAt ℝ g (F q) ∧ fderiv ℝ g (F q) w < 0 := by
    have lim : Tendsto F (𝓝 0) (𝓝 p) := by simpa only [f0] using cf.tendsto 0
    obtain ⟨_,V,hV,o,d,_⟩ := level
    filter_upwards [lim.eventually side,lim.eventually dec,lim.eventually hV,
      (continuous_snd.tendsto (0 : ℝ × ℂ)).eventually contact]
      with q s l m t
    exact ⟨t,s.1,(d.contDiffAt (o.mem_nhds m)).differentiableAt (by simp),l⟩
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp tube
  have info (t) (ht : t ∈ Icc (0:ℝ) r) (u) (hu : u ∈ closedBall (0:ℂ) r) :=
    b (show (t,u) ∈ closedBall (0 : ℝ × ℂ) r from by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact max_le ht.2 (by simpa using hu))
  have inside (t) (ht : t ∈ Icc (0:ℝ) r) (u) (hu : u ∈ closedBall (0:ℂ) r)
      (pos : 0 < t ∨ u ≠ 0) : F (t,u) ∈ U := by
    have init := info 0 (left_mem_Icc.mpr hr.le) u hu
    have off (nz : u ≠ 0) : F (0,u) ∈ U := by
      simpa [F,line] using init.1 nz
    rcases ht.1.eq_or_lt with e|h
    · subst t; exact off (pos.resolve_left (lt_irrefl _))
    have base : g (F (0,u)) ≤ 0 := by
      by_cases nz : u = 0
      · subst u; simp [F,line,gp]
      exact (init.2.1.mp (off nz)).le
    let f (x : ℝ) := g (F (x,u))
    have deriv (x) (hx : x ∈ Icc (0:ℝ) r) : HasDerivAt f (fderiv ℝ g (F (x,u)) w) x := by
      have path : HasDerivAt (fun y => F (y,u)) w x := by
        simpa [F,line] using ((((hasDerivAt_id' x).smul_const w).const_add p).add_const (u • v))
      exact (info x hx u hu).2.2.1.hasFDerivAt.comp_hasDerivAt x path
    have decr : StrictAntiOn f (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) fun x hx =>
        (deriv x hx).continuousAt.continuousWithinAt
      intro x hx
      rw [(deriv x (interior_subset hx)).deriv]
      exact (info x (interior_subset hx) u hu).2.2.2
    exact (info t ht u hu).2.1.mpr
      ((decr (left_mem_Icc.mpr hr.le) ht h).trans_le base)
  exact ⟨w,hw,r,hr,inside⟩

private lemma inward_discs (sm : p054_l25 U) {p a v : Space n} (hp : p ∈ frontier U)
    (nv : v ≠ 0) (hit : p ∈ line a v '' Chapter00.UnitDisc)
    (sub : (line a v '' Chapter00.UnitDisc) \ {p} ⊆ U) :
    ∃ w : Space n, ∃ r > 0, ∀ t ∈ Icc (0:ℝ) r, ∀ u ∈ closedBall (0:ℂ) r,
      0 < t ∨ u ≠ 0 → line (p + t • w) v u ∈ U := by
  obtain ⟨z,hz,eq⟩ := hit
  obtain ⟨g,level,side⟩ := sm.2 p hp
  have contact : ∀ᶠ u : ℂ in 𝓝 0, u ≠ 0 → p + u • v ∈ U := by
    have around : ∀ᶠ u : ℂ in 𝓝 0, z + u ∈ Chapter00.UnitDisc :=
      (show Continuous (fun u => z + u) by fun_prop).continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (show z + 0 ∈ Chapter00.UnitDisc by simpa using hz))
    filter_upwards [around] with u inside
    intro nz
    apply sub
    refine ⟨⟨z+u,inside,?_⟩,?_⟩
    · simp only [line,add_smul,← add_assoc]
      rw [show a + z • v = p from eq]
    · simp [nz,nv]
  obtain ⟨w,_,disc⟩ := translateContact ⟨level,side⟩ contact
  exact ⟨w,disc⟩

section ThickenedDiscs

-- The final complex coordinate is measured along the inward vector
-- w. Lebl’s circle centered at i·s is thus centered at s.
def thickDiscAndRim (D : Set (Space n)) (p v w : Space n) (R s ε : ℝ) :=
  (∀ z ∈ closedBall (0 : ℂ) R, ∀ a ∈ closedBall (0 : Space n) ε,
    line (p + s • w) v z + a ∈ D) ∧
  (∀ z ∈ sphere (0 : ℂ) R, ∀ u ∈ closedBall (s : ℂ) s,
    ∀ a ∈ closedBall (0 : Space n) ε, line (p + u • w) v z + a ∈ D)

private lemma thickenDiscs {D : Set (Space n)} (op : IsOpen D)
    (p v w : Space n) {R : ℝ} (pos : 0 < R)
    (inside : ∀ t ∈ Icc (0 : ℝ) R, ∀ z ∈ closedBall (0 : ℂ) R,
      0 < t ∨ z ≠ 0 → line (p + t • w) v z ∈ D) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ ε, 0 < ε ∧ ε < s ∧ thickDiscAndRim D p v w R s ε := by
  have rim : ∀ᶠ q : ℂ × Space n in 𝓝 0, ∀ z ∈ sphere (0 : ℂ) R,
      line (p + q.1 • w) v z + q.2 ∈ D := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have nz : z ≠ 0 := by intro e; simp [e,pos.ne] at hz
    have hit := inside 0 (left_mem_Icc.mpr pos.le) z (sphere_subset_closedBall hz) (.inr nz)
    have c : Continuous (fun x : (ℂ × Space n) × ℂ => line (p + x.1.1 • w) v x.2 + x.1.2) :=
      by unfold line; fun_prop
    exact (c.continuousAt (x := (0,z))).preimage_mem_nhds
      (op.mem_nhds (by simpa using hit))
  obtain ⟨δ,hd,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp rim
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (half_pos hd)).filter_mono nhdsWithin_le_nhds,
    (gt_mem_nhds pos).filter_mono nhdsWithin_le_nhds] with s hs small short
  change 0 < s at hs
  change s < δ/2 at small
  have disc : ∀ᶠ a : Space n in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) R,
      line (p + s • w) v z + a ∈ D := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro z hz
    have hit := inside s ⟨hs.le,le_of_lt short⟩ z hz (.inl hs)
    have c : Continuous (fun x : Space n × ℂ => line (p + s • w) v x.2 + x.1) :=
      by unfold line; fun_prop
    exact (c.continuousAt (x := (0,z))).preimage_mem_nhds
      (op.mem_nhds (by simpa using hit))
  obtain ⟨η,he,full⟩ := Metric.nhds_basis_closedBall.mem_iff.mp disc
  let ε := min η (s/2)
  have bound : ε < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  refine ⟨ε,lt_min he (half_pos hs),bound,fun z hz a ha =>
    full (closedBall_subset_closedBall (min_le_left _ _) ha) z hz,?_⟩
  intro z hz u hu a ha
  have size : ‖u‖ ≤ s + s := by
    rw [← dist_zero_right]
    exact (dist_triangle _ (s : ℂ) _).trans (add_le_add (mem_closedBall.mp hu)
      (by simp [Real.norm_of_nonneg hs.le]))
  have pair : (u,a) ∈ closedBall (0 : ℂ × Space n) δ := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (size.trans (by linarith))
      ((show ‖a‖ ≤ ε by simpa using ha).trans (by linarith))
  exact fit pair z hz

-- Translate the negative contact disc in an arbitrarily small chart.
-- The coefficient of w in dr is -1, so w is transverse to the line.
theorem p076_l15 {p v : Space n} {r : Space n → ℝ} {W : Set (Space n)}
    (near : W ∈ 𝓝 p) (smooth : p054_l25 U) (definer : oriented ∞ U p r)
    (tangent : v ∈ p064_l110 r p) (negative : (p066_l90 r p v v).re < 0) :
    ∃ V T f g h w, ∃ R > 0, IsOpen V ∧ IsOpen T ∧ p ∈ V ∧
      definition_1_4_1 V T f g ∧ f p = p ∧ MapsTo f V W ∧
      oriented ∞ (V ∩ f ⁻¹' U) p h ∧ v ∈ p064_l110 h p ∧ fderiv ℝ h p w = -1 ∧
      (∀ t ∈ Icc (0 : ℝ) R, ∀ z ∈ closedBall (0 : ℂ) R,
        0 < t ∨ z ≠ 0 → line (p + t • w) v z ∈ V ∩ f ⁻¹' U) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ ε, 0 < ε ∧ ε < s ∧
        thickDiscAndRim (V ∩ f ⁻¹' U) p v w R s ε := by
  obtain ⟨V,T,f,g,h,o,b,pv,chart,fixed,small,pull,ht,radius,pos,contact⟩ :=
    contactCoordinates near smooth definer tangent negative
  have hits : ∀ᶠ u : ℂ in 𝓝 0, u ≠ 0 → p + u • v ∈ V ∩ f ⁻¹' U := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) pos] with u hu using contact u hu
  obtain ⟨w,transverse,R,hr,inside⟩ := translateContact pull hits
  have openPatch := ((map_iff o).mp chart.1).continuousOn.isOpen_inter_preimage o smooth.1
  exact ⟨V,T,f,g,h,w,R,hr,o,b,pv,chart,fixed,small,pull,ht,transverse,inside,
    thickenDiscs openPatch p v w hr inside⟩

abbrev NegativeLeviContactDiscs := @p076_l15

end ThickenedDiscs

-- Page 77 gives the continuity principle as a second finish. Compose
-- the translated discs with the chart before passing to the limit.
private lemma contactPatch {V A : Set (Space n)} {p v w : Space n} {r : ℝ}
    {f : Space n → Space n} (o : IsOpen V) (op : IsOpen A) (hp : p ∈ V)
    (hol : DifferentiableOn ℂ f V) (inj : InjOn f V) (nv : v ≠ 0) (hr : 0 < r)
    (inside : ∀ t ∈ Icc (0 : ℝ) r, ∀ z ∈ closedBall (0 : ℂ) r,
      0 < t ∨ z ≠ 0 → line (p + t • w) v z ∈ V ∩ f ⁻¹' A) :
    ∃ s > 0, ∃ C, patch A (ball (f p) s) C := by
  let D := Chapter00.UnitDisc
  let Φ (t : ℝ) (z : ℂ) := line (p + t • w) v ((r:ℂ)*z)
  have fit (z) (hz : z ∈ closure D) : (r:ℂ)*z ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (by
      simpa using (show z ∈ closedBall (0:ℂ) 1 from closure_ball_subset_closedBall hz))
  have fits (t) (ht : t ∈ Icc 0 r) : MapsTo (Φ t) (closure D) V := by
    intro z hz
    by_cases e : 0 < t ∨ (r : ℂ) * z ≠ 0
    · exact (inside _ ht _ (fit z hz) e).1
    push Not at e
    have zero := le_antisymm e.1 ht.1
    simpa [Φ,line,zero,e.2] using hp
  have disc (t) (ht : t ∈ Icc 0 r) : p034_l04 (f ∘ Φ t) := by
    have d : Differentiable ℂ (Φ t) := by unfold Φ line; fun_prop
    have maps := fits t ht
    have half : (1/2 : ℂ) ∈ D := by norm_num [D,Chapter00.p009_l21.1]
    have center : (0 : ℂ) ∈ D := mem_ball_self one_pos
    refine ⟨⟨hol.comp d.differentiableOn (maps.mono_left subset_closure),
      1/2,half,0,center,?_⟩,hol.continuousOn.comp d.continuous.continuousOn maps⟩
    intro e
    have same := inj (maps (subset_closure half)) (maps (subset_closure center)) e
    have nz : (r:ℂ) * (1/2) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (by norm_num)
    exact (smul_ne_zero nz nv) (by simpa [Φ,line] using same)
  let t (i : ℕ) := r * (1 / (i + 1 : ℝ))
  have range (i) : t i ∈ Ioc 0 r := by
    refine ⟨by unfold t; positivity,?_⟩
    exact mul_le_of_le_one_right hr.le (div_le_self zero_le_one (by simp))
  have all (i) : MapsTo (f ∘ Φ (t i)) (closure D) A := fun z hz =>
    (inside _ (Ioc_subset_Icc_self (range i)) _ (fit z hz) (.inl (range i).1)).2
  have rim : MapsTo (f ∘ Φ 0) (frontier D) A := by
    intro z hz
    have e : ‖z‖ = 1 := by rw [Chapter00.p009_l21.2] at hz; exact hz
    have nz := mul_ne_zero (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne')
      (norm_pos_iff.mp (by rw [e]; norm_num : 0 < ‖z‖))
    exact (inside 0 (left_mem_Icc.mpr hr.le) _
      (fit _ (frontier_subset_closure hz)) (.inr nz)).2
  have lim : Tendsto t atTop (𝓝 0) := by
    simpa only [t,mul_zero] using (tendsto_const_nhds (x := r) |>.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  have uniform : TendstoUniformlyOn (fun i => f ∘ Φ (t i)) (f ∘ Φ 0) atTop (closure D) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    suffices near : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ z ∈ closure D,
        dist (f (Φ 0 z)) (f (Φ u z)) < ε from lim.eventually near
    have compact : IsCompact (closure D) := isBounded_ball.isCompact_closure
    apply compact.eventually_forall_of_forall_eventually
    intro z hz
    have cf := hol.continuousOn.continuousAt
      (o.mem_nhds (fits 0 (left_mem_Icc.mpr hr.le) hz))
    have left : ContinuousAt (fun q : ℝ × ℂ => f (Φ 0 q.2)) (0,z) := by
      exact cf.comp_of_eq
        (show ContinuousAt (fun q : ℝ × ℂ => Φ 0 q.2) (0,z) by unfold Φ line; fun_prop) rfl
    have right : ContinuousAt (fun q : ℝ × ℂ => f (Φ q.1 q.2)) (0,z) := by
      exact cf.comp_of_eq
        (show ContinuousAt (fun q : ℝ × ℂ => Φ q.1 q.2) (0,z) by unfold Φ line; fun_prop) rfl
    exact (left.dist right).eventually (gt_mem_nhds (by simpa using he))
  obtain ⟨s,hs,m⟩ := theorem_2_1_7 op (disc 0 (left_mem_Icc.mpr hr.le))
    (fun i => disc (t i) (Ioc_subset_Icc_self (range i))) all rim uniform
  exact ⟨s,hs,m (f p) ⟨0,subset_closure (mem_ball_self one_pos),by simp [Φ,line]⟩⟩

-- This is the continuity-principle finish in contact coordinates. It
-- does not assert that a negative Levi direction is already such a line.
theorem p077_l22 (sm : p054_l25 U) {p a v : Space n} (hp : p ∈ frontier U)
    (nv : v ≠ 0) (hit : p ∈ line a v '' Chapter00.UnitDisc)
    (sub : (line a v '' Chapter00.UnitDisc) \ {p} ⊆ U) :
    (∃ s > 0, ∃ V, patch U (ball p s) V) ∧ ¬ definition_2_1_1 U := by
  obtain ⟨w,r,hr,inside⟩ := inward_discs sm hp nv hit sub
  obtain ⟨s,hs,V,k⟩ := contactPatch isOpen_univ sm.1 (mem_univ p)
    (differentiableOn_id (𝕜 := ℂ)) Function.injective_id.injOn nv hr
    (w := w) (fun t ht z hz e => ⟨mem_univ _,inside t ht z hz e⟩)
  refine ⟨⟨s,hs,V,k⟩,fun h => hp.2 ?_⟩
  rw [sm.1.interior_eq]
  exact h.2 _ _ k (mem_ball_self hs)
abbrev TranslatedDiscContinuation := @p077_l22

-- Apply the argument inside any prescribed ball. Convexity makes
-- that ball a domain of holomorphy, so the resulting extension
-- neighborhood stays inside it as well.
lemma negativeLeviPatch {p v : Space n} {r : Space n → ℝ} {δ : ℝ}
    (pos : 0 < δ) (smooth : p054_l25 U) (definer : oriented ∞ U p r)
    (tangent : v ∈ p064_l110 r p) (negative : (p066_l90 r p v v).re < 0) :
    ∃ s > 0, ∃ C, patch (U ∩ ball p δ) (ball p s) C ∧ ball p s ⊆ ball p δ := by
  obtain ⟨V,T,f,g,_,w,R,hr,o,_,pv,chart,fixed,small,_,_,_,inside,_⟩ :=
    p076_l15 (ball_mem_nhds p pos) smooth definer tangent negative
  have nv : v ≠ 0 := by intro e; simp [e,p068_l03] at negative
  have hol := (map_iff o).mp chart.1
  have inj := chart.2.2.2.2.1.injOn
  obtain ⟨s,hs,C,k⟩ := contactPatch o (smooth.1.inter isOpen_ball) pv hol inj nv hr
    (w := w) (fun t ht z hz e => by
      have hit := inside t ht z hz e
      exact ⟨hit.1,hit.2,small hit.1⟩)
  rw [fixed] at k
  have ballDomain := exercise_2_1_7
    (show Chapter00.p006_l08 (ball p δ) from ⟨isOpen_ball,isConnected_ball pos⟩) (convex_ball _ _)
  exact ⟨s,hs,C,k,ballDomain.2 _ _ (k.enlarge inter_subset_right)⟩

theorem theorem_2_3_11 {p v : Space n} {r : Space n → ℝ}
    (smooth : p054_l25 U) (definer : oriented ∞ U p r)
    (tangent : v ∈ p064_l110 r p) (negative : (p066_l90 r p v v).re < 0) :
    (∃ s > 0, ∃ C, patch U (ball p s) C) ∧ ¬ definition_2_1_1 U := by
  obtain ⟨s,hs,C,k,_⟩ := negativeLeviPatch one_pos smooth definer tangent negative
  have extension := k.enlarge inter_subset_left
  refine ⟨⟨s,hs,C,extension⟩,fun h => definer.1.1.2 ?_⟩
  rw [smooth.1.interior_eq]
  exact h.2 _ _ extension (mem_ball_self hs)

abbrev TomatoCanPrinciple := @theorem_2_3_11

-- Page 77, after Exercise 2.3.19. A singular zero need not admit an
-- implicit parametrization. Instead, on the inside the reciprocal is
-- holomorphic. Continuation would make its product with f equal to
-- one even at the zero.
theorem p077_l41 {p : Space n} (smooth : p054_l25 U) (boundary : p ∈ frontier U)
    {W : Set (Space n)} {f : Space n → ℂ} (near : W ∈ 𝓝 p)
    (hol : DifferentiableOn ℂ f W) (zero : f p = 0)
    (avoids : ∀ x ∈ W ∩ U, f x ≠ 0) : definition_2_3_5 false U p := by
  obtain ⟨r,definer⟩ := smooth.2 p boundary
  obtain ⟨δ,positive,small⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨smooth,r,definer,?_⟩
  intro v _
  change 0 ≤ (p066_l90 r p v.val v.val).re
  by_contra! negative
  obtain ⟨s,hs,C,continuation,inside⟩ :=
    negativeLeviPatch positive smooth definer v.property negative
  have nonzero : ∀ x ∈ U ∩ ball p δ, f x ≠ 0 := fun x hx => avoids x ⟨small hx.2,hx.1⟩
  exact barrier continuation (hol.mono (inside.trans small))
    (hol.mono (inter_subset_right.trans small)) nonzero p (mem_ball_self hs) zero

abbrev HolomorphicSupportImpliesPseudoconvexity := @p077_l41

theorem exercise_2_5_4 (sm : p054_l25 U) {p a v : Space n} (hp : p ∈ frontier U)
    (nv : v ≠ 0) (hit : p ∈ line a v '' Chapter00.UnitDisc)
    (sub : (line a v '' Chapter00.UnitDisc) \ {p} ⊆ U) :
    ¬ p090_l22 U {f | p084_l03 U f} := by
  obtain ⟨w,r,hr,inside⟩ := inward_discs sm hp nv hit sub
  let F (q : ℝ × ℂ) := line (p + q.1 • w) v q.2
  have cf : Continuous F := by unfold F line; fun_prop
  let A := F '' (Icc (0:ℝ) r ×ˢ sphere (0:ℂ) r)
  have k : IsCompact A := (isCompact_Icc.prod (isCompact_sphere _ _)).image cf
  have rim : p090_l48 A U := by
    rw [p090_l48,k.isClosed.closure_eq]
    refine ⟨k,?_⟩
    rintro _ ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
    apply inside t ht u (sphere_subset_closedBall hu) (.inr ?_)
    rintro rfl
    exact hr.ne (by simpa using mem_sphere.mp hu)
  have lim : Tendsto (fun t : ℝ => p + t • w) (𝓝[>] 0) (𝓝 p) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => p + t • w) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0)
  intro convex
  apply hp.2
  rw [sm.1.interior_eq]
  apply (convex.2 _ rim).2
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht lt
  have ti : t ∈ Icc (0:ℝ) r := ⟨(show 0 < t from ht).le,lt.le⟩
  exact affine_hull (v := v) hr (fun u hu => inside t ti u hu (.inl ht))
    (fun u hu => ⟨(t,u),⟨ti,hu⟩,rfl⟩)
abbrev SmoothDiscContact := @exercise_2_5_4

private lemma compact_hole (hn : 2 ≤ n) (o : IsOpen U)
    (k : IsCompact K) (e : K.Nonempty) (s : K ⊆ U) : ¬ p098_l96 (U \ K) := by
  intro h
  apply exercise_2_5_3_higher hn o k e s
  refine ⟨h.1.1,fun A ha => (h.2 _ ha).mono ?_⟩
  intro x hx
  refine ⟨hx.1,fun f df M b => ?_⟩
  have t : p084_l03 (U \ K) (fun z => ↑‖f z‖) := by
    simpa only [Real.rpow_one] using exercise_2_4_23_b h.1.1 df (η := 1) one_pos
  exact EReal.coe_le_coe_iff.mp (hull_bound hx (f := fun z => ↑‖f z‖) t
    (fun y hy => EReal.coe_le_coe (b y hy)))

theorem exercise_2_6_12_a (hn : 2 ≤ n) (d : Chapter00.p006_l08 U)
    (k : IsCompact K) (e : K.Nonempty) (s : K ⊆ U) : ¬ p098_l96 (U \ K) :=
  compact_hole hn d.1 k e s
abbrev CompactHoleObstructsHolomorphicHulls := @exercise_2_6_12_a

theorem exercise_2_6_12_b (hn : 2 ≤ n) (b : Bornology.IsBounded U) (h : p098_l96 U) :
    IsConnected Uᶜ := by
  obtain ⟨r,hr,s⟩ := b.subset_ball_lt 0 0
  let E := {z : Space n | r < ‖z‖}
  have sub : E ⊆ Uᶜ := fun z hz hu =>
    (show r < ‖z‖ from hz).not_ge (mem_ball_zero_iff.mp (s hu)).le
  have c : IsConnected E := by
    have rank : 1 < Module.rank ℝ (Space n) := by
      rw [← Module.finrank_eq_rank]
      have : 1 < Module.finrank ℝ (Space n) := by
        simp [Space,p013_l04,Module.finrank_pi_fintype,Complex.finrank_real_complex]
        omega
      exact_mod_cast this
    let F (q : ℝ × Space n) := q.1 • q.2
    have eq : F '' (Ioi r ×ˢ sphere (0 : Space n) 1) = E := by
      ext z
      constructor
      · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
        change r < ‖t • x‖
        rw [norm_smul,Real.norm_of_nonneg (hr.trans ht).le,
          show ‖x‖ = 1 by simpa using mem_sphere.mp hx,mul_one]
        exact ht
      · intro hz
        have p := hr.trans (show r < ‖z‖ from hz)
        refine ⟨(‖z‖,‖z‖⁻¹ • z),⟨hz,?_⟩,smul_inv_smul₀ p.ne' z⟩
        simp [mem_sphere,norm_smul,abs_of_pos p,p.ne']
    rw [← eq]
    exact (isConnected_Ioi.prod (isConnected_sphere rank 0 zero_le_one)).image F
      (by unfold F; fun_prop)
  refine ⟨c.nonempty.mono sub,(isPreconnected_iff_subset_of_fully_disjoint_closed
    h.1.1.isClosed_compl).mpr ?_⟩
  intro A B ha hb cover dis
  have aux (V W : Set (Space n)) (v : IsClosed V) (w : IsClosed W)
      (cov : Uᶜ ⊆ V ∪ W) (sep : Disjoint V W) (far : E ⊆ V) : Uᶜ ⊆ V := by
    by_contra miss
    obtain ⟨x,hx,nx⟩ := not_subset.mp miss
    let K := Uᶜ ∩ W
    let D := (Uᶜ ∩ V)ᶜ
    have k : IsCompact K := by
      apply (isCompact_closedBall 0 r).of_isClosed_subset (h.1.1.isClosed_compl.inter w)
      intro z hz
      rw [mem_closedBall,dist_zero_right]
      exact le_of_not_gt fun t => disjoint_left.mp sep (far t) hz.2
    have dk : K ⊆ D := fun _ hz t => disjoint_left.mp sep t.2 hz.2
    have ne : K.Nonempty := ⟨x,hx,(cov hx).resolve_left nx⟩
    apply compact_hole hn (h.1.1.isClosed_compl.inter v).isOpen_compl k ne dk
    have eq : D \ K = U := by
      ext z
      constructor
      · intro hz
        by_contra e
        exact (cov e).elim (fun a => hz.1 ⟨e,a⟩) (fun a => hz.2 ⟨e,a⟩)
      · exact fun u => ⟨fun t => t.1 u,fun t => t.1 u⟩
    rwa [eq]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp c.isPreconnected A B ha hb
      (sub.trans cover) (by rw [dis.inter_eq,inter_empty]) with t|t
  · exact .inl (aux A B ha hb cover dis t)
  · exact .inr (aux B A hb ha (by rwa [union_comm]) dis.symm t)
abbrev BoundedHolomorphicComplement := @exercise_2_6_12_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
