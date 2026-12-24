import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.NormalGraph
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Approximation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Chapter01 Chapter02 Filter Metric Set Complex
open scoped Topology ContDiff

section Slices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Shrink every chart before gluing. If two smaller balls meet, the centre
-- of the smaller one belongs to both original balls.
theorem exercise_3_2_13_glue [CompleteSpace E] {M : Set E} (s : Hypersurface ∞ M)
    {f : E → ℂ} (localData : ∀ p ∈ M, ∃ (U : Set E) (F : E → ℂ), IsOpen U ∧
      p ∈ U ∧ DifferentiableOn ℂ F U ∧ EqOn F f (M ∩ U)) :
    ∃ (V : Set E) (F : E → ℂ), IsOpen V ∧ M ⊆ V ∧ DifferentiableOn ℂ F V ∧ EqOn F f M := by
  classical
  have cover (p : M) : ∃ (r : ℝ) (F : E → ℂ), 0 < r ∧
      DifferentiableOn ℂ F (ball p.val r) ∧ EqOn F f (M ∩ ball p.val r) := by
    obtain ⟨U,F,o,h,d,e⟩ := localData p p.property
    obtain ⟨r,hr,m⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds h)
    exact ⟨r,F,hr,d.mono m,fun _ h => e ⟨h.1,m h.2⟩⟩
  choose r G pos d e using cover
  let B (p : M) := ball p.val (r p/2)
  have sub (p : M) : B p ⊆ ball p.val (r p) := ball_subset_ball (half_lt_self (pos p)).le
  have agree (p q : M) : EqOn (G p) (G q) (B p ∩ B q) := by
    intro y hy
    let T := ball p.val (r p) ∩ ball q.val (r q)
    have o : IsOpen T := isOpen_ball.inter isOpen_ball
    have a : dist p.val q.val < r p/2 + r q/2 := by
      linarith [dist_triangle p.val y q.val,dist_comm p.val y,mem_ball.mp hy.1,mem_ball.mp hy.2]
    obtain ⟨x,m,t⟩ : (M ∩ T).Nonempty := by
      rcases le_total (r p) (r q) with h | h
      · exact ⟨p,p.property,mem_ball_self (pos p),mem_ball.mpr (by linarith)⟩
      exact ⟨q,q.property,mem_ball.mpr (by linarith [dist_comm p.val q.val]),mem_ball_self (pos q)⟩
    refine exercise_3_2_4_corrected s m
      ⟨o,⟨⟨_,t⟩,((convex_ball _ _).inter (convex_ball _ _)).isPreconnected⟩⟩ t
      ((d p).mono inter_subset_left) ((d q).mono inter_subset_right) ?_ ⟨sub p hy.1,sub q hy.2⟩
    filter_upwards [o.mem_nhds t] with z hz mz
    exact (e p ⟨mz,hz.1⟩).trans (e q ⟨mz,hz.2⟩).symm
  let V := ⋃ p, B p
  have index (x : V) := mem_iUnion.mp x.property
  choose i hi using index
  let F (x : E) := if h : x ∈ V then G (i ⟨x,h⟩) x else 0
  have eq (p : M) : EqOn F (G p) (B p) := by
    intro x hx
    have t : x ∈ V := mem_iUnion.mpr ⟨p,hx⟩
    simp only [F,dif_pos t]
    exact agree _ _ ⟨hi ⟨x,t⟩,hx⟩
  have centre (p : M) : p.val ∈ B p := mem_ball_self (half_pos (pos p))
  refine ⟨V,F,isOpen_iUnion fun _ => isOpen_ball,
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,centre _⟩,?_,?_⟩
  · intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact (((d p).differentiableAt (isOpen_ball.mem_nhds (sub p hp))).congr_of_eventuallyEq
      ((eq p).eventuallyEq_of_mem (isOpen_ball.mem_nhds hp))).differentiableWithinAt
  · intro x hx
    let p : M := ⟨x,hx⟩
    exact (eq p (centre p)).trans (e p ⟨hx,mem_ball_self (pos p)⟩)
abbrev GlueHypersurfaceGerms := @exercise_3_2_13_glue

theorem p127_l03 {ρ : ℂ × E → ℝ} {R : ℝ} (c : ContinuousOn ρ (sphere 0 R ×ˢ univ))
    (h : ∀ z ∈ sphere (0:ℂ) R, 0 < ρ (z,0)) :
    ∀ᶠ w in 𝓝 (0:E), ∀ z ∈ sphere (0:ℂ) R, 0 < ρ (z,w) := by
  let A := sphere (0:ℂ) R ×ˢ (univ : Set E)
  obtain ⟨U,o,e⟩ := continuousOn_iff'.mp c (Ioi 0) isOpen_Ioi
  have t : ∀ᶠ w in 𝓝 (0:E), ∀ z ∈ sphere (0:ℂ) R, (z,w) ∈ U := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have m : (z,(0:E)) ∈ U := by
      have q : (z,(0:E)) ∈ ρ ⁻¹' Ioi 0 ∩ A := ⟨h z hz,hz,trivial⟩
      rw [e] at q
      exact q.1
    exact (o.preimage (continuous_snd.prodMk continuous_fst)).mem_nhds m
  filter_upwards [t] with w hw z hz
  have q : (z,w) ∈ U ∩ A := ⟨hw z hz,hz,trivial⟩
  rw [← e] at q
  exact q.1
abbrev UniformPositiveRim := @p127_l03

theorem p127_l18 {D : Set ℂ} (o : IsOpen D) {r : ℂ → ℝ} (c : ContinuousOn r (closure D))
    (rim : ∀ z ∈ frontier D, 0 < r z) :
    frontier (D ∩ {z | r z < 0}) ⊆ D ∩ {z | r z = 0} := by
  let S := D ∩ {z | r z < 0}
  have s : S ⊆ closure D := inter_subset_left.trans subset_closure
  have le : closure S ⊆ r ⁻¹' Iic 0 := by
    intro z hz
    have h := closure_mono (show S ⊆ D from inter_subset_left) hz
    by_contra q
    have a : 0 < r z := lt_of_not_ge q
    obtain ⟨W,ow,e⟩ := continuousOn_iff'.mp c (Ioi 0) isOpen_Ioi
    have m : z ∈ r ⁻¹' Ioi 0 ∩ closure D := ⟨a,h⟩
    rw [e] at m
    obtain ⟨y,yw,ys⟩ := _root_.mem_closure_iff.mp hz _ ow m.1
    have t : y ∈ W ∩ closure D := ⟨yw,s ys⟩
    rw [← e] at t
    exact (show r y < 0 from ys.2).not_ge (show 0 < r y from t.1).le
  intro z hz
  have v : r z ≤ 0 := le (frontier_subset_closure hz)
  have m : z ∈ D := by
    by_contra h
    exact (rim z ⟨closure_mono (show S ⊆ D from inter_subset_left)
      (frontier_subset_closure hz),fun i => h (interior_subset i)⟩).not_ge v
  refine ⟨m,le_antisymm v (le_of_not_gt fun e => hz.2 ?_)⟩
  exact mem_interior_iff_mem_nhds.mpr (inter_mem (o.mem_nhds m)
    ((c.continuousAt (mem_of_superset (o.mem_nhds m) subset_closure)).preimage_mem_nhds
      (gt_mem_nhds e)))
abbrev SliceBoundaryOnZeroLevel := @p127_l18

-- Each point may use its own parameter domain. The error bound is
-- inherited from K, independently of the domain or the chosen disc.
theorem p127_l32 {n : ℕ} {K U S : Set (Space n)} (o : IsOpen U) (s : U ⊆ S)
    (fill : ∀ x ∈ S, x ∈ K ∨ ∃ (D : Set ℂ) (a : ℂ) (L : ℂ → Space n),
      Bornology.IsBounded D ∧ a ∈ closure D ∧ Differentiable ℂ L ∧ L a = x ∧
        MapsTo L (frontier D) K)
    {P : ℕ → Space n → ℂ} (d : ∀ k, Differentiable ℂ (P k))
    {f : Space n → ℂ} (h : TendstoUniformlyOn P f atTop K) :
    ∃ F, TendstoUniformlyOn P F atTop S ∧ ContinuousOn F S ∧
      DifferentiableOn ℂ F U ∧ EqOn F f (S ∩ K) := by
  have b : UniformCauchySeqOn P atTop S := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N,q⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn (ε/2) (half_pos hε)
    refine ⟨N,fun i hi j hj x hx => ?_⟩
    rcases fill x hx with m | ⟨D,a,L,bd,ha,dl,rfl,m⟩
    · exact (q i hi j hj x m).trans (half_lt_self hε)
    have g := ((d i).comp dl).sub ((d j).comp dl)
    rw [dist_eq_norm_sub]
    exact lt_of_le_of_lt (norm_le_of_forall_mem_frontier_norm_le bd g.diffContOnCl
      (C := ε/2) (fun z hz => by simpa [dist_eq_norm_sub] using
        (q i hi j hj _ (m hz)).le) ha) (half_lt_self hε)
  let F (x) := limUnder atTop (fun k => P k x)
  have t : TendstoUniformlyOn P F atTop S :=
    b.tendstoUniformlyOn_of_tendsto fun _ hx => (b.cauchySeq hx).tendsto_limUnder
  exact ⟨F,t,t.continuousOn (Eventually.of_forall fun k => (d k).continuous.continuousOn).frequently,
    joint o (holo_limit o (t.mono s).tendstoLocallyUniformlyOn
      fun k => of_joint o (d k).differentiableOn),
    fun _ hx => tendsto_nhds_unique (t.tendsto_at hx.1) (h.tendsto_at hx.2)⟩
abbrev ExtensionByFilledSlices := @p127_l32
end Slices

section Flat
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private lemma local_obstruction {U : Set (H × ℂ)} (o : IsOpen U) (s : SmoothBoundary U)
    (cv : Convex ℝ U) (b : frontier U = flat H) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ F, DiffContOnCl ℂ F (U ∩ ball 0 R) ∧ EqOn F flatCut (flat H ∩ ball 0 R) := by
  rintro ⟨F,d,eq⟩
  let V := U ∩ ball 0 R
  have ov : IsOpen V := o.inter isOpen_ball
  let p : H × ℂ := (0,(-R/2:ℝ))
  let q : H × ℂ := (0,(R/2:ℝ))
  have e : frontier V ∩ ball 0 R = flat H ∩ ball 0 R := by
    rw [← b]; exact frontier_inter_open_inter isOpen_ball
  have hp : p ∈ flat H ∩ ball 0 R := by
    simp [p,flat,mem_ball,Prod.norm_def,abs_of_pos hR,hR,half_lt_self hR]
  have hq : q ∈ flat H ∩ ball 0 R := by
    simp [q,flat,mem_ball,Prod.norm_def,abs_of_pos hR,hR,half_lt_self hR]
  obtain ⟨_,r⟩ := s.2 p (b.symm ▸ hp.1)
  have ext : p ∈ closure (closure V)ᶜ :=
    closure_mono (compl_subset_compl.mpr (closure_mono inter_subset_left)) (exterior_limit r)
  have z : ∀ᶠ x in 𝓝 p, x ∈ V → F x = 0 := by
    apply boundary_zero_near ov d ext
    have a : p.2.re < 0 := by simp [p,hR]; linarith
    filter_upwards [isOpen_ball.mem_nhds hp.2,
      (continuous_re.comp continuous_snd).continuousAt.preimage_mem_nhds (gt_mem_nhds a)]
      with x hx ht xf
    have m : x ∈ flat H ∩ ball 0 R := e ▸ (show x ∈ frontier V ∩ ball 0 R from ⟨xf,hx⟩)
    rw [eq m,flatCut,expNegInvGlue.zero_of_nonpos (show x.2.re ≤ 0 from le_of_lt ht),ofReal_zero]
  rw [← e] at hp hq
  obtain ⟨W,sub,ow,pw⟩ := _root_.mem_nhds_iff.mp z
  obtain ⟨x,xw,xv⟩ := _root_.mem_closure_iff.mp (frontier_subset_closure hp.1) _ ow pw
  have zero : EqOn F 0 V := by
    refine extend_germ ⟨ov,⟨⟨x,xv⟩,(cv.inter (convex_ball _ _)).isPreconnected⟩⟩
      d.differentiableOn (differentiableOn_const 0) xv ?_
    filter_upwards [ow.mem_nhds xw,ov.mem_nhds xv] with y yw yv using sub yw yv
  have a := zero.of_subset_closure d.continuousOn continuousOn_const subset_closure Subset.rfl
    (frontier_subset_closure hq.1)
  rw [e] at hq
  rw [eq hq] at a
  have t : expNegInvGlue (R/2) = 0 := by simpa [q,flatCut] using a
  exact (expNegInvGlue.pos_of_pos (half_pos hR)).ne' t

theorem exercise_3_4_7 [Nontrivial H] :
    Hypersurface ∞ (flat H) ∧ (0 : H × ℂ) ∈ flat H ∧
    ∀ W : Set (H × ℂ), IsOpen W → 0 ∈ W →
      SmoothCR (flat H ∩ W) flatCut ∧
      ∀ R > 0, ball 0 R ⊆ W →
      ∀ L ∈ ({height H,-height H} : Set (H × ℂ →L[ℝ] ℝ)),
        ¬ ∃ F, DiffContOnCl ℂ F (side L ∩ ball 0 R) ∧
          EqOn F flatCut (flat H ∩ ball 0 R) := by
  refine ⟨fun _ h => ⟨_,flat_eqn h⟩,by simp [flat],fun W o _ => ⟨?_,?_⟩⟩
  · have h : SmoothCR (flat H) flatCut := example_3_2_7.2.1
    refine ⟨fun x hx => ?_,fun x hx => ?_⟩
    · obtain ⟨_,V,v,u,d,e⟩ := flat_eqn (k := ∞) hx.1
      exact ⟨height H,hx,V ∩ W,inter_mem v (o.mem_nhds hx.2),u.inter o,d.mono inter_subset_left,
        fun y hy => ⟨(e y hy.1).1,by simp [hy.2,(e y hy.1).2]⟩⟩
    obtain ⟨G,⟨c,e⟩,a⟩ := h.2 x hx.1
    refine ⟨G,⟨c,e.mono fun _ q m => q m.1⟩,?_⟩
    rintro r ⟨_,V,v,u,d,t⟩
    exact a r ⟨hx.1,V ∩ W,inter_mem v (o.mem_nhds hx.2),u.inter o,d.mono inter_subset_left,
      fun y hy => ⟨(t y hy.1).1,by simpa [hy.2] using (t y hy.1).2⟩⟩
  · intro R hr _ L hL
    have l : Function.Surjective L ∧ {x | L x = 0} = flat H := by
      rcases hL with rfl | hL
      · exact ⟨height_surj,rfl⟩
      rw [mem_singleton_iff.mp hL]
      refine ⟨fun t => ?_,by ext x; simp [flat,height]⟩
      obtain ⟨x,hx⟩ := height_surj (H := H) (-t)
      exact ⟨x,by simp [hx]⟩
    obtain ⟨a,b,c⟩ := side_data L l.1
    exact local_obstruction a.1 b ((convex_Iio _).linear_preimage L.toLinearMap) (c.trans l.2) hr
abbrev LocalFailureOnBothSides := @exercise_3_4_7
end Flat

-- Expand the obstruction a little, then contract the closed domain
-- about the same interior point by the reciprocal factor.
theorem exercise_3_4_1_core {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [ProperSpace X] {U K : Set X} (o : IsOpen U) (b : Bornology.IsBounded U)
    (c : Convex ℝ U) {p : X} (hp : p ∈ U) (k : IsCompact K) (sub : K ⊆ U) :
    ∃ t ∈ Ioo (0:ℝ) 1,
      let h := fun x : X => (1-t) • p + t • x
      IsCompact (h '' closure U) ∧ h '' closure U ⊆ U ∧ K ⊆ h '' U := by
  let g (t : ℝ) (x : X) := p + t • (x-p)
  have near : ∀ᶠ t in 𝓝 (1:ℝ), ∀ x ∈ K, g t x ∈ U := by
    apply k.eventually_forall_of_forall_eventually
    intro x hx
    have a : Continuous (fun y : ℝ × X => g y.1 y.2) := by unfold g; fun_prop
    exact (o.preimage a).mem_nhds (by simpa [g,add_comm] using sub hx)
  obtain ⟨s,hs,w⟩ := ((eventually_mem_nhdsWithin (a := (1:ℝ)) (s := Ioi 1)).and
    (near.filter_mono nhdsWithin_le_nhds)).exists
  have sp : 0 < s := zero_lt_one.trans hs
  have lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  let h (x : X) := (1-s⁻¹) • p + s⁻¹ • x
  refine ⟨s⁻¹,⟨by positivity,lt⟩,b.isCompact_closure.image (show Continuous h by
    unfold h; fun_prop),?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact interior_subset (c.openSegment_interior_closure_subset_interior
      (show p ∈ interior U by rwa [o.interior_eq]) hx
        ⟨1-s⁻¹,s⁻¹,sub_pos.mpr lt,by positivity,by ring,rfl⟩)
  intro x hx
  refine ⟨g s x,w x hx,?_⟩
  change h (g s x) = x
  unfold h g
  rw [sub_smul,one_smul,smul_add,inv_smul_smul₀ sp.ne']
  abel
abbrev HomotheticInnerCore := @exercise_3_4_1_core

-- The boundary condition is invariant under invertible real linear
-- coordinate changes (Exercise 2.2.8). Transport to Euclidean space
-- for the normal-graph proof of convexity on p. 62, and transport the
-- line segments back to the original finite-dimensional normed space.
private lemma convexInCoordinates {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} (strong : p058_l55 true U) : Convex ℝ U := by
  let X := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : X ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [X])
  let V := L ⁻¹' U
  have op : IsOpen V := strong.1.1.preimage L.continuous
  have connected : IsConnected V := by
    rw [show V = L.symm '' U from (L.symm.toHomeomorph.image_eq_preimage_symm U).symm]
    exact strong.1.2.image L.symm L.symm.continuous.continuousOn
  have boundary (x) (hx : x ∈ frontier V) : definition_2_2_7 true V x := by
    have mem : L x ∈ frontier U := by
      change x ∈ L.toHomeomorph ⁻¹' frontier U
      rw [L.toHomeomorph.preimage_frontier]
      exact hx
    exact pull_curvature L.toHomeomorph L L.contDiff (fun _ => L.hasFDerivAt)
      (strong.2.2.2 _ mem)
  have weak : p058_l55 false V := by
    refine ⟨⟨op,connected⟩,⟨op,?_⟩,fun h => by contradiction,fun x hx => ?_⟩
    · intro x hx
      obtain ⟨_,r,orient,_⟩ := boundary x hx
      exact ⟨r,orient⟩
    obtain ⟨smooth,r,orient,pos⟩ := boundary x hx
    exact ⟨smooth,r,orient,fun v hv ne => le_of_lt (pos v hv ne)⟩
  have convex : Convex ℝ V := p062_l16 weak
  rw [← image_preimage_eq U L.surjective]
  exact convex.linear_image L.toLinearEquiv.toLinearMap

-- Page 128. A compact strongly convex core means the closure of a
-- strongly convex domain. Its interior contains the original obstruction.
theorem exercise_3_4_1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U K : Set E} (strong : p058_l55 true U)
    (k : p090_l48 K U) :
    ∃ V : Set E, p058_l55 true V ∧ closure K ⊆ V ∧ IsCompact (closure V) ∧
      Convex ℝ (closure V) ∧ closure V ⊆ U := by
  have convex := convexInCoordinates strong
  obtain ⟨p,hp⟩ := strong.1.2.nonempty
  obtain ⟨t,ht,compact,inside,enlarge⟩ := exercise_3_4_1_core strong.1.1
    (strong.2.2.1 rfl) convex hp k.1 k.2
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t ht.1.ne')
  let b := (1-t) • p
  let H := L.toHomeomorph.trans (Homeomorph.addLeft b)
  let V := H '' U
  have closureV : closure V = H '' closure U := (H.image_closure U).symm
  have small : IsCompact (closure V) := closureV.symm ▸ (show IsCompact (H '' closure U) from compact)
  have op : IsOpen V := H.isOpenMap _ strong.1.1
  have connected : IsConnected V := strong.1.2.image H H.continuous.continuousOn
  have curvature (q) (hq : q ∈ frontier V) : definition_2_2_7 true V q := by
    have eq : V = (fun x => L.symm x + L.symm (-b)) ⁻¹' U := by
      rw [show V = H.symm ⁻¹' U from H.image_eq_preimage_symm U]
      have inv : (H.symm : E → E) = fun x => L.symm x + L.symm (-b) := by
        funext x
        change L.symm (-b + x) = _
        rw [map_add,add_comm]
      rw [inv]
    have boundary : H.symm q ∈ frontier U := by
      change q ∈ H.symm ⁻¹' frontier U
      rw [H.symm.preimage_frontier,H.preimage_symm]
      exact hq
    rw [eq,exercise_2_2_8]
    rw [← map_add,add_comm q]
    exact strong.2.2.2 _ boundary
  have smooth : p054_l25 V := by
    refine ⟨op,fun q hq => ?_⟩
    obtain ⟨_,r,orient,_⟩ := curvature q hq
    exact ⟨r,orient⟩
  have result : p058_l55 true V :=
    ⟨⟨op,connected⟩,smooth,fun _ => small.isBounded.subset subset_closure,curvature⟩
  have convexV : Convex ℝ V := by
    intro x hx y hy a c ha hc total
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    refine ⟨a • u + c • v,convex hu hv ha hc total,?_⟩
    change b + L (a • u + c • v) = a • (b + L u) + c • (b + L v)
    rw [map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm (a • b),← add_smul,
      total,one_smul]
  exact ⟨V,result,enlarge,small,convexV.closure,by rw [closureV]; exact inside⟩

abbrev StronglyConvexInnerCore := @exercise_3_4_1

section Collar

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U : Set E} {f g : E → ℂ}

-- Only the original boundary is smooth. Artificial edges of the ball
-- intersection are avoided by applying the local step of p116_l19.
private lemma inwardAgreement (smooth : SmoothBoundary U) (convex : Convex ℝ U)
    {T : Set E} (o : IsOpen T) (cv : Convex ℝ T) (hit : (frontier U ∩ T).Nonempty)
    (df : DiffContOnCl ℂ f (U ∩ T)) (dg : DiffContOnCl ℂ g (U ∩ T))
    (eq : EqOn f g (frontier U ∩ T)) : EqOn f g (closure U ∩ T) := by
  obtain ⟨p,hp,pt⟩ := hit
  obtain ⟨_,orient⟩ := smooth.2 p hp
  let V := U ∩ T
  have op : IsOpen V := smooth.1.inter o
  have ext : p ∈ closure (closure V)ᶜ :=
    closure_mono (compl_subset_compl.mpr (closure_mono inter_subset_left)) (exterior_limit orient)
  have near : ∀ᶠ x in 𝓝 p, x ∈ V → f x - g x = 0 := by
    apply boundary_zero_near op (f := fun z => f z - g z)
      ⟨df.differentiableOn.sub dg.differentiableOn,df.continuousOn.sub dg.continuousOn⟩ ext
    filter_upwards [o.mem_nhds pt] with y yt yf
    have h : y ∈ frontier U ∩ T :=
      (frontier_inter_open_inter o : frontier (U ∩ T) ∩ T = frontier U ∩ T) ▸
        (show y ∈ frontier (U ∩ T) ∩ T from ⟨yf,yt⟩)
    exact sub_eq_zero.mpr (eq h)
  obtain ⟨W,sub,w,pw⟩ := _root_.mem_nhds_iff.mp near
  obtain ⟨x,⟨xw,xt⟩,xu⟩ := mem_closure_iff.mp hp.1 _ (w.inter o) ⟨pw,pt⟩
  have xv : x ∈ V := ⟨xu,xt⟩
  have onV : EqOn f g V := by
    refine extend_germ ⟨op,⟨⟨x,xv⟩,(convex.inter cv).isPreconnected⟩⟩
      df.differentiableOn dg.differentiableOn xv ?_
    filter_upwards [w.mem_nhds xw,op.mem_nhds xv] with y yw yv using sub_eq_zero.mp (sub yw yv)
  rintro y ⟨hy,yt⟩
  by_cases yu : y ∈ U
  · exact onV ⟨yu,yt⟩
  exact eq ⟨⟨hy,fun h => yu (interior_subset h)⟩,yt⟩

end Collar

-- Supplied gluing step on p. 128, after local inward extensions have
-- been obtained. Halving every radius makes overlap of two smaller
-- balls imply that an original centre belongs to both larger balls.
theorem p128_l12 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {U : Set X} (strong : p058_l55 true U) {f : X → ℂ}
    (inward : ∀ p ∈ frontier U, ∃ (W : Set X) (G : X → ℂ),
      IsOpen W ∧ p ∈ W ∧ DifferentiableOn ℂ G (U ∩ W) ∧
      ContinuousOn G (closure U ∩ W) ∧ EqOn G f (frontier U ∩ W)) :
    ∃ (K : Set X) (F : X → ℂ), IsCompact K ∧ K ⊆ U ∧
      DifferentiableOn ℂ F (U \ K) ∧ ContinuousOn F (closure U \ K) ∧ EqOn F f (frontier U) := by
  classical
  have convex := convexInCoordinates strong
  let M := frontier U
  have cover (p : M) : ∃ (r : ℝ) (G : X → ℂ), 0 < r ∧
      DifferentiableOn ℂ G (U ∩ ball p.val r) ∧
      ContinuousOn G (closure U ∩ closedBall p.val r) ∧
      EqOn G f (M ∩ ball p.val r) := by
    obtain ⟨W,G,o,pt,d,c,e⟩ := inward p p.property
    obtain ⟨r,pos,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds pt)
    have sub := ball_subset_closedBall.trans fit
    exact ⟨r,G,pos,d.mono (inter_subset_inter_right _ sub),
      c.mono (inter_subset_inter_right _ fit),e.mono (inter_subset_inter_right _ sub)⟩
  choose r G pos d c e using cover
  let B (p : M) := ball p.val (r p / 2)
  have sub (p : M) : B p ⊆ ball p.val (r p) := ball_subset_ball (half_lt_self (pos p)).le
  have agree (p q : M) : EqOn (G p) (G q) (closure U ∩ (B p ∩ B q)) := by
    rintro y ⟨cl,yp,yq⟩
    let T := ball p.val (r p) ∩ ball q.val (r q)
    have hit : (M ∩ T).Nonempty := by
      have distBound : dist p.val q.val < r p/2 + r q/2 := by
        linarith [dist_triangle p.val y q.val,dist_comm p.val y,mem_ball.mp yp,mem_ball.mp yq]
      rcases le_total (r p) (r q) with h|h
      · exact ⟨p,p.property,mem_ball_self (pos p),mem_ball.mpr (by linarith)⟩
      exact ⟨q,q.property,mem_ball.mpr (by linarith [dist_comm p.val q.val]),mem_ball_self (pos q)⟩
    have reg (a : M) (s : T ⊆ ball a.val (r a)) : DiffContOnCl ℂ (G a) (U ∩ T) :=
      ⟨(d a).mono (inter_subset_inter_right _ s),(c a).mono
        (closure_inter_subset.trans (inter_subset_inter_right _
          ((closure_mono s).trans closure_ball_subset_closedBall)))⟩
    refine inwardAgreement strong.2.1 convex (isOpen_ball.inter isOpen_ball)
      ((convex_ball _ _).inter (convex_ball _ _)) hit (reg p inter_subset_left)
      (reg q inter_subset_right) ?_ ⟨cl,sub p yp,sub q yq⟩
    exact fun z hz => (e p ⟨hz.1,hz.2.1⟩).trans (e q ⟨hz.1,hz.2.2⟩).symm
  let V := ⋃ p, B p
  have op : IsOpen V := isOpen_iUnion fun _ => isOpen_ball
  have covers : M ⊆ V := fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩,mem_ball_self (half_pos (pos _))⟩
  have index (x : V) := mem_iUnion.mp x.property
  choose i hi using index
  let F (x : X) := if h : x ∈ V then G (i ⟨x,h⟩) x else 0
  have eq (p : M) : EqOn F (G p) (closure U ∩ B p) := by
    intro x hx
    have inside : x ∈ V := mem_iUnion.mpr ⟨p,hx.2⟩
    simp only [F,dif_pos inside]
    exact agree _ _ ⟨hx.1,hi ⟨x,inside⟩,hx.2⟩
  let K := closure U \ V
  have compact : IsCompact K := (strong.2.2.1 rfl).isCompact_closure.diff op
  have outside {x} (cl : x ∈ closure U) (miss : x ∉ K) : x ∈ V :=
    Classical.byContradiction fun h => miss ⟨cl,h⟩
  refine ⟨K,F,compact,?_,?_,?_,?_⟩
  · intro x hx
    by_contra out
    exact hx.2 (covers ⟨hx.1,fun h => out (interior_subset h)⟩)
  · rintro x ⟨xu,miss⟩
    obtain ⟨p,xp⟩ := mem_iUnion.mp (outside (subset_closure xu) miss)
    have near := (strong.1.1.inter isOpen_ball).mem_nhds ⟨xu,sub p xp⟩
    apply DifferentiableAt.differentiableWithinAt
    refine ((d p).differentiableAt near).congr_of_eventuallyEq ?_
    filter_upwards [strong.1.1.mem_nhds xu,isOpen_ball.mem_nhds xp] with y yu yp
    exact eq p ⟨subset_closure yu,yp⟩
  · rintro x ⟨cl,miss⟩
    obtain ⟨p,xp⟩ := mem_iUnion.mp (outside cl miss)
    have near : closure U ∩ B p ∈ 𝓝[closure U \ K] x :=
      inter_mem (mem_of_superset self_mem_nhdsWithin sdiff_subset)
        (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds xp))
    have small := (c p).mono (inter_subset_inter_right _ ((sub p).trans ball_subset_closedBall))
    exact ((small x ⟨cl,xp⟩).mono_of_mem_nhdsWithin near).congr_of_eventuallyEq
      ((eq p).eventuallyEq_of_mem near) (eq p ⟨cl,xp⟩)
  · intro x hx
    obtain ⟨p,xp⟩ := mem_iUnion.mp (covers hx)
    exact (eq p ⟨hx.1,xp⟩).trans (e p ⟨hx,sub p xp⟩)

abbrev GlueInwardExtensions := @p128_l12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
