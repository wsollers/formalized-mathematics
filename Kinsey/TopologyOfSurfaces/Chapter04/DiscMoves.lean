import Kinsey.TopologyOfSurfaces.Chapter04.ArbitrarySums
import Kinsey.TopologyOfSurfaces.Chapter10.Annuli

/-!
Any two closed discs in a connected surface correspond under a homeomorphism of the
surface, so it does not matter which disc is removed.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric Bornology
open Chapter10.Tiling (Loop inside inside_unique loop_of_map round_off)
noncomputable section

lemma circle_loop {r : ℝ} (hr : 0 < r) : Loop (sphere (0:ℂ) r) ∧ inside (sphere (0:ℂ) r) = ball 0 r := by
  have h : range (fun z : Circle => (r:ℂ)*(z:ℂ)) = sphere (0:ℂ) r := by
    ext w
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z,rfl⟩
      rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg hr.le]
    · intro hw
      refine ⟨⟨w/r,mem_sphere_zero_iff_norm.mpr (by
        rw [norm_div,hw,Complex.norm_real,Real.norm_of_nonneg hr.le,div_self hr.ne'])⟩,?_⟩
      exact mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hr.ne')
  have l : Loop (sphere (0:ℂ) r) := by
    rw [← h]
    refine loop_of_map ?_ fun x y e =>
      Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') e)
    exact continuous_const.mul
      (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ))
  refine ⟨l,inside_unique l isOpen_ball
    ⟨⟨0,mem_ball_self hr⟩,(convex_ball 0 r).isPreconnected⟩ isBounded_ball
    (fun z hz k => (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp k)) ?_⟩
  rw [frontier_ball _ hr.ne']

/-- Two open planes with a common centre: a small disc of the first can be made the unit disc of
either, moving nothing far away. -/
lemma round_pair {X : Type} [TopologicalSpace X] [T2Space X] {P G : ℂ → X} (hP : IsOpenEmbedding P)
    (hG : IsOpenEmbedding G) (ha : P 0 = G 0) : ∃ (r : ℝ) (E D : ℂ ≃ₜ ℂ) (T : Set ℂ),
      (∀ z ∉ closedBall (0:ℂ) 2, E z = z) ∧ (∀ z ∉ closedBall (0:ℂ) 2, D z = z) ∧
      E '' ball 0 r = ball 0 1 ∧ G '' T = P '' ball 0 r ∧ D '' T = ball 0 1 := by
  have oU : IsOpen (P ⁻¹' (G '' ball 0 2)) :=
    (hG.isOpenMap _ isOpen_ball).preimage hP.continuous
  obtain ⟨s,s0,hs⟩ := Metric.isOpen_iff.mp oU 0 ⟨0,mem_ball_self two_pos,ha.symm⟩
  let r := min (s/2) 1
  have r0 : 0 < r := lt_min (by linarith) one_pos
  have rs : closedBall (0:ℂ) r ⊆ ball 0 s :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have r1 : r ≤ 1 := min_le_right _ _
  obtain ⟨lr,ir⟩ := circle_loop r0
  obtain ⟨E,hE,fE⟩ := round_off lr fun z hz => by
    rw [mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hz]; linarith
  have land (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : ∃ w ∈ ball (0:ℂ) 2, G w = P z := hs (rs hz)
  have cJ : Loop (G ⁻¹' (P '' sphere 0 r)) := by
    obtain ⟨g,cg,ig,eg⟩ := lr.map
    have over (u : Circle) : ∃ w, G w = P (g u) := by
      obtain ⟨w,-,e⟩ := land (g u) (sphere_subset_closedBall (eg ▸ mem_range_self u))
      exact ⟨w,e⟩
    choose j hj using over
    have jc : Continuous j := by
      rw [hG.isEmbedding.continuous_iff]
      have : G ∘ j = P ∘ g := funext hj
      rw [this]
      exact hP.continuous.comp cg
    have : range j = G ⁻¹' (P '' sphere 0 r) := by
      ext w
      constructor
      · rintro ⟨u,rfl⟩; exact ⟨g u,eg ▸ mem_range_self u,(hj u).symm⟩
      · rintro ⟨z,hz,e⟩
        obtain ⟨u,rfl⟩ := eg.ge hz
        exact ⟨u,hG.injective ((hj u).trans e)⟩
    rw [← this]
    exact loop_of_map jc fun u v e => ig (hP.injective ((hj u).symm.trans ((congrArg G e).trans (hj v))))
  have sub {T : Set ℂ} (hT : T ⊆ closedBall 0 r) : G ⁻¹' (P '' T) ⊆ ball 0 2 := by
    rintro w ⟨z,hz,e⟩
    obtain ⟨v,hv,e'⟩ := land z (hT hz)
    exact hG.injective (e'.trans e) ▸ hv
  have whole {T : Set ℂ} (hT : T ⊆ closedBall 0 r) :
      G '' (G ⁻¹' (P '' T)) = P '' T := by
    refine image_preimage_eq_of_subset ?_
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨v,-,e⟩ := land z (hT hz)
    exact ⟨v,e⟩
  have iJ : inside (G ⁻¹' (P '' sphere 0 r)) = G ⁻¹' (P '' ball 0 r) := by
    refine inside_unique cJ ((hP.isOpenMap _ isOpen_ball).preimage hG.continuous) ⟨?_,?_⟩
      (isBounded_ball.subset (sub ball_subset_closedBall)) ?_ ?_
    · obtain ⟨w,-,e⟩ := land 0 (mem_closedBall_self r0.le)
      exact ⟨w,0,mem_ball_self r0,e.symm⟩
    · rw [← hG.isInducing.isPreconnected_image,whole ball_subset_closedBall]
      exact (convex_ball 0 r).isPreconnected.image _ hP.continuous.continuousOn
    · rintro w ⟨x,hx,e⟩ ⟨y,hy,e'⟩
      obtain rfl := hP.injective (e.trans e'.symm)
      exact (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy)
    · have cl : closure (G ⁻¹' (P '' ball 0 r)) ⊆ G ⁻¹' (P '' closedBall 0 r) :=
        closure_minimal (preimage_mono (image_mono ball_subset_closedBall))
          (((isCompact_closedBall 0 r).image hP.continuous).isClosed.preimage hG.continuous)
      rw [((hP.isOpenMap _ isOpen_ball).preimage hG.continuous).frontier_eq]
      rintro w ⟨k,n⟩
      obtain ⟨z,hz,e⟩ := cl k
      refine ⟨z,?_,e⟩
      rcases (mem_closedBall_zero_iff.mp hz).lt_or_eq with l | l
      · exact (n ⟨z,mem_ball_zero_iff.mpr l,e⟩).elim
      · exact mem_sphere_zero_iff_norm.mpr l
  obtain ⟨D,hD,fD⟩ := round_off cJ (sub sphere_subset_closedBall)
  exact ⟨r,E,D,_,fE,fD,ir ▸ hE,whole ball_subset_closedBall,iJ ▸ hD⟩

/-- Round discs of two open planes in a connected surface correspond. -/
theorem plane_move {X : Type} [TopologicalSpace X] [ConnectedSpace X] (hX : Surface X)
    {F G : ℂ → X} (hF : IsOpenEmbedding F) (hG : IsOpenEmbedding G) :
    ∃ e : X ≃ₜ X, e '' (F '' ball 0 1) = G '' ball 0 1 := by
  letI : T2Space X := hX.1
  obtain ⟨a,ha⟩ := homogeneous hX (F 0) (G 0)
  have hP : IsOpenEmbedding (a ∘ F) := a.isOpenEmbedding.comp hF
  obtain ⟨r,E,D,T,fE,fD,iE,eT,iD⟩ := round_pair hP hG ha
  obtain ⟨b,hb⟩ := spread_homeomorph hP E (isCompact_closedBall 0 2) fE
  obtain ⟨c,hc⟩ := spread_homeomorph hG D (isCompact_closedBall 0 2) fD
  have e1 : b '' ((a ∘ F) '' ball 0 r) = (a ∘ F) '' ball 0 1 := by
    rw [← iE,image_image,image_image]
    exact image_congr fun z _ => hb z
  have e2 : c '' ((a ∘ F) '' ball 0 r) = G '' ball 0 1 := by
    rw [← eT,← iD,image_image,image_image]
    exact image_congr fun z _ => hc z
  refine ⟨a.trans (b.symm.trans c),?_⟩
  rw [← e2]
  have e3 : b.symm '' ((a ∘ F) '' ball 0 1) = (a ∘ F) '' ball 0 r := by
    rw [← e1,image_image]
    simp only [b.symm_apply_apply,image_id']
  rw [← e3,image_image,image_image,image_image]
  rfl

lemma Patch.core_closure {X : Type} [TopologicalSpace X] [T2Space X] (p : Patch X) :
    closure p.core = range p.map := by
  have d : closure {z : Chapter01.Disc | ‖z.val‖ < 1} = univ := by
    refine eq_univ_of_forall fun z => ?_
    have one : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
      rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one,le_rfl⟩
    let f : unitInterval → Chapter01.Disc := fun t => ⟨(t:ℝ)*z.val,by
      rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.mp z.2)⟩
    have fc : Continuous f := by fun_prop
    have one : (1:unitInterval) ∈ closure {t : unitInterval | (t:ℝ) < 1} := by
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      have : Subtype.val '' {t : unitInterval | (t:ℝ) < 1} = Ico (0:ℝ) 1 := by
        ext t
        exact ⟨by rintro ⟨t,ht,rfl⟩; exact ⟨t.2.1,ht⟩,fun h => ⟨⟨t,h.1,h.2.le⟩,h.2,rfl⟩⟩
      change (1:ℝ) ∈ closure (Subtype.val '' {t : unitInterval | (t:ℝ) < 1})
      rw [this]; exact one
    have := map_mem_closure fc one (t := {z : Chapter01.Disc | ‖z.val‖ < 1}) fun t ht => by
      change ‖((t:ℝ):ℂ)*z.val‖ < 1
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right t.2.1 (mem_closedBall_zero_iff.mp z.2)).trans_lt ht
    convert this using 1
    exact Subtype.ext (by change z.val = ((1:ℝ):ℂ)*z.val; rw [Complex.ofReal_one,one_mul])
  rw [Patch.core,p.embedding.continuous.isClosedMap.closure_image_eq_of_continuous
    p.embedding.continuous,d,image_univ]

/-- Any two closed discs in a connected surface correspond under a homeomorphism. -/
theorem disc_move {X : Type} [TopologicalSpace X] [ConnectedSpace X] (hX : Surface X)
    (p q : Patch X) : ∃ (e : X ≃ₜ X) (φ : Circle ≃ₜ Circle), e '' p.core = q.core ∧
      ∀ z, e (p.map (Chapter01.rim z)) = q.map (Chapter01.rim (φ z)) := by
  letI : T2Space X := hX.1
  obtain ⟨F,hF,-,cF⟩ := plane_patch p fun x _ => hX.2 x
  obtain ⟨G,hG,-,cG⟩ := plane_patch q fun x _ => hX.2 x
  obtain ⟨e,he⟩ := plane_move hX hF hG
  rw [cF,cG] at he
  have all : e '' range p.map = range q.map := by
    rw [← p.core_closure,← q.core_closure,e.image_closure,he]
  have edge (r : Patch X) : range (fun z => r.map (Chapter01.rim z)) = range r.map \ r.core := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨mem_range_self _,(r.edge z).2⟩
    · rintro ⟨⟨z,rfl⟩,n⟩
      have h : ‖z.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.2)
        (not_lt.mp fun h => n ⟨z,h,rfl⟩)
      obtain ⟨u,rfl⟩ := rim_of h
      exact ⟨u,rfl⟩
  have emb (r : Patch X) : IsEmbedding fun z : Circle => r.map (Chapter01.rim z) := by
    have rc : Continuous Chapter01.rim := by unfold Chapter01.rim; fun_prop
    have ri : Injective Chapter01.rim := fun x y h =>
      Circle.ext (congrArg (fun u : Chapter01.Disc => (u:ℂ)) h)
    exact r.embedding.comp (rc.isClosedEmbedding ri).isEmbedding
  have m : e '' range (fun z => p.map (Chapter01.rim z)) = range fun z => q.map (Chapter01.rim z) := by
    rw [edge,edge,image_sdiff e.injective,all,he]
  let φ := ((emb p).toHomeomorph.trans (e.image _)).trans
    ((Homeomorph.setCongr m).trans (emb q).toHomeomorph.symm)
  refine ⟨e,φ,he,fun z => ?_⟩
  have := congrArg Subtype.val ((emb q).toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr m (e.image _ ((emb p).toHomeomorph z))))
  exact this.symm

end
end Kinsey.TopologyOfSurfaces.Chapter04
