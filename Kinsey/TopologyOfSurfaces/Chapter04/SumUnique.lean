import Kinsey.TopologyOfSurfaces.Chapter04.CircleTurns
import Kinsey.TopologyOfSurfaces.Chapter04.SumModels

/-!
When a connected sum does not depend on the discs or on the map which joins their
boundaries. Any two discs correspond under a homeomorphism of the surface, so only the
direction of the gluing matters; it does not matter either when one of the surfaces has
a homeomorphism which reverses a disc, as the projective plane has.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
noncomputable section

private lemma spread_rel {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} (g : α → β)
    (h : ∀ x y, r x y → s (g x) (g y)) {x y : α} (e : Relation.EqvGen r x y) :
    Relation.EqvGen s (g x) (g y) := by
  induction e with
  | rel x y k => exact .rel _ _ (h x y k)
  | refl x => exact .refl _
  | symm x y _ k => exact .symm _ _ k
  | trans x y z _ _ k l => exact .trans _ _ _ k l

/-- Homeomorphisms of the two pieces which respect the seams join. -/
lemma glue_congr {A B A' B' I J : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {a : I → A} {b : I → B} {a' : J → A'} {b' : J → B'}
    (e : A ≃ₜ A') (f : B ≃ₜ B') (s : I ≃ J) (ha : ∀ i, e (a i) = a' (s i))
    (hb : ∀ i, f (b i) = b' (s i)) : Nonempty (Glue a b ≃ₜ Glue a' b') := by
  let g := e.sumCongr f
  have go : ∀ x y, seam a b x y → seam a' b' (g x) (g y) := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨s i,congrArg Sum.inl (ha i),congrArg Sum.inr (hb i)⟩
  have back : ∀ x y, seam a' b' x y → seam a b (g.symm x) (g.symm y) := by
    rintro _ _ ⟨j,rfl,rfl⟩
    refine ⟨s.symm j,congrArg Sum.inl (e.symm_apply_eq.mpr ?_),congrArg Sum.inr (f.symm_apply_eq.mpr ?_)⟩
    · rw [ha,s.apply_symm_apply]
    · rw [hb,s.apply_symm_apply]
  refine ⟨{
    toFun := Quotient.map g fun _ _ h => spread_rel g go h
    invFun := Quotient.map g.symm fun _ _ h => spread_rel g.symm back h
    left_inv := by rintro ⟨x⟩; exact congrArg (Quotient.mk _) (g.symm_apply_apply x)
    right_inv := by rintro ⟨x⟩; exact congrArg (Quotient.mk _) (g.apply_symm_apply x)
    continuous_toFun := g.continuous.quotient_map' _
    continuous_invFun := g.symm.continuous.quotient_map' _ }⟩

/-- Every homeomorphism of the boundary of a disc extends to the whole space. -/
def Flexible (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (q : Patch X) (θ : Circle ≃ₜ Circle), ∃ e : X ≃ₜ X, e '' q.core = q.core ∧
    ∀ z, e (q.map (Chapter01.rim z)) = q.map (Chapter01.rim (θ z))

/-- One disc turned over by a homeomorphism is enough. -/
theorem flexible_of_reverse {X : Type} [TopologicalSpace X] [ConnectedSpace X] (hX : Surface X)
    (p : Patch X) (c : X ≃ₜ X) (cc : c '' p.core = p.core)
    (cr : ∀ z, c (p.map (Chapter01.rim z)) = p.map (Chapter01.rim z⁻¹)) : Flexible X := by
  intro q θ
  rcases turning_or θ with h | h
  · exact twist_edge hX q h
  obtain ⟨m,φ,mc,mr⟩ := disc_move hX p q
  let ρ : Circle ≃ₜ Circle := (φ.symm.trans (Homeomorph.inv Circle)).trans φ
  have rc (z : Circle) : m (c (m.symm (q.map (Chapter01.rim z)))) = q.map (Chapter01.rim (ρ z)) := by
    have : m.symm (q.map (Chapter01.rim z)) = p.map (Chapter01.rim (φ.symm z)) := by
      rw [m.symm_apply_eq,mr,φ.apply_symm_apply]
    rw [this,cr,mr]
    rfl
  have mc' : m.symm '' q.core = p.core := by
    rw [← mc,image_image]; simp
  have rt : Turning fun z => (ρ z)⁻¹ := by
    rcases turning_or φ with k | k
    · exact k.mirror.comp k.symm
    · let ψ : Circle ≃ₜ Circle := φ.trans (Homeomorph.inv Circle)
      have l : Turning ψ := k
      refine (congrArg Turning (funext fun z => ?_)).mp (l.comp l.symm.mirror)
      change (φ (φ.symm z⁻¹⁻¹)⁻¹)⁻¹ = (φ (φ.symm z)⁻¹)⁻¹
      rw [inv_inv]
  let σ' : Circle ≃ₜ Circle := ρ.trans (Homeomorph.inv Circle)
  have sT : Turning σ' := rt
  obtain ⟨t,tc,tr⟩ := twist_edge hX q (sT.symm.comp h)
  refine ⟨t.trans ((m.symm.trans c).trans m),?_,fun z => ?_⟩
  · change (fun x => m (c (m.symm (t x)))) '' q.core = q.core
    rw [show (fun x => m (c (m.symm (t x)))) = m ∘ (c ∘ (m.symm ∘ t)) from rfl,image_comp,image_comp,
      image_comp,tc,mc',cc,mc]
  · change m (c (m.symm (t _))) = _
    rw [tr,rc]
    change q.map (Chapter01.rim (ρ (ρ.symm ((θ z)⁻¹)⁻¹))) = _
    rw [inv_inv,ρ.apply_symm_apply]

/-- A disc carried back along a homeomorphism. -/
private def pulled {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (p : Patch Y) :
    Patch X where
  map := e.symm ∘ p.map
  embedding := e.symm.isEmbedding.comp p.embedding
  openCore := by rw [image_comp]; exact e.symm.isOpenMap _ p.openCore

private lemma rest_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : Patch X}
    {q : Patch Y} (e : X ≃ₜ Y) (h : e '' p.core = q.core) (θ : Circle → Circle)
    (r : ∀ z, e (p.map (Chapter01.rim z)) = q.map (Chapter01.rim (θ z))) :
    ∃ f : p.rest ≃ₜ q.rest, ∀ z, f (p.edge z) = q.edge (θ z) := by
  refine ⟨(e.image _).trans (Homeomorph.setCongr (by rw [image_compl_eq e.bijective,h])),fun z => ?_⟩
  exact Subtype.ext (r z)

/-- If every boundary map extends in one of the surfaces, the connected sum depends on
neither the discs nor the gluing. -/
theorem sum_unique {X Y X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X']
    [TopologicalSpace Y'] [ConnectedSpace X] [ConnectedSpace Y] (hX : Surface X) (hY : Surface Y)
    (hX' : Surface X') (hY' : Surface Y') (free : Flexible Y) (e : X ≃ₜ X') (f : Y ≃ₜ Y')
    (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) (p' : Patch X') (q' : Patch Y')
    (φ' : Circle ≃ₜ Circle) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ ConnectedSum hX' hY' p' q' φ') := by
  obtain ⟨m,α,mc,mr⟩ := disc_move hX p (pulled e p')
  obtain ⟨n,β,nc,nr⟩ := disc_move hY q (pulled f q')
  obtain ⟨t,tc,tr⟩ := free (pulled f q') (β.symm.trans ((φ.symm.trans α).trans φ'))
  have pc {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (p : Patch B) :
      e '' (pulled e p).core = p.core := by
    change e '' ((e.symm ∘ p.map) '' _) = p.map '' _
    rw [← image_comp]
    refine image_congr fun z _ => ?_
    exact e.apply_symm_apply _
  obtain ⟨a,ha⟩ := rest_homeo (q := p') (m.trans e) (by
    change (e ∘ m) '' _ = _
    rw [image_comp,mc,pc]) α fun z => by
      change e (m _) = _
      rw [mr]; exact e.apply_symm_apply _
  obtain ⟨b,hb⟩ := rest_homeo (q := q') ((n.trans t).trans f) (by
    change (f ∘ (t ∘ n)) '' _ = _
    rw [image_comp,image_comp,nc,tc,pc]) (fun z => φ' (α (φ.symm z))) fun z => by
      change f (t (n _)) = _
      rw [nr,tr]
      refine (f.apply_symm_apply _).trans ?_
      change q'.map (Chapter01.rim (φ' (α (φ.symm (β.symm (β z)))))) = _
      rw [β.symm_apply_apply]
  exact glue_congr a b α.toEquiv ha fun z => by
    change b (q.edge (φ z)) = q'.edge (φ' (α z))
    rw [hb,φ.symm_apply_apply]

/-- The disc of radius one half in the middle of the projective plane. -/
def middle : Patch ProjectivePlane where
  map z := project ⟨(1/2:ℂ)*z.val,by
    rw [mem_closedBall_zero_iff,norm_mul]
    have := mem_closedBall_zero_iff.mp z.2
    norm_num; linarith⟩
  embedding := by
    refine (Continuous.isClosedEmbedding (project_cont.comp (by fun_prop)) ?_).isEmbedding
    intro z w h
    rcases (figure_4_29.1 _ _).mp h with k | ⟨k,-⟩
    · exact Subtype.ext (mul_left_cancel₀ (by norm_num) (congrArg Subtype.val k))
    · have := mem_closedBall_zero_iff.mp z.2
      change ‖(1/2:ℂ)*z.val‖ = 1 at k
      rw [norm_mul] at k
      norm_num at k
      linarith
  openCore := by
    have c : IsClosed (project '' {z | 1/2 ≤ ‖z.val‖}) :=
      project_cont.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
    convert c.isOpen_compl using 1
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
      change ‖z.val‖ < 1 at hz
      have hw : 1/2 ≤ ‖w.val‖ := hw
      have n : ‖(1/2:ℂ)*z.val‖ < 1/2 := by rw [norm_mul]; norm_num; linarith
      rcases (figure_4_29.1 _ _).mp e with k | ⟨-,k⟩
      · rw [k] at hw; exact absurd hw (not_le.mpr n)
      · rw [k,norm_neg] at hw; exact absurd hw (not_le.mpr n)
    · intro h
      obtain ⟨w,rfl⟩ := (show Surjective project from rangeFactorization_surjective) x
      have n : ‖w.val‖ < 1/2 := not_le.mp fun k => h ⟨w,k,rfl⟩
      have m : ‖(2:ℂ)*w.val‖ < 1 := by rw [norm_mul]; norm_num; linarith
      exact ⟨⟨2*w.val,mem_closedBall_zero_iff.mpr m.le⟩,m,congrArg project (Subtype.ext (by
        change (1/2:ℂ)*(2*w.val) = w.val; ring))⟩

open scoped ComplexConjugate in
/-- Complex conjugation on the disc passes to the projective plane. -/
theorem mirror_plane : ∃ c : ProjectivePlane ≃ₜ ProjectivePlane, ∀ z w : Chapter01.Disc,
    w.val = conj z.val → c (project z) = project w := by
  let b : ℂ × ℂ ≃ₜ ℂ × ℂ := Complex.conjCLE.toHomeomorph.prodCongr Complex.conjCLE.toHomeomorph
  have go (z : Chapter01.Disc) : b (crosscap z) = crosscap ⟨conj z.val,by
      rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.2⟩ := by
    refine Prod.ext ?_ ?_
    · change conj (z.val^2) = (conj z.val)^2
      rw [map_pow]
    · change conj (((1-‖z.val‖:ℝ):ℂ)*z.val) = ((1-‖conj z.val‖:ℝ):ℂ)*conj z.val
      rw [map_mul,Complex.conj_ofReal,Complex.norm_conj]
  have r : b '' range crosscap = range crosscap := by
    ext x
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨_,(go z).symm⟩
    · rintro ⟨z,rfl⟩
      refine ⟨_,⟨⟨conj z.val,by
        rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.2⟩,rfl⟩,?_⟩
      rw [go]
      exact congrArg crosscap (Subtype.ext (Complex.conj_conj _))
  refine ⟨(b.image _).trans (Homeomorph.setCongr r),fun z w h => Subtype.ext ?_⟩
  change b (crosscap z) = crosscap w
  rw [go]
  exact congrArg crosscap (Subtype.ext h.symm)

/-- In the projective plane every map of the boundary of a disc extends. -/
theorem plane_flexible : Flexible ProjectivePlane := by
  letI : ConnectedSpace ProjectivePlane := by
    letI : ConnectedSpace Chapter01.Disc := isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0:ℂ) 1).isConnected ⟨0,mem_closedBall_self zero_le_one⟩)
    exact (show Surjective project from rangeFactorization_surjective).connectedSpace project_cont
  obtain ⟨c,hc⟩ := mirror_plane
  have low (z w : Chapter01.Disc) (h : w.val = starRingEnd ℂ z.val) : c (middle.map z) = middle.map w :=
    hc _ _ (by
      change (1/2:ℂ)*w.val = starRingEnd ℂ ((1/2:ℂ)*z.val)
      rw [h,map_mul,map_div₀,map_one,map_ofNat])
  have ok (z : Chapter01.Disc) : starRingEnd ℂ z.val ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,Complex.norm_conj]; exact mem_closedBall_zero_iff.mp z.2
  refine flexible_of_reverse p077_l04 middle c ?_ fun z => low _ _ (Circle.coe_inv_eq_conj z)
  ext x
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨⟨_,ok z⟩,by
      change ‖starRingEnd ℂ z.val‖ < 1
      rw [Complex.norm_conj]; exact hz,(low _ _ rfl).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨⟨_,ok z⟩,by
      change ‖starRingEnd ℂ z.val‖ < 1
      rw [Complex.norm_conj]; exact hz,rfl⟩,low _ _ (Complex.conj_conj _).symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04
