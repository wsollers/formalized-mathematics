import Kinsey.TopologyOfSurfaces.Chapter04.Collars
import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts
import Kinsey.TopologyOfSurfaces.Chapter07.Involutions
import Kinsey.TopologyOfSurfaces.Chapter09.Comparison
import Kinsey.TopologyOfSurfaces.Chapter09.ThreeSphere
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-! A point where opposite points of a small ball are folded together. Its small spheres become
projective planes, and it has no ball neighborhood. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Function Topology Chapter02 Chapter03 Chapter04
noncomputable section

/-- Three-space without its origin. -/
abbrev Pricked := ↥({0}ᶜ : Set (Point 3))

instance pricked_simple : SimplyConnectedSpace Pricked := by
  let S := Chapter09.RoundSphere 2
  have rank : 1 < Module.rank ℝ (Point 3) := by
    rw [← Module.finrank_eq_rank]; norm_num [finrank_euclideanSpace_fin]
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp
    (isConnected_sphere rank (0 : Point 3) zero_le_one)
  haveI : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  haveI : SimplyConnectedSpace S :=
    (Chapter09.p204_l02 (⟨EuclideanSpace.single 0 1,by simp⟩ : S)).mp
      (Chapter09.roundSphereLoops (by norm_num) _)
  haveI : ContractibleSpace (Ioi (0:ℝ)) := (convex_Ioi (0:ℝ)).contractibleSpace ⟨1,mem_Ioi.mpr one_pos⟩
  let c : ContinuousMap.HomotopyEquiv (Ioi (0:ℝ)) Unit :=
    (ContractibleSpace.hequiv_unit _).some
  let e : ContinuousMap.HomotopyEquiv Pricked S :=
    ((homeomorphUnitSphereProd (Point 3)).toHomotopyEquiv.trans
      ((ContinuousMap.HomotopyEquiv.refl S).prodCongr c)).trans
        (Homeomorph.prodPUnit S).toHomotopyEquiv
  exact e.simplyConnectedSpace

instance pricked_local : LocallyPathConnectedSpace Pricked :=
  isOpen_compl_singleton.locallyPathConnectedSpace

instance : MulAction ℤˣ Pricked where
  smul u v := ⟨(u:ℤ) • v.val,by
    have h : v.val ≠ 0 := v.property
    change (u:ℤ) • v.val ≠ 0
    rcases Int.units_eq_one_or u with rfl | rfl <;> simpa using h⟩
  one_smul v := Subtype.ext (one_smul ℤ v.val)
  mul_smul a b v := Subtype.ext (by
    change ((a*b : ℤˣ):ℤ) • v.val = (a:ℤ) • (b:ℤ) • v.val
    rw [Units.val_mul,mul_smul])

lemma signed_val (u : ℤˣ) (v : Pricked) : (u • v).val = (u:ℤ) • v.val := rfl

variable {X : Type} [TopologicalSpace X] {F : Point 3 → X}

/-- The folded points away from the apex. -/
abbrev Sides (F : Point 3 → X) := ↥(F '' {0}ᶜ)

def side (F : Point 3 → X) (v : Pricked) : Sides F := ⟨F v,v,v.property,rfl⟩

lemma side_cover (cF : Continuous F) (oF : IsOpenMap F)
    (fib : ∀ v w, F v = F w ↔ w = v ∨ w = -v) : IsCoveringMap (side F) := by
  have cont : Continuous (side F) := (cF.comp continuous_subtype_val).subtype_mk _
  have surj : Surjective (side F) := fun ⟨_,v,hv,e⟩ => ⟨⟨v,hv⟩,Subtype.ext e⟩
  have op : IsOpenMap (side F) :=
    IsOpenMap.subtype_mk (oF.comp isOpen_compl_singleton.isOpenMap_subtype_val) _
  have q : IsQuotientMap (side F) := op.isQuotientMap cont surj
  have act : ContinuousConstSMul ℤˣ Pricked :=
    ⟨fun u => (continuous_subtype_val.const_smul (u:ℤ)).subtype_mk _⟩
  have all : IsQuotientCoveringMap (side F) ℤˣ := {
    toIsQuotientMap := q
    toContinuousConstSMul := act
    apply_eq_iff_mem_orbit := by
      intro v w
      refine Subtype.ext_iff.trans ((fib v.val w.val).trans ⟨?_,?_⟩)
      · rintro (e|e)
        · exact ⟨1,Subtype.ext (by simp [signed_val,e])⟩
        · exact ⟨-1,Subtype.ext (by simp [signed_val,e])⟩
      · rintro ⟨u,hu⟩
        have k := congrArg Subtype.val hu
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact .inl (by simpa [signed_val] using k)
        · exact .inr (by rw [← k]; simp [signed_val])
    disjoint := by
      intro v
      have pos : 0 < ‖v.val‖ := norm_pos_iff.mpr v.property
      refine ⟨Subtype.val ⁻¹' ball v.val ‖v.val‖,
        (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self pos),fun u h => ?_⟩
      obtain ⟨_,⟨w,hw,rfl⟩,hx⟩ := h
      rcases Int.units_eq_one_or u with rfl | rfl
      · rfl
      have a : ‖w.val-v.val‖ < ‖v.val‖ := mem_ball_iff_norm.mp hw
      have b : ‖(-w.val)-v.val‖ < ‖v.val‖ := by
        have := mem_ball_iff_norm.mp hx
        simpa [signed_val] using this
      have c : ‖(2:ℝ) • v.val‖ ≤ ‖w.val-v.val‖+‖(-w.val)-v.val‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _)
        rw [← norm_neg,two_smul]; congr 1; abel
      rw [norm_smul] at c
      norm_num at c
      linarith }
  exact all.isCoveringMap

/-- Folding opposite points together leaves no ball chart at the center. -/
theorem apex_not_round (cF : Continuous F) (oF : IsOpenMap F)
    (fib : ∀ v w, F v = F w ↔ w = v ∨ w = -v) : ¬ RoundAt 3 (F 0) := by
  intro h
  obtain ⟨g,hg,z,hz⟩ := round_iff.mp h
  obtain ⟨s,s0,hs⟩ := Metric.isOpen_iff.mp (oF.isOpen_range.preimage hg.continuous) z
    (show g z ∈ range F from hz ▸ mem_range_self 0)
  let u := OpenPartialHomeomorph.univBall z s
  have hu : IsOpenEmbedding u := u.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source z s)
  let k := g ∘ u
  have hk : IsOpenEmbedding k := hg.comp hu
  have k0 : k 0 = F 0 := by
    change g (OpenPartialHomeomorph.univBall z s 0) = _
    rw [OpenPartialHomeomorph.univBall_apply_zero,hz]
  have sub (a) : k a ∈ range F := by
    apply hs
    have := u.map_source ((OpenPartialHomeomorph.univBall_source z s).symm ▸ mem_univ a)
    rwa [OpenPartialHomeomorph.univBall_target z s0] at this
  have land (a : Pricked) : k a.val ∈ F '' {0}ᶜ := by
    obtain ⟨v,hv⟩ := sub a.val
    refine ⟨v,fun e => a.property ?_,hv⟩
    rw [mem_singleton_iff.mp e,← k0] at hv
    exact (hk.injective hv).symm
  let f : C(Pricked,Sides F) := ⟨fun a => ⟨k a.val,land a⟩,
    (hk.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let a₀ : Pricked := ⟨EuclideanSpace.single 0 1,by simp⟩
  have cov := side_cover cF oF fib
  obtain ⟨_,v,hv,e⟩ := f a₀
  obtain ⟨v,hv,e⟩ := land a₀
  obtain ⟨G,⟨-,hG⟩,-⟩ := cov.existsUnique_continuousMap_lifts f a₀ ⟨v,hv⟩ (Subtype.ext e)
  have lift (a : Pricked) : F (G a).val = k a.val := congrArg Subtype.val (congrFun hG a)
  obtain ⟨t,t0,ht⟩ := Metric.isOpen_iff.mp (hk.isOpen_range.preimage cF) 0
    (show F 0 ∈ range k from k0 ▸ mem_range_self 0)
  let K := sphere (0 : Point 3) (t/2)
  have hK : K ⊆ F ⁻¹' range k := fun x hx => ht (by
    rw [mem_ball_zero_iff,mem_sphere_zero_iff_norm.mp hx]; linarith)
  let L := k ⁻¹' (F '' K)
  have cL : IsCompact L := hk.isInducing.isCompact_preimage'
    ((isCompact_sphere _ _).image cF) (by rintro _ ⟨x,hx,rfl⟩; exact hK hx)
  have L0 : L ⊆ {0}ᶜ := by
    rintro a ⟨x,hx,hxa⟩ e
    rw [mem_singleton_iff.mp e,k0,fib] at hxa
    have x0 : x = 0 := by rcases hxa with h|h <;> simpa using h.symm
    have := mem_sphere_zero_iff_norm.mp hx
    rw [x0,norm_zero] at this; linarith
  let S := (fun a : Pricked => (G a).val) '' (Subtype.val ⁻¹' L)
  have cS : IsCompact S := by
    refine IsCompact.image ?_ (continuous_subtype_val.comp G.continuous)
    exact IsInducing.subtypeVal.isCompact_preimage' cL (by rwa [Subtype.range_coe])
  have here (x) (hx : x ∈ K) : x ∈ S ∨ -x ∈ S := by
    obtain ⟨a,ha⟩ := hK hx
    have aL : a ∈ L := ⟨x,hx,ha.symm⟩
    have := (fib x (G ⟨a,L0 aL⟩).val).mp (ha.symm.trans (lift ⟨a,L0 aL⟩).symm)
    exact this.imp (fun e => ⟨⟨a,L0 aL⟩,aL,e⟩) fun e => ⟨⟨a,L0 aL⟩,aL,e⟩
  have neg (x) (hx : x ∈ K) : -x ∈ K := by
    rw [mem_sphere_zero_iff_norm] at hx ⊢; rwa [norm_neg]
  have rank : 1 < Module.rank ℝ (Point 3) := by
    rw [← Module.finrank_eq_rank]; norm_num [finrank_euclideanSpace_fin]
  have conn : IsPreconnected K := isPreconnected_sphere rank _ _
  obtain ⟨p,hp⟩ : K.Nonempty := NormedSpace.sphere_nonempty.mpr (by linarith)
  have both := isPreconnected_closed_iff.mp conn S (Neg.neg ⁻¹' S) cS.isClosed
    (cS.isClosed.preimage continuous_neg) here
  have ne1 : (K ∩ S).Nonempty := (here p hp).elim (fun h => ⟨p,hp,h⟩) fun h => ⟨-p,neg p hp,h⟩
  have ne2 : (K ∩ Neg.neg ⁻¹' S).Nonempty := by
    obtain ⟨x,hx,h⟩ := ne1
    exact ⟨-x,neg x hx,by simpa using h⟩
  obtain ⟨x,hx,⟨a,-,ha⟩,⟨b,-,hb⟩⟩ := both ne1 ne2
  have ea := lift a
  have eb := lift b
  rw [show (G a).val = x from ha] at ea
  rw [show (G b).val = -x from hb] at eb
  have same : a = b := Subtype.ext (hk.injective (ea.symm.trans
    (((fib x (-x)).mpr (.inr rfl)).trans eb)))
  rw [same] at ha
  have twice : x = -x := ha.symm.trans hb
  have x0 : x = 0 := by
    have : (2:ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 2 [twice]; exact add_neg_cancel x
    exact (smul_eq_zero.mp this).resolve_left two_ne_zero
  have := mem_sphere_zero_iff_norm.mp hx
  rw [x0,norm_zero] at this; linarith

/-- The folded sphere of radius `r` is a projective plane. -/
theorem folded_sphere [T2Space X] {r : ℝ} (r0 : 0 < r) (cF : Continuous F)
    (fib : ∀ v ∈ sphere (0 : Point 3) r, ∀ w ∈ sphere (0 : Point 3) r,
      (F v = F w ↔ w = v ∨ w = -v)) :
    Nonempty (↥(F '' sphere 0 r) ≃ₜ ProjectivePlane) := by
  letI : CompactSpace Chapter01.Globe := exercise_4_4_sphere.1
  letI : T2Space ProjectivePlane := p077_l04.1
  let out (x : Chapter07.Sky) : Point 3 := r • (globeCoordinates x).val
  have on_ (x) : out x ∈ sphere (0 : Point 3) r := by
    rw [mem_sphere_zero_iff_norm,norm_smul,mem_sphere_zero_iff_norm.mp (globeCoordinates x).2,
      mul_one,Real.norm_of_nonneg r0.le]
  have cont : Continuous out := (continuous_subtype_val.comp globeCoordinates.continuous).const_smul r
  let f (x : Chapter07.Sky) : ↥(F '' sphere 0 r) := ⟨F (out x),out x,on_ x,rfl⟩
  have cf : Continuous f := (cF.comp cont).subtype_mk _
  have sf : Surjective f := by
    rintro ⟨_,v,hv,rfl⟩
    let w : UnitTwoSphere := ⟨r⁻¹ • v,by
      rw [mem_sphere_zero_iff_norm,norm_smul,mem_sphere_zero_iff_norm.mp hv,
        norm_inv,Real.norm_of_nonneg r0.le,inv_mul_cancel₀ r0.ne']⟩
    refine ⟨globeCoordinates.symm w,Subtype.ext (congrArg F ?_)⟩
    change r • (globeCoordinates (globeCoordinates.symm w)).val = v
    rw [globeCoordinates.apply_symm_apply]
    exact smul_inv_smul₀ r0.ne' v
  have turn (x) : out (Chapter07.anti x) = -out x := by
    have : (globeCoordinates (Chapter07.anti x)).val = -(globeCoordinates x).val := by
      change globeVector (Chapter01.opposite x) = -globeVector x
      ext i; fin_cases i <;> simp [globeVector,Chapter01.opposite]
    change r • _ = -(r • _)
    rw [this,smul_neg]
  have inj {x y} (h : out x = out y) : x = y :=
    globeCoordinates.injective (Subtype.ext (smul_right_injective _ r0.ne' h))
  have L := Chapter07.figure_7_20
  refine p078_l02 (.of_surjective_continuous sf cf) (.of_surjective_continuous L.2.1 L.1) ?_
  intro x y
  rw [L.2.2]
  refine Subtype.ext_iff.trans ((fib _ (on_ x) _ (on_ y)).trans ⟨?_,?_⟩)
  · rintro (e|e)
    · exact .inl (inj e).symm
    · exact .inr (inj (by rw [turn,e,neg_neg]))
  · rintro (rfl|rfl)
    · exact .inl rfl
    · exact .inr (by rw [turn,neg_neg])

/-- Small folded balls have the folded sphere as frontier. -/
theorem folded_frontier {r R : ℝ} (r0 : 0 < r) (rR : r < R) [T2Space X] (cF : Continuous F)
    (oF : IsOpenMap F) (fib : ∀ v ∈ ball (0 : Point 3) R, ∀ w ∈ ball (0 : Point 3) R,
      (F v = F w ↔ w = v ∨ w = -v)) :
    F 0 ∈ interior (F '' closedBall 0 r) ∧ frontier (F '' closedBall 0 r) = F '' sphere 0 r := by
  have op : IsOpen (F '' ball 0 r) := oF _ isOpen_ball
  have inn : F '' ball 0 r ⊆ interior (F '' closedBall 0 r) :=
    interior_maximal (image_mono ball_subset_closedBall) op
  have cl : IsClosed (F '' closedBall 0 r) := ((isCompact_closedBall _ _).image cF).isClosed
  refine ⟨inn ⟨0,mem_ball_self r0,rfl⟩,?_⟩
  rw [cl.frontier_eq]
  apply Subset.antisymm
  · rintro _ ⟨⟨v,hv,rfl⟩,hn⟩
    refine ⟨v,?_,rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm hv (not_lt.mp fun lt => hn (inn ⟨v,by rwa [mem_ball_zero_iff],rfl⟩))
  · rintro _ ⟨v,hv,rfl⟩
    have nv := mem_sphere_zero_iff_norm.mp hv
    refine ⟨⟨v,by rw [mem_closedBall_zero_iff,nv],rfl⟩,fun hi => ?_⟩
    have path : Continuous fun t : ℝ => F ((1+t) • v) :=
      cF.comp ((continuous_const.add continuous_id).smul continuous_const)
    obtain ⟨d,d0,hd⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage path) 0
      (by
        change F ((1+0:ℝ) • v) ∈ interior (F '' closedBall 0 r)
        rwa [add_zero,one_smul])
    let t := min (d/2) ((R-r)/(2*r))
    have t0 : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by linarith))
    have td : t < d := (min_le_left _ _).trans_lt (by linarith)
    have tR : t*r ≤ (R-r)/2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (d/2) ((R-r)/(2*r))) r0.le
      refine this.trans (le_of_eq ?_); field_simp
    obtain ⟨w,hw,e⟩ := interior_subset (hd (show t ∈ ball (0:ℝ) d by
      rw [mem_ball_zero_iff,Real.norm_of_nonneg t0.le]; exact td))
    rw [mem_closedBall_zero_iff] at hw
    have size : ‖(1+t) • v‖ = r+t*r := by
      rw [norm_smul,nv,Real.norm_of_nonneg (by linarith)]; ring
    have pos : 0 < t*r := mul_pos t0 r0
    have := (fib w (by rw [mem_ball_zero_iff]; linarith) ((1+t) • v)
      (by rw [mem_ball_zero_iff,size]; linarith)).mp e
    have same : ‖(1+t) • v‖ = ‖w‖ := by rcases this with h|h <;> rw [h]; exact norm_neg w
    rw [size] at same
    linarith

end
end Kinsey.TopologyOfSurfaces.Chapter10
