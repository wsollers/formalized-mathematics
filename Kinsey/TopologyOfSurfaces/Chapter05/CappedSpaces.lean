import Kinsey.TopologyOfSurfaces.Chapter05.RimCircles

/-!
Filling the boundary circles of a space with discs gives one surface, whatever circles are used to
describe the boundary. Two homeomorphic spaces with holes therefore come from the same closed surface.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology
open Chapter04 hiding Flag
noncomputable section

/-- An injective map of the circle to itself misses no point. -/
lemma circle_onto {f : Circle → Circle} (hf : Continuous f) (inj : Injective f) : Surjective f := by
  by_contra n
  simp only [Surjective,not_forall,not_exists] at n
  obtain ⟨m,hm⟩ := n
  let q (z : Circle) : ℂ := ((-(f z/m) : Circle) : ℂ)
  have qs (z) : q z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun e => hm z ?_,Circle.coe_ne_zero _⟩
    have u := Circle.exp_arg (-(f z/m))
    change Circle.exp (Complex.arg (q z)) = _ at u
    have pi : Circle.exp Real.pi = -1 := Circle.ext (by
      rw [Circle.coe_exp,Complex.exp_pi_mul_I]; rfl)
    rw [e,pi] at u
    exact (div_eq_one.mp (neg_injective u).symm)
  have qc : Continuous q := continuous_subtype_val.comp (hf.div_const m).neg
  have T : Continuous fun z => Complex.arg (q z) := continuous_iff_continuousAt.mpr fun z =>
    (Complex.continuousAt_arg (qs z)).comp qc.continuousAt
  obtain ⟨z,zn,hz⟩ := Chapter01.p012_l23 _ T
  have e : -(f z/m) = -(f (-z)/m) := by
    rw [← Circle.exp_arg (-(f z/m)),← Circle.exp_arg (-(f (-z)/m))]
    exact congrArg Circle.exp hz
  exact zn (inj (div_left_injective (neg_injective e))).symm

/-- An injective map of finitely many circles to the same circles permutes them. -/
lemma circles_onto {k : ℕ} {φ : Fin k × Circle → Fin k × Circle} (hf : Continuous φ)
    (inj : Injective φ) : ∃ (σ : Fin k → Fin k) (ψ : Fin k → Circle → Circle), Bijective σ ∧
      (∀ c, Continuous (ψ c) ∧ Bijective (ψ c)) ∧ ∀ c z, φ (c,z) = (σ c,ψ c z) := by
  let ψ (c : Fin k) (z : Circle) := (φ (c,z)).2
  have row (c) : Continuous fun z : Circle => φ (c,z) := hf.comp (continuous_const.prodMk continuous_id)
  have same (c z) : (φ (c,z)).1 = (φ (c,1)).1 :=
    PreconnectedSpace.constant inferInstance (continuous_fst.comp (row c))
  have pc (c) : Continuous (ψ c) := continuous_snd.comp (row c)
  have pi (c) : Injective (ψ c) := fun z w h =>
    congrArg Prod.snd (inj (Prod.ext ((same c z).trans (same c w).symm) h))
  refine ⟨fun c => (φ (c,1)).1,ψ,Finite.injective_iff_bijective.mp fun c d h => ?_,
    fun c => ⟨pc c,pi c,circle_onto (pc c) (pi c)⟩,fun c z => Prod.ext (same c z) rfl⟩
  obtain ⟨w,hw⟩ := circle_onto (pc d) (pi d) (ψ c 1)
  exact congrArg Prod.fst (inj (Prod.ext (h.trans (same d w).symm) hw.symm))

/-- A homeomorphism of the circle extends to the disc. -/
lemma disc_extends {ψ : Circle → Circle} (hf : Continuous ψ) (hb : Bijective ψ) :
    ∃ E : Chapter01.Disc → Chapter01.Disc, Continuous E ∧ Bijective E ∧
      ∀ z, E (Chapter01.rim z) = Chapter01.rim (ψ z) := by
  have cc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  obtain ⟨E,Ei,Er,Ee⟩ := Words.cell (convex_closedBall (0:ℂ) 1) (isCompact_closedBall _ _) (c := 0)
    (by rw [interior_closedBall _ one_ne_zero]; simp) ⟨fun z => (ψ z : ℂ),cc.comp hf⟩
    (fun z w h => hb.1 (Circle.ext h)) (by
      rw [frontier_closedBall _ one_ne_zero]
      refine Set.ext fun w => ⟨?_,fun hw => ?_⟩
      · rintro ⟨z,rfl⟩; exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
      · obtain ⟨z,hz⟩ := hb.2 ⟨w,hw⟩
        exact ⟨z,congrArg (fun u : Circle => (u : ℂ)) hz⟩)
  have inD (z) : E z ∈ Metric.closedBall (0:ℂ) 1 := Er.le ⟨z,rfl⟩
  refine ⟨fun z => ⟨E z,inD z⟩,E.continuous.subtype_mk _,
    ⟨fun z w h => Ei (congrArg Subtype.val h),fun w => ?_⟩,fun z => Subtype.ext (Ee z)⟩
  obtain ⟨z,hz⟩ := Er.ge w.property
  exact ⟨z,Subtype.ext hz⟩

lemma rim_injective : Injective Chapter01.rim := fun _ _ h => 
  Circle.ext (congrArg (fun u : Chapter01.Disc => (u : ℂ)) h)

/-- Capping the boundary circles of a surface with holes restores the surface, for every
parametrization of the boundary. -/
theorem capping_restores {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] {k : ℕ}
    (hY : Surface Y) (h : Holed X Y k) (b : BoundaryParam X k) : Nonempty (definition_5_16 b ≃ₜ Y) := by
  obtain ⟨p,dis,⟨g⟩⟩ := h
  have : T2Space Y := hY.1
  let out := (⋃ i, (p i).core)ᶜ
  have incl : Continuous fun x => (g x).val := continuous_subtype_val.comp g.continuous
  let R (q : Fin k × Circle) : Y := (p q.1).map (Chapter01.rim q.2)
  have Rc : Continuous R := by
    have : Continuous (uncurry fun (i : Fin k) (z : Circle) => (p i).map (Chapter01.rim z)) :=
      continuous_prod_of_discrete_left.mpr fun i =>
        (p i).embedding.continuous.comp Chapter01.rim_continuous
    exact this
  have apart {i j : Fin k} {z w : Chapter01.Disc} (e : (p i).map z = (p j).map w) : i = j ∧ z = w := by
    have ij : i = j := by
      by_contra n
      exact disjoint_left.mp (dis n) ⟨z,rfl⟩ ⟨w,e.symm⟩
    subst j
    exact ⟨rfl,(p i).embedding.injective e⟩
  have Ri : Injective R := fun q r e => Prod.ext (apart e).1 (rim_injective (apart e).2)
  have Re : IsEmbedding R := (Rc.isClosedEmbedding Ri).isEmbedding
  -- A point of `X` on a disc lies on its rim.
  have onrim {x : X} {i : Fin k} {z : Chapter01.Disc} (e : (g x).val = (p i).map z) :
      ∃ w : Circle, z = Chapter01.rim w := by
    have le : ‖z.val‖ ≤ 1 := mem_closedBall_zero_iff.mp z.property
    have one : ‖z.val‖ = 1 := le_antisymm le (not_lt.mp fun lt =>
      (g x).property (mem_iUnion.mpr ⟨i,z,lt,e.symm⟩))
    exact ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr one⟩,Subtype.ext rfl⟩
  have inR (q : Fin k × Circle) : ∃ r, R r = (g (b.rim q)).val := by
    by_contra n
    have off (i : Fin k) : (g (b.rim q)).val ∉ range (p i).map := by
      rintro ⟨z,hz⟩
      obtain ⟨w,rfl⟩ := onrim hz.symm
      exact n ⟨(i,w),hz⟩
    have bp : BoundaryPoint 1 (b.rim q) := b.cover.le ⟨q,rfl⟩
    refine Chapter10.boundary_not_round bp ?_
    let O : Set Y := (⋃ i, range (p i).map)ᶜ
    have oO : IsOpen O := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (p i).embedding.continuous).isClosed).isOpen_compl
    have sub : O ⊆ out := compl_subset_compl.mpr (iUnion_mono fun i => image_subset_range _ _)
    have := round_push g.symm.isOpenEmbedding (round_pull oO sub (g (b.rim q)) (by
      intro m
      obtain ⟨i,hi⟩ := mem_iUnion.mp m
      exact off i hi) (hY.2 _))
    rwa [g.symm_apply_apply] at this
  choose φ hφ using inR
  have φc : Continuous φ := Re.continuous_iff.mpr (by
    have : R ∘ φ = fun q => (g (b.rim q)).val := funext hφ
    rw [this]
    exact incl.comp b.embedding.continuous)
  have φi : Injective φ := fun q r e => b.embedding.injective (g.injective (Subtype.ext (by
    rw [← hφ,← hφ,e])))
  obtain ⟨σ,ψ,σb,ψb,eq⟩ := circles_onto φc φi
  choose E Ec Eb Ee using fun c => disc_extends (ψb c).1 (ψb c).2
  let d (q : Fin k × Chapter01.Disc) : Y := (p (σ q.1)).map (E q.1 q.2)
  have dc : Continuous d := by
    have : Continuous (uncurry fun (c : Fin k) (z : Chapter01.Disc) => (p (σ c)).map (E c z)) :=
      continuous_prod_of_discrete_left.mpr fun c => (p (σ c)).embedding.continuous.comp (Ec c)
    exact this
  have meet (c z) : d (c,Chapter01.rim z) = (g (b.rim (c,z))).val := by
    rw [← hφ,eq]
    exact congrArg (p (σ c)).map (Ee c z)
  refine glueModel _ _ (fun x => (g x).val) d (Subtype.val_injective.comp g.injective) ?_
    (IsQuotientMap.of_surjective_continuous ?_ (incl.sumElim dc)) ?_
  · rintro ⟨c,z⟩ ⟨c',z'⟩ e
    obtain ⟨e1,e2⟩ := apart e
    obtain rfl : c = c' := σb.1 e1
    exact Prod.ext rfl ((Eb c).1 e2)
  · intro y
    by_cases hy : y ∈ out
    · exact ⟨.inl (g.symm ⟨y,hy⟩),congrArg Subtype.val (g.apply_symm_apply _)⟩
    · obtain ⟨i,z,_,rfl⟩ := mem_iUnion.mp (not_not.mp hy)
      obtain ⟨c,rfl⟩ := σb.2 i
      obtain ⟨w,rfl⟩ := (Eb c).2 z
      exact ⟨.inr (c,w),rfl⟩
  · rintro x ⟨c,z⟩
    constructor
    · intro e
      obtain ⟨w,hw⟩ := onrim e
      obtain ⟨u,rfl⟩ := (ψb c).2.2 w
      have hz : z = Chapter01.rim u := (Eb c).1 (hw.trans (Ee c u).symm)
      refine ⟨(c,u),g.injective (Subtype.ext (e.trans ?_)),by rw [hz]⟩
      rw [hz]; exact meet c u
    · rintro ⟨⟨c',u⟩,rfl,e⟩
      obtain rfl : z = Chapter01.rim u := congrArg Prod.snd e
      obtain rfl : c = c' := congrArg Prod.fst e
      exact (meet c u).symm

/-- Homeomorphic compact spaces with holes come from homeomorphic closed surfaces. -/
theorem capped_same {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
    [TopologicalSpace Y'] [CompactSpace X] {k k' : ℕ} (hY : Surface Y) (hY' : Surface Y')
    (h : Holed X Y k) (h' : Holed X' Y' k') (b : BoundaryParam X k) (b' : BoundaryParam X' k')
    (f : X ≃ₜ X') : k = k' ∧ Nonempty (Y ≃ₜ Y') := by
  obtain rfl := p114_l17_components b b' f
  obtain ⟨p,dis,⟨g⟩⟩ := h'
  obtain ⟨e⟩ := capping_restores hY h b
  obtain ⟨e'⟩ := capping_restores hY' ⟨p,dis,⟨f.trans g⟩⟩ b
  exact ⟨rfl,⟨e.symm.trans e'⟩⟩

end
end Kinsey.TopologyOfSurfaces.Chapter05
