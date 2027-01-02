import Kinsey.TopologyOfSurfaces.Chapter04.RimHems

/-!
Connected sums along arbitrary closed discs, and the surface made from a surface
with two holes by sewing the two rims together.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

variable {S Y X : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace X]

/-- The space made from `Y` by matching `a z` with `b z` for every `z`. -/
abbrev Sew (a b : S → Y) :=
  Quotient (Relation.EqvGen.setoid fun x y => ∃ z, x = a z ∧ y = b z)

lemma sewn {a b : S → Y} (ca : Continuous a) (cb : Continuous b) (ha : Injective a)
    (hb : Injective b) (ab : ∀ x y, a x ≠ b y) :
    Sewn a b (fun y => (Quotient.mk _ y : Sew a b)) := by
  let R : Setoid Y := ⟨fun x y => x = y ∨ (∃ s, x = a s ∧ y = b s) ∨ ∃ s, x = b s ∧ y = a s,by
    refine ⟨fun x => .inl rfl,?_,?_⟩
    · rintro x y (h | ⟨s,h,k⟩ | ⟨s,h,k⟩)
      · exact .inl h.symm
      · exact .inr (.inr ⟨s,k,h⟩)
      · exact .inr (.inl ⟨s,k,h⟩)
    · rintro x y z (rfl | ⟨s,rfl,rfl⟩ | ⟨s,rfl,rfl⟩) k
      · exact k
      · rcases k with rfl | ⟨t,e,rfl⟩ | ⟨t,e,rfl⟩
        · exact .inr (.inl ⟨s,rfl,rfl⟩)
        · exact absurd e.symm (ab _ _)
        · exact .inl (by rw [hb e])
      · rcases k with rfl | ⟨t,e,rfl⟩ | ⟨t,e,rfl⟩
        · exact .inr (.inr ⟨s,rfl,rfl⟩)
        · exact .inl (by rw [ha e])
        · exact absurd e (ab _ _)⟩
  refine ⟨isQuotientMap_quotient_mk',fun x y => ⟨fun e => ?_,?_⟩,ca,cb,ha,hb,ab⟩
  · exact Setoid.eqvGen_le (s := R) (fun x y h => .inr (.inl h)) (Quotient.exact e)
  · rintro (rfl | ⟨s,rfl,rfl⟩ | ⟨s,rfl,rfl⟩)
    · rfl
    · exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨s,rfl,rfl⟩)
    · exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨s,rfl,rfl⟩)).symm

lemma Patch.edge_cont (p : Patch X) : Continuous p.edge :=
  Continuous.subtype_mk (p.embedding.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _)) _

lemma rim_inj' {u v : Circle} (h : Chapter01.rim u = Chapter01.rim v) : u = v :=
  Subtype.ext (congrArg (fun z : Chapter01.Disc => (z : ℂ)) h)

lemma rim_of {z : Chapter01.Disc} (h : ‖z.val‖ = 1) : ∃ u, Chapter01.rim u = z :=
  ⟨⟨z.val,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩

/-- A plane chart around a removed disc, with a prescribed parametrization of the rim. -/
lemma patch_chart [T2Space X] (p : Patch X) (r : ∀ x ∈ range p.map, RoundAt 2 x)
    (φ : Circle ≃ₜ Circle) : ∃ F : ℂ → X, IsOpenEmbedding F ∧
      (∀ z : Circle, F z = p.map (Chapter01.rim (φ z))) ∧ ∀ z, F z ∈ p.core ↔ ‖z‖ < 1 := by
  obtain ⟨F,hF,hc,ho⟩ := plane_patch p r
  refine ⟨F ∘ swirlHomeo φ,hF.comp (swirlHomeo φ).isOpenEmbedding,fun z => ?_,fun z => ?_⟩
  · change F (swirlHomeo φ z) = _
    rw [swirlHomeo_circle,hc]
  · rw [← ho]
    change F (swirlHomeo φ z) ∈ _ ↔ _
    rw [hF.injective.mem_set_image,mem_ball_zero_iff]
    change ‖swirl φ z‖ < 1 ↔ _
    rw [swirl_norm]

lemma Patch.core_range (p : Patch X) : p.core ⊆ range p.map := image_subset_range _ _

lemma Patch.edge_inj (p : Patch X) : Injective p.edge := fun u v h =>
  rim_inj' (p.embedding.injective (congrArg Subtype.val h))

lemma patch_hem (hX : Surface X) (p : Patch X) (φ : Circle ≃ₜ Circle)
    (u : Circle) : ∃ δ > 0, ∃ α,
      Hem (fun t => p.edge (φ (u*Circle.exp t))) (range p.edge) δ α := by
  letI := hX.1
  obtain ⟨F,hF,hc,ho⟩ := patch_chart p (fun x _ => hX.2 x) φ
  refine hem_outside (c := fun z => p.edge (φ z)) hF hc isOpen_univ (fun _ => mem_univ _)
    (fun z _ => by rw [mem_compl_iff,ho,not_lt]) ?_ u
  rintro z _ _ ⟨v,rfl⟩ e
  obtain ⟨w,rfl⟩ := φ.surjective v
  have : F z = F w := e.trans (hc w).symm
  rw [hF.injective this,Circle.norm_coe]

lemma patch_off (hX : Surface X) (p : Patch X) (y : p.rest)
    (hy : y ∉ range p.edge) : RoundAt 2 y := by
  letI := hX.1
  have cl : IsClosed (range p.map) := (isCompact_range p.embedding.continuous).isClosed
  refine round_pull cl.isOpen_compl (fun x hx k => hx (p.core_range k)) y ?_ (hX.2 _)
  rintro ⟨z,hz⟩
  rcases (mem_closedBall_zero_iff.mp z.property).eq_or_lt with k | k
  · obtain ⟨u,rfl⟩ := rim_of k
    exact hy ⟨u,Subtype.ext hz⟩
  · exact y.property ⟨z,k,hz⟩

/-- Exercise 4.7, first part (p. 72, PDF 78): the connected sum of two surfaces is a surface.
Any closed discs may be removed and the rims may be matched by any homeomorphism. -/
theorem exercise_4_7_surface {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Surface X) (hY : Surface Y) (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Surface (definition_4_8 hX hY p q φ) := by
  letI := hX.1; letI := hY.1
  let a : Circle → p.rest ⊕ q.rest := fun z => .inl (p.edge z)
  let b : Circle → p.rest ⊕ q.rest := fun z => .inr (q.edge (φ z))
  have s : Sewn a b (fun y => (Quotient.mk _ y : Sew a b)) :=
    sewn (continuous_inl.comp p.edge_cont) (continuous_inr.comp (q.edge_cont.comp φ.continuous))
      (Sum.inl_injective.comp p.edge_inj) (Sum.inr_injective.comp (q.edge_inj.comp φ.injective))
      fun _ _ => Sum.inl_ne_inr
  refine s.surface (fun u t => u*Circle.exp t) (fun u => by simp) (fun u => ?_) (fun u => ?_) ?_
  · obtain ⟨δ,d0,α,h⟩ := patch_hem hX p (.refl _) u
    refine ⟨δ,d0,_,h.push .inl ?_⟩
    rintro y (⟨z,e⟩ | ⟨z,e⟩)
    · exact ⟨z,Sum.inl_injective e⟩
    · exact absurd e Sum.inr_ne_inl
  · obtain ⟨δ,d0,α,h⟩ := patch_hem hY q φ u
    refine ⟨δ,d0,_,h.push .inr ?_⟩
    rintro y (⟨z,e⟩ | ⟨z,e⟩)
    · exact absurd e Sum.inl_ne_inr
    · exact ⟨_,Sum.inr_injective e⟩
  · rintro (y | y) hy
    · exact round_push .inl (patch_off hX p y fun ⟨z,e⟩ => hy (.inl ⟨z,congrArg Sum.inl e⟩))
    · refine round_push .inr (patch_off hY q y fun ⟨z,e⟩ => hy (.inr ⟨φ.symm z,?_⟩))
      change Sum.inr (q.edge (φ (φ.symm z))) = _
      rw [φ.apply_symm_apply,e]

/-- What is left of a space when two open discs are removed. -/
abbrev TwoHoles (p q : Patch X) := ↥(p.core ∪ q.core)ᶜ

/-- The first rim among the remaining points, when the closed discs are disjoint. -/
def firstRim (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) (z : Circle) :
    TwoHoles p q :=
  ⟨p.map (Chapter01.rim z),by
    rintro (h | ⟨w,_,e⟩)
    · exact (p.edge z).property h
    · exact disjoint_left.mp d ⟨_,rfl⟩ ⟨w,e⟩⟩

/-- The second rim among the remaining points, when the closed discs are disjoint. -/
def secondRim (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) (z : Circle) :
    TwoHoles p q :=
  ⟨q.map (Chapter01.rim z),by
    rintro (⟨w,_,e⟩ | h)
    · exact disjoint_left.mp d ⟨w,e⟩ ⟨_,rfl⟩
    · exact (q.edge z).property h⟩

/-- Exercise 4.18, first part (p. 86, PDF 92): removing two disjoint discs from a surface and
gluing the two boundary circles always gives a surface. -/
theorem exercise_4_18_surface (hX : Surface X) (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) (φ : Circle ≃ₜ Circle) :
    Surface (Sew (firstRim p q d) (secondRim p q d ∘ φ)) := by
  letI := hX.1
  have cont (p : Patch X) : Continuous fun z => p.map (Chapter01.rim z) :=
    continuous_subtype_val.comp p.edge_cont
  have s := sewn (a := firstRim p q d) (b := secondRim p q d ∘ φ)
    (Continuous.subtype_mk (cont p) _) ((Continuous.subtype_mk (cont q) _).comp φ.continuous)
    (fun u v h => rim_inj' (p.embedding.injective (congrArg Subtype.val h)))
    (Injective.comp (fun u v h => rim_inj' (q.embedding.injective (congrArg Subtype.val h)))
      φ.injective)
    fun u v h => disjoint_left.mp d ⟨_,rfl⟩ ⟨_,(congrArg Subtype.val h).symm⟩
  have cl (p : Patch X) : IsClosed (range p.map) :=
    (isCompact_range p.embedding.continuous).isClosed
  have hem (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) (φ : Circle ≃ₜ Circle)
      {S : Set X} (hS : S = (p.core ∪ q.core)ᶜ) (c : Circle → S)
      (hc : ∀ z, (c z : X) = p.map (Chapter01.rim (φ z))) {rims : Set S}
      (hr : ∀ y ∈ rims, (∃ z, (y : X) = p.map (Chapter01.rim z)) ∨ (y : X) ∈ range q.map)
      (u : Circle) : ∃ δ > 0, ∃ α, Hem (fun t => c (u*Circle.exp t)) rims δ α := by
    obtain ⟨F,hF,hc',ho⟩ := patch_chart p (fun x _ => hX.2 x) φ
    refine hem_outside hF (fun z => (hc' z).trans (hc z).symm) (cl q).isOpen_compl
      (fun z h => disjoint_left.mp d ⟨_,rfl⟩ (hc' z ▸ h)) (fun z hz => ?_) ?_ u
    · rw [hS,mem_compl_iff,mem_union,or_iff_left fun k => hz (q.core_range k),ho,not_lt]
    · intro z hz y hy e
      rcases hr y hy with ⟨v,k⟩ | k
      · obtain ⟨w,rfl⟩ := φ.surjective v
        have : F z = F w := (e.trans k).trans (hc' w).symm
        rw [hF.injective this,Circle.norm_coe]
      · exact absurd (e ▸ k) hz
  refine s.surface (fun u t => u*Circle.exp t) (fun u => by simp) (fun u => ?_) (fun u => ?_) ?_
  · refine hem p q d (.refl _) rfl (firstRim p q d) (fun z => rfl) ?_ u
    rintro _ (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact .inl ⟨z,rfl⟩
    · exact .inr ⟨_,rfl⟩
  · refine hem q p d.symm φ (by rw [union_comm]) (secondRim p q d ∘ φ) (fun z => rfl) ?_ u
    rintro _ (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
  · intro y hy
    refine round_pull ((cl p).union (cl q)).isOpen_compl (fun x hx k => hx
      (union_subset_union p.core_range q.core_range k)) y ?_ (hX.2 _)
    rintro (⟨z,hz⟩ | ⟨z,hz⟩) <;>
      rcases (mem_closedBall_zero_iff.mp z.property).eq_or_lt with k | k
    · obtain ⟨u,rfl⟩ := rim_of k
      exact hy (.inl ⟨u,Subtype.ext hz⟩)
    · exact y.property (.inl ⟨z,k,hz⟩)
    · obtain ⟨u,rfl⟩ := rim_of k
      refine hy (.inr ⟨φ.symm u,Subtype.ext ?_⟩)
      change q.map (Chapter01.rim (φ (φ.symm u))) = _
      rw [φ.apply_symm_apply,hz]
    · exact y.property (.inr ⟨z,k,hz⟩)
abbrev ConnectedSumsAreSurfaces := @exercise_4_7_surface
abbrev SelfGluedSurfacesAreSurfaces := @exercise_4_18_surface

end
end Kinsey.TopologyOfSurfaces.Chapter04
