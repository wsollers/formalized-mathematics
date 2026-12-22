import Kinsey.TopologyOfSurfaces.Chapter04.Manifolds

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
noncomputable section

variable {A B I X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- A seam imposes just the specified identifications and their consequences. -/
def seam (a : I → A) (b : I → B) (x y : A ⊕ B) :=
  ∃ i, x = .inl (a i) ∧ y = .inr (b i)

abbrev Glue (a : I → A) (b : I → B) :=
  Quotient (Relation.EqvGen.setoid (seam a b))

lemma glueModel (a : I → A) (b : I → B) (f : A → X) (g : B → X)
    (hf : Injective f) (hg : Injective g)
    (hq : IsQuotientMap (Sum.elim f g))
    (join : ∀ x y, f x = g y ↔ ∃ i, x = a i ∧ y = b i) :
    Nonempty (Glue a b ≃ₜ X) := by
  let s := Relation.EqvGen.setoid (seam a b)
  have sub : s ≤ Setoid.ker (Sum.elim f g) := by
    apply Setoid.eqvGen_le
    rintro x y ⟨i,rfl,rfl⟩
    exact (join _ _).mpr ⟨i,rfl,rfl⟩
  have cross (x : A) (y : B) (h : f x = g y) : s.r (.inl x) (.inr y) := by
    obtain ⟨i,rfl,rfl⟩ := (join _ _).mp h
    exact Relation.EqvGen.rel _ _ ⟨i,rfl,rfl⟩
  have h : Setoid.ker (Sum.elim f g) ≤ s := by
    rintro (x | x) (y | y) h
    · exact (hf h) ▸ s.refl _
    · exact cross x y h
    · exact s.symm (cross y x (Eq.symm h))
    · exact (hg h) ▸ s.refl _
  change Nonempty (Quotient s ≃ₜ X)
  rw [le_antisymm sub h]
  exact ⟨Chapter03.quotientModel hq⟩

structure Patch (X : Type*) [TopologicalSpace X] where
  map : Chapter01.Disc → X
  embedding : IsEmbedding map
  openCore : IsOpen (map '' {z | ‖z.val‖ < 1})

def Patch.core (p : Patch X) := p.map '' {z | ‖z.val‖ < 1}
abbrev Patch.rest (p : Patch X) := ↥(p.coreᶜ)

def Patch.edge (p : Patch X) (z : Circle) : p.rest :=
  ⟨p.map (Chapter01.rim z),by
    rintro ⟨w,hw,e⟩
    have := p.embedding.injective e
    subst w
    exact (lt_irrefl (1 : ℝ)) (by simpa [Chapter01.rim,z.norm_coe] using hw)⟩

abbrev definition_4_8 (_ : Surface X) (_ : Surface Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) := Glue p.edge (q.edge ∘ φ)
abbrev ConnectedSum := @definition_4_8

/-- The cap needs only a disc coordinate respecting the seam. -/
lemma restore_cap (h : Surface X) (p : Patch X) (a : Circle → A)
    (e : A ≃ₜ Chapter01.Disc) (he : ∀ z, e (a z) = Chapter01.rim z) :
    Nonempty (Glue p.edge a ≃ₜ X) := by
  letI : T2Space X := h.1
  let inc : p.rest → X := Subtype.val
  let g := p.map ∘ e
  have q : IsQuotientMap (Sum.elim inc g) := by
    have hc : IsClosed p.coreᶜ := p.openCore.isClosed_compl
    have hclosed : IsClosedMap g := p.embedding.continuous.isClosedMap.comp e.isClosedMap
    refine (hc.isClosedMap_subtype_val.sumElim hclosed).isQuotientMap
      (continuous_subtype_val.sumElim (p.embedding.continuous.comp e.continuous)) ?_
    intro x
    by_cases hx : x ∈ p.core
    · obtain ⟨z,_,rfl⟩ := hx
      exact ⟨.inr (e.symm z),congrArg p.map (e.apply_symm_apply z)⟩
    · exact ⟨.inl ⟨x,hx⟩,rfl⟩
  refine glueModel _ _ inc g Subtype.val_injective (p.embedding.injective.comp e.injective) q ?_
  intro x y
  constructor
  · intro eq
    have hn : ‖(e y).val‖ ≤ 1 := mem_closedBall_zero_iff.mp (e y).property
    have heq : ‖(e y).val‖ = 1 := le_antisymm hn (not_lt.mp fun hy =>
      x.property ⟨e y,hy,eq.symm⟩)
    let u : Circle := ⟨(e y).val,mem_sphere_zero_iff_norm.mpr heq⟩
    exact ⟨u,Subtype.ext eq,e.injective (he u).symm⟩
  · rintro ⟨z,rfl,rfl⟩
    change _ = p.map (e (a z))
    rw [he]
    rfl

end
end Kinsey.TopologyOfSurfaces.Chapter04
