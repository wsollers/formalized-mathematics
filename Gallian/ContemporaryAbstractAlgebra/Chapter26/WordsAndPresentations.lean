import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter26
variable {A G : Type*} [Group G]

abbrev p453_l15 (S : Type*) := List (S × Bool)
abbrev Word := @p453_l15

abbrev p453_l22 (u v : List (A × Bool)) := u ++ v
abbrev Juxtaposition := @p453_l22

abbrev p453_l38 (u v : List (A × Bool)) := FreeGroup.mk u = FreeGroup.mk v
abbrev EquivalentWords := @p453_l38

theorem theorem_26_1 (S : Type*) : Nonempty (Group (FreeGroup S)) := ⟨inferInstance⟩
abbrev WordClassesFormGroup := @theorem_26_1

theorem p454_l22 (f : A → G) : ∃! φ : FreeGroup A →* G, ∀ a, φ (FreeGroup.of a) = f a := by
  refine ⟨FreeGroup.lift f, fun _ => FreeGroup.lift_apply_of, ?_⟩
  intro g hg
  exact DFunLike.ext _ _ fun _ => FreeGroup.lift_unique g hg
abbrev UniqueExtensionFromGenerators := @p454_l22

theorem theorem_26_2 (K : Type*) [Group K] : ∃ φ : FreeGroup K →* K, Function.Surjective φ :=
  ⟨FreeGroup.prod, FreeGroup.prod_surjective⟩
abbrev FreeGroupSurjection := @theorem_26_2

theorem p455_l20 (K : Type*) [Group K] :
    ∃ φ : FreeGroup K →* K, Nonempty ((FreeGroup K ⧸ φ.ker) ≃* K) := by
  obtain ⟨φ, hφ⟩ := theorem_26_2 K
  exact ⟨φ, ⟨QuotientGroup.quotientKerEquivOfSurjective φ hφ⟩⟩
abbrev UniversalQuotient := @p455_l20

abbrev p456_l09 (rels : Set (FreeGroup A)) := PresentedGroup rels
abbrev Presentation := @p456_l09

theorem p456_l11 (rels : Set (FreeGroup A)) (r : FreeGroup A) (hr : r ∈ rels) :
    PresentedGroup.mk rels r = 1 := PresentedGroup.one_of_mem hr
abbrev RelationsVanish := @p456_l11

theorem theorem_26_3 {s t : Set (FreeGroup A)} (h : s ⊆ t) :
    ∃ φ : PresentedGroup s →* PresentedGroup t, Function.Surjective φ := by
  let φ : PresentedGroup s →* PresentedGroup t :=
    PresentedGroup.map (MonoidHom.id _) (fun _ hx => h hx)
  refine ⟨φ, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective t y
  exact ⟨PresentedGroup.mk s x, rfl⟩
abbrev ExtraRelationsGiveQuotient := @theorem_26_3

theorem p457_l14 (rels : Set (FreeGroup A)) (f : A → G) (h : ∀ r ∈ rels, FreeGroup.lift f r = 1) :
    ∃! φ : PresentedGroup rels →* G, ∀ a, φ (PresentedGroup.of a) = f a := by
  refine ⟨PresentedGroup.toGroup h, fun _ => PresentedGroup.toGroup.of h, ?_⟩
  intro ψ hψ
  exact PresentedGroup.ext fun x => (hψ x).trans (PresentedGroup.toGroup.of h).symm
abbrev ExtensionRespectsRelations := @p457_l14

theorem p457_l19 {H K : Type*} [Group H] [Group K] [Fintype H] [Fintype K]
    (φ : H →* K) (hφ : Function.Surjective φ) (h : Fintype.card H ≤ Fintype.card K) :
    Nonempty (H ≃* K) :=
  ⟨MulEquiv.ofBijective φ ((Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hφ, le_antisymm h (Fintype.card_le_of_surjective _ hφ)⟩)⟩
abbrev EqualSizeForcesIsomorphism := @p457_l19

end Gallian.ContemporaryAbstractAlgebra.Chapter26
