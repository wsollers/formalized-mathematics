import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.Iteration
import Mathlib.Data.Set.Lattice.Image

set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4
universe u v w z
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type z}
open Set

theorem exercise_9 (f : α → β) (A B : Set α) (C D : Set β) :
    (A ⊆ B → f '' A ⊆ f '' B) ∧
    (C ⊆ D → f ⁻¹' C ⊆ f ⁻¹' D) ∧
    (Function.Surjective f → f '' (f ⁻¹' C) = C) ∧
    (Function.Injective f → f ⁻¹' (f '' A) = A) :=
  ⟨image_mono, preimage_mono, image_preimage_eq C, preimage_image_eq A⟩
abbrev ImagePreimageMonotonicityAndInverses := @exercise_9

theorem exercise_10 (f : α → β) (A B : Set α) (C D : Set β) :
    f '' (A ∪ B) = f '' A ∪ f '' B ∧
    f ⁻¹' (C ∪ D) = f ⁻¹' C ∪ f ⁻¹' D ∧
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B ∧
    f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D ∧
    ((∀ S T : Set α, f '' (S ∩ T) = f '' S ∩ f '' T) ↔ Function.Injective f) := by
  refine ⟨image_union f A B, rfl, image_inter_subset f A B, rfl, ?_⟩
  constructor
  · intro h a b hab
    have hm : f a ∈ f '' ({a} ∩ {b}) := by
      rw [h]
      exact ⟨⟨a, rfl, rfl⟩, ⟨b, rfl, hab.symm⟩⟩
    obtain ⟨x, hx, _⟩ := hm
    exact hx.1.symm.trans hx.2
  · exact fun hf _ _ => image_inter hf
abbrev ImagesAndPreimagesOfBinaryOperations := @exercise_10

theorem exercise_11 (f : α → β) (A : ι → Set α) (B : ι → Set β) :
    f '' (⋃ i, A i) = ⋃ i, f '' A i ∧
    f ⁻¹' (⋃ i, B i) = ⋃ i, f ⁻¹' B i ∧
    f ⁻¹' (⋂ i, B i) = ⋂ i, f ⁻¹' B i ∧
    f '' (⋂ i, A i) ⊆ ⋂ i, f '' A i ∧
    (∀ (_ : Nonempty ι), Function.Injective f → f '' (⋂ i, A i) = ⋂ i, f '' A i) ∧
    (Function.Bijective f → f '' (⋂ i, A i) = ⋂ i, f '' A i) ∧
    (∀ (_ : IsEmpty ι), (f '' (⋂ i, A i) = ⋂ i, f '' A i) ↔ Function.Surjective f) := by
  refine ⟨image_iUnion, preimage_iUnion, preimage_iInter, image_iInter_subset A f,
    fun _ hf => hf.injOn.image_iInter_eq, fun hf => image_iInter hf A, ?_⟩
  intro hi
  simp only [iInter_of_empty, image_univ, range_eq_univ]
abbrev ImagesAndPreimagesOfIndexedOperations := @exercise_11

theorem exercise_12 (f : α → β) (B : Set β) :
    f ⁻¹' Bᶜ = (f ⁻¹' B)ᶜ ∧
    ((∀ A : Set α, (f '' A)ᶜ ⊆ f '' Aᶜ) ↔ Function.Surjective f) ∧
    ((∀ A : Set α, f '' Aᶜ ⊆ (f '' A)ᶜ) ↔ Function.Injective f) := by
  refine ⟨rfl, ⟨?_, fun hf _ => subset_image_compl hf⟩,
    ⟨?_, fun hf _ => image_compl_subset hf⟩⟩
  · intro h y
    simpa using h ∅ (show y ∈ (f '' (∅ : Set α))ᶜ by simp)
  · intro h a b hab
    by_contra hn
    have hm : f a ∈ f '' ({b} : Set α)ᶜ := ⟨a, hn, rfl⟩
    exact h {b} hm ⟨b, rfl, hab.symm⟩
abbrev ImagesPreimagesAndComplements := @exercise_12

theorem exercise_13 (f : α → β) (g : β → γ) :
    (Function.Injective (g ∘ f) ↔ Function.Injective f ∧ InjOn g (range f)) ∧
    (Function.Surjective (g ∘ f) ↔ SurjOn g (range f) univ) := by
  constructor
  · constructor
    · intro h
      refine ⟨h.of_comp, ?_⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      exact congrArg f (h hab)
    · rintro ⟨hf, hg⟩ a b h
      exact hf (hg ⟨a, rfl⟩ ⟨b, rfl⟩ h)
  · constructor
    · intro h y _
      obtain ⟨x, hx⟩ := h y
      exact ⟨f x, ⟨x, rfl⟩, hx⟩
    · intro h y
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h (mem_univ y)
      exact ⟨x, hx⟩
abbrev CompositeCriteriaOnRange := @exercise_13

theorem exercise_14 (A B : Set α) :
    characteristicFunction (A ∩ B) = characteristicFunction A * characteristicFunction B ∧
    characteristicFunction Aᶜ = 1 - characteristicFunction A ∧
    characteristicFunction A + characteristicFunction B =
      characteristicFunction (A ∪ B) + characteristicFunction (A ∩ B) := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
    simp [characteristicFunction, ha, hb]
abbrev CharacteristicFunctionIdentities := @exercise_14
end Kaplansky.SetTheoryAndMetricSpaces.Section1_4
