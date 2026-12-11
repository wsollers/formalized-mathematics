import Mathlib.Data.Set.Image

/-! Characterizations of injectivity and surjectivity by set images. -/
namespace Halmos.NaiveSetTheory.Section10

universe u v
variable {α : Type u} {β : Type v}

theorem exercise_P049L029 (f : α → β) :
    (∀ A B : Set α, f '' (A ∩ B) = (f '' A) ∩ (f '' B)) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    have hm : f x ∈ (f '' ({x} : Set α)) ∩ (f '' ({y} : Set α)) :=
      ⟨⟨x, rfl, rfl⟩, ⟨y, rfl, hxy.symm⟩⟩
    rw [← h {x} {y}] at hm
    obtain ⟨z, hz, _⟩ := hm
    exact hz.1.symm.trans hz.2
  · intro hf _ _; exact Set.image_inter hf
abbrev ImagePreservesBinaryIntersectionsIffInjective := @exercise_P049L029

theorem exercise_P049L031 (f : α → β) :
    (∀ A : Set α, f '' Aᶜ ⊆ (f '' A)ᶜ) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    by_contra hn
    have hm : f y ∈ f '' ({x} : Set α)ᶜ := ⟨y, Ne.symm hn, rfl⟩
    exact h {x} hm ⟨x, rfl, hxy⟩
  · intro hf _; exact Set.image_compl_subset hf
abbrev ImageComplementInclusionIffInjective := @exercise_P049L031

theorem exercise_P049L032 (f : α → β) :
    (∀ A : Set α, (f '' A)ᶜ ⊆ f '' Aᶜ) ↔ Function.Surjective f := by
  constructor
  · intro h y
    have hy : y ∈ (f '' (∅ : Set α))ᶜ := by simp
    obtain ⟨x, _, hx⟩ := h ∅ hy
    exact ⟨x, hx⟩
  · intro hf _; exact Set.subset_image_compl hf
abbrev ComplementImageInclusionIffOnto := @exercise_P049L032

theorem exercise_P049L034 (f : α → β) (g : β → α) (h : Function.LeftInverse g f) :
    Function.Injective f ∧ Function.Surjective g := ⟨h.injective, h.surjective⟩
abbrev LeftInverseImpliesInjectiveAndOnto := @exercise_P049L034

end Halmos.NaiveSetTheory.Section10
