import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.Functions

/-! # Section 1.4: Composition and inverses -/
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem exercise_1 (f : α → β) (g : β → γ) :
    (Function.Injective f → Function.Injective g → Function.Injective (g ∘ f)) ∧
    (Function.Injective (g ∘ f) → Function.Injective f) ∧
    (Function.Surjective f → Function.Injective (g ∘ f) → Function.Injective g) ∧
    (∃ f : Unit → Bool, ∃ g : Bool → Unit,
      Function.Injective (g ∘ f) ∧ ¬ Function.Injective g) := by
  refine ⟨fun hf hg => hg.comp hf, fun h => h.of_comp,
    fun hf h => h.of_comp_right hf, ?_⟩
  exact ⟨fun _ => false, fun _ => (), by decide, by decide⟩
abbrev CompositionAndInjectivity := @exercise_1

theorem exercise_2 (f : α → β) (g : β → γ) :
    (Function.Surjective f → Function.Surjective g → Function.Surjective (g ∘ f)) ∧
    (Function.Surjective (g ∘ f) → Function.Surjective g) ∧
    (Function.Injective g → Function.Surjective (g ∘ f) → Function.Surjective f) ∧
    (∃ f : Unit → Bool, ∃ g : Bool → Unit,
      Function.Surjective (g ∘ f) ∧ ¬ Function.Surjective f) := by
  refine ⟨fun hf hg => hg.comp hf, fun h => h.of_comp,
    fun hg h => h.of_comp_left hg, ?_⟩
  exact ⟨fun _ => false, fun _ => (), by decide, by decide⟩
abbrev CompositionAndSurjectivity := @exercise_2

theorem exercise_3 (f : α → β) :
    Function.Bijective f ↔ ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f :=
  Function.bijective_iff_has_inverse
abbrev BijectionIffTwoSidedInverse := @exercise_3

theorem exercise_4 (e : α ≃ β) (d : β ≃ γ) :
    Function.Bijective (d ∘ e) ∧
      ((e.trans d).symm : γ → α) = e.symm ∘ d.symm :=
  ⟨d.bijective.comp e.bijective, rfl⟩
abbrev InverseOfCompositeBijections := @exercise_4

end Kaplansky.SetTheoryAndMetricSpaces.Section1_4
