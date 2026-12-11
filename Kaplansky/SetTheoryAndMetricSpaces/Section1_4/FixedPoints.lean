import Kaplansky.SetTheoryAndMetricSpaces.Section1_4.Images
import Mathlib.Order.FixedPoints
import Mathlib.Order.OrderIsoNat

noncomputable section
set_option autoImplicit false
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_4
universe u v w
variable {α : Type u} {β : Type v} {ι : Type w}
open Set

theorem exercise_15 [CompleteLattice α] (f : α → α) (hf : Monotone f) :
    ∃ a, f a = a := ⟨(⟨f, hf⟩ : α →o α).lfp, (⟨f, hf⟩ : α →o α).map_lfp⟩
abbrev MonotoneMapHasFixedPoint := @exercise_15

theorem exercise_16 [LinearOrder α] [PartialOrder β] (f : α → β)
    (hf : Monotone f) (hi : Function.Injective f) (a b : α) :
    f a ≤ f b → a ≤ b := (hf.strictMono_of_injective hi).le_iff_le.mp
abbrev MonotoneInjectionReflectsOrder := @exercise_16

theorem exercise_17 (f : α → α) :
    (∀ B C : Set α, f '' B = B → f '' C = C → f '' (B ∪ C) = B ∪ C) ∧
    (∀ S : ι → Set α, (∀ i, f '' S i = S i) → f '' (⋃ i, S i) = ⋃ i, S i) ∧
    (∃! S : Set α, IsGreatest {B | f '' B = B} S) ∧
    (∃ (g : Bool → Bool) (B C : Set Bool),
      InjOn g B ∧ InjOn g C ∧ ¬ InjOn g (B ∪ C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B C hB hC
    rw [image_union, hB, hC]
  · intro S hS
    simp only [image_iUnion, hS]
  · let F : Set α →o Set α := ⟨fun S => f '' S, fun _ _ h => image_mono h⟩
    refine ⟨F.gfp, F.isGreatest_gfp, ?_⟩
    intro S hS
    exact hS.unique F.isGreatest_gfp
  · refine ⟨fun _ => false, {false}, {true}, injOn_singleton _ _, injOn_singleton _ _, ?_⟩
    intro h
    exact Bool.false_ne_true (h (by simp) (by simp) rfl)
abbrev LargestInvariantSubset := @exercise_17

theorem exercise_18 :
    (∀ (x₀ : α) (g : α → α), (fun _ : α => x₀) ∘ g = (fun _ => x₀)) ∧
    (∀ (_ : Nonempty α) (f : α → α), (∀ g : α → α, f ∘ g = f) →
      ∃ x₀, f = fun _ => x₀) := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro h f hf
  obtain ⟨a⟩ := h
  exact ⟨f a, (hf (fun _ => a)).symm⟩
abbrev LeftAbsorbingMapsAreConstant := @exercise_18

theorem exercise_19 [LinearOrder α] [Infinite α] :
    Nonempty (ℕ+ ↪o α) ∨ Nonempty (OrderDual ℕ+ ↪o α) := by
  let f := Infinite.natEmbedding α
  obtain ⟨g, hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (α := α) (· ≤ ·) f
  · have hm : StrictMono (fun n : ℕ+ => f (g (n : ℕ))) := by
      intro a b hab
      refine lt_of_le_of_ne (hg _ _ hab) ?_
      intro he
      have := g.injective (f.injective he)
      exact (ne_of_lt hab) (Subtype.ext this)
    exact Or.inl ⟨OrderEmbedding.ofStrictMono _ hm⟩
  · have hm : StrictMono (fun n : OrderDual ℕ+ => f (g ((OrderDual.ofDual n : ℕ+) : ℕ))) := by
      intro a b hab
      exact lt_of_not_ge (hg ((OrderDual.ofDual b : ℕ+) : ℕ)
        ((OrderDual.ofDual a : ℕ+) : ℕ) hab)
    exact Or.inr ⟨OrderEmbedding.ofStrictMono _ hm⟩
abbrev InfiniteChainContainsIncreasingOrDecreasingIntegers := @exercise_19
end Kaplansky.SetTheoryAndMetricSpaces.Section1_4

