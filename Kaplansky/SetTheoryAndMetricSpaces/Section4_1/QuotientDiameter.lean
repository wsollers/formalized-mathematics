import Kaplansky.SetTheoryAndMetricSpaces.Section4_1.Exercises

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_1
open Set
universe u

theorem exercise_19 (α : Type u) [PseudoMetricSpace α] :
    Equivalence (fun a b : α => dist a b = 0) ∧
    (∀ a b : α, SeparationQuotient.mk a = SeparationQuotient.mk b ↔ dist a b = 0) ∧
    (∃ m : MetricSpace (SeparationQuotient α), ∀ a b : α,
      @dist _ m.toDist (SeparationQuotient.mk a) (SeparationQuotient.mk b) = dist a b) := by
  refine ⟨⟨dist_self, fun h => by simpa only [dist_comm] using h, ?_⟩, ?_, ?_⟩
  · intro a b c hab hbc
    apply le_antisymm _ dist_nonneg
    simpa only [hab, hbc, add_zero] using dist_triangle a b c
  · intro a b
    rw [← dist_eq_zero, SeparationQuotient.dist_mk]
  · exact ⟨inferInstance, SeparationQuotient.dist_mk⟩
abbrev PseudometricQuotient := exercise_19

theorem exercise_20 {α : Type u} [MetricSpace α] :
    (∀ B C : Set α, Bornology.IsBounded B → Bornology.IsBounded C →
      Bornology.IsBounded (B ∪ C)) ∧
    (∀ S : Set (Set α), S.Finite → (∀ A ∈ S, Bornology.IsBounded A) →
      Bornology.IsBounded (⋃₀ S)) ∧
    (∀ B C : Set α, (B ∩ C).Nonempty → Metric.ediam (B ∪ C) ≤ Metric.ediam B + Metric.ediam C) :=
  ⟨fun _ _ hB hC => hB.union hC,
    fun _ hS h => (Bornology.isBounded_sUnion hS).mpr h,
    fun _ _ h => Metric.ediam_union_le h⟩
abbrev FiniteUnionsHaveFiniteDiameter := @exercise_20

end Kaplansky.SetTheoryAndMetricSpaces.Section4_1
