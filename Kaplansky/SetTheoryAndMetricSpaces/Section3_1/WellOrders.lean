import Mathlib.Order.InitialSeg
import Mathlib.Order.Hom.Set
import Mathlib.Order.UpperLower.Basic
import Mathlib.SetTheory.Cardinal.Order

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section3_1
open Set Function
universe u v

abbrev wellOrdered (α : Type u) [LinearOrder α] : Prop := WellFoundedLT α
abbrev WellOrderedSet := wellOrdered
abbrev descendingChainCondition (α : Type u) [PartialOrder α] : Prop := WellFoundedLT α
abbrev DescendingChainCondition := descendingChainCondition
abbrev ideal {α : Type u} [PartialOrder α] (I : Set α) : Prop := IsLowerSet I
abbrev OrderIdeal := @ideal
abbrev segment {α : Type u} [PartialOrder α] (a : α) : Set α := Iio a
abbrev InitialSegment := @segment

theorem theorem_17 (α : Type u) [LinearOrder α] :
    WellFoundedLT α ↔ ¬ ∃ f : ℕ → α, ∀ n, f (n + 1) < f n := by
  rw [WellFoundedLT, isWellFounded_iff, wellFounded_iff_isEmpty_descending_chain]
  simp only [isEmpty_subtype, not_exists]
abbrev WellOrderingIffNoInfiniteDescent := theorem_17

theorem theorem_18 {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {I : Set α} (hI : IsLowerSet I) : I = univ ∨ ∃ a, I = Iio a :=
  hI.eq_univ_or_Iio
abbrev IdealIsWholeOrInitialSegment := @theorem_18

theorem theorem_19 (α : Type u) [LinearOrder α]
    (h : ∀ a : α, WellFoundedLT (Iio a)) : WellFoundedLT α := by
  refine ⟨wellFounded_iff_wellFounded_subrel.mpr ?_⟩
  intro a
  exact (h a).wf
abbrev WellOrderedSegmentsImplyWellOrdering := theorem_19

theorem theorem_20 {α : Type u} [LinearOrder α] [WellFoundedLT α] (a : α) :
    ¬ Nonempty (α ≃o Iio a) := by
  rintro ⟨e⟩
  have hm : StrictMono (fun x => (e x).val) := fun x y h => e.strictMono h
  exact (not_lt_of_ge (hm.le_apply (x := a))) (e a).property
abbrev NoOrderIsomorphismWithProperInitialSegment := @theorem_20

theorem theorem_21 (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β]
    [WellFoundedLT α] [WellFoundedLT β] :
    (∃ I : Set β, IsLowerSet I ∧ Nonempty (α ≃o I)) ∨
    (∃ I : Set α, IsLowerSet I ∧ Nonempty (β ≃o I)) := by
  rcases InitialSeg.total (α := α) (β := β) (· < ·) (· < ·) with f | f
  · exact Or.inl ⟨range f, f.isLowerSet_range, ⟨f.toOrderEmbedding.orderIso⟩⟩
  · exact Or.inr ⟨range f, f.isLowerSet_range, ⟨f.toOrderEmbedding.orderIso⟩⟩
abbrev WellOrdersAreComparableByInitialSegments := theorem_21

theorem theorem_22 (α : Type u) : ∃ (_ : LinearOrder α), WellFoundedLT α :=
  exists_wellFoundedLT α
abbrev EverySetCanBeWellOrdered := theorem_22

theorem theorem_23 (S : Set Cardinal.{u}) : WellFoundedLT S := inferInstance
abbrev SetsOfCardinalsAreWellOrdered := theorem_23

end Kaplansky.SetTheoryAndMetricSpaces.Section3_1

