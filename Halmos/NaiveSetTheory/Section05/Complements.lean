import Halmos.NaiveSetTheory.Section02.Specification
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.SymmDiff
import Mathlib.Order.BooleanAlgebra.Set

/-! Relative complements and bounded intersections. -/
namespace Halmos.NaiveSetTheory.Section05

universe u
variable {α : Type u}

abbrev definition_P025L004 (A B : Set α) := A \ B
abbrev Difference := @definition_P025L004

abbrev definition_P025L014 (E A : Set α) := E \ A
abbrev RelativeComplement := @definition_P025L014

theorem theorem_P025L016 (E A : Set α) (h : A ⊆ E) : E \ (E \ A) = A := sdiff_sdiff_eq_self h
abbrev ComplementInvolutive := @theorem_P025L016

theorem theorem_P025L018 (E : Set α) : E \ ∅ = E := sdiff_bot
abbrev ComplementEmpty := @theorem_P025L018

theorem theorem_P025L018O02 (E : Set α) : E \ E = ∅ := sdiff_self
abbrev ComplementAmbient := @theorem_P025L018O02

theorem theorem_P025L019 (E A : Set α) : A ∩ (E \ A) = ∅ := by ext; simp
abbrev IntersectionComplement := @theorem_P025L019

theorem theorem_P025L021 (E A : Set α) (h : A ⊆ E) : A ∪ (E \ A) = E := Set.union_sdiff_cancel h
abbrev UnionComplement := @theorem_P025L021

theorem prose_candidate_P025L023 (E A B : Set α) (hA : A ⊆ E) (_hB : B ⊆ E) :
    A ⊆ B ↔ E \ B ⊆ E \ A := by
  constructor
  · intro h x hx; exact ⟨hx.1, fun ha => hx.2 (h ha)⟩
  · intro h x hx
    by_contra hn
    exact (h ⟨hA hx, hn⟩).2 hx
abbrev ComplementReversesInclusion := @prose_candidate_P025L023

theorem theorem_P025L027 (E A B : Set α) : E \ (A ∪ B) = (E \ A) ∩ (E \ B) := sdiff_sup
abbrev ComplementUnion := @theorem_P025L027

theorem theorem_P025L029 (E A B : Set α) : E \ (A ∩ B) = (E \ A) ∪ (E \ B) := sdiff_inf
abbrev ComplementIntersection := @theorem_P025L029

theorem exercise_P026L014 (E A B : Set α) (hA : A ⊆ E) : A \ B = A ∩ (E \ B) := by
  ext x
  exact ⟨fun h => ⟨h.1, hA h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
abbrev DifferenceAsIntersectionComplement := @exercise_P026L014

theorem prose_candidate_P026L015 (A B : Set α) : A ⊆ B ↔ A \ B = ∅ := sdiff_eq_bot_iff.symm
abbrev SubsetIffDifferenceEmpty := @prose_candidate_P026L015

theorem exercise_P026L016 (A B : Set α) : A \ (A \ B) = A ∩ B := sdiff_sdiff_right_self
abbrev DifferenceDifference := @exercise_P026L016

theorem exercise_P026L017 (A B C : Set α) : A ∩ (B \ C) = (A ∩ B) \ (A ∩ C) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, fun h => hc h.2⟩
  · rintro ⟨⟨ha, hb⟩, h⟩; exact ⟨ha, hb, fun hc => h ⟨ha, hc⟩⟩
abbrev IntersectionDifference := @exercise_P026L017

theorem exercise_P026L020 (E A B C : Set α) (hB : B ⊆ E) :
    A ∩ B ⊆ (A ∩ C) ∪ (B ∩ (E \ C)) := by
  intro x h
  by_cases hc : x ∈ C
  · exact Or.inl ⟨h.1, hc⟩
  · exact Or.inr ⟨h.2, hB h.2, hc⟩
abbrev IntersectionSubsetComplementSplit := @exercise_P026L020

theorem exercise_P026L021 (E A B C : Set α) :
    (A ∪ C) ∩ (B ∪ (E \ C)) ⊆ A ∪ B := by
  rintro x ⟨ha | hc, hb | hn⟩
  · exact Or.inl ha
  · exact Or.inl ha
  · exact Or.inr hb
  · exact (hn.2 hc).elim
abbrev ComplementSplitSubsetUnion := @exercise_P026L021

abbrev definition_P026L023 (A B : Set α) := symmDiff A B
abbrev SymmetricDifference := @definition_P026L023

theorem SymmetricDifferenceBridge (A B : Set α) : SymmetricDifference A B = (A \ B) ∪ (B \ A) :=
  Set.symmDiff_def A B

theorem theorem_P026L030 (A B : Set α) : symmDiff A B = symmDiff B A := symmDiff_comm A B
abbrev SymmetricDifferenceCommutative := @theorem_P026L030

theorem theorem_P026L030O02 (A B C : Set α) : symmDiff (symmDiff A B) C = symmDiff A (symmDiff B C) :=
  symmDiff_assoc A B C
abbrev SymmetricDifferenceAssociative := @theorem_P026L030O02

theorem theorem_P026L031 (A : Set α) : symmDiff A ∅ = A := symmDiff_bot A
abbrev SymmetricDifferenceEmpty := @theorem_P026L031

theorem theorem_P026L031O02 (A : Set α) : symmDiff A A = ∅ := symmDiff_self A
abbrev SymmetricDifferenceSelf := @theorem_P026L031O02

theorem prose_candidate_P026L035 :
    ¬ ∃ I : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ I ↔ ∀ A ∈ (∅ : ZFSet.{u}), x ∈ A := by
  rintro ⟨I, h⟩
  obtain ⟨x, hx⟩ := Section02.NoUniversalSet I
  exact hx ((h x).mpr (fun A hA => (ZFSet.notMem_empty A hA).elim))
abbrev UnrestrictedEmptyIntersectionDoesNotExist := @prose_candidate_P026L035

abbrev definition_P027L012 (E : Set α) (C : Set (Set α)) := E ∩ ⋂₀ C
abbrev BoundedIntersection := @definition_P027L012

theorem theorem_P027L017 (E : Set α) (C : Set (Set α)) (hne : C.Nonempty)
    (h : ∀ A ∈ C, A ⊆ E) : BoundedIntersection E C = ⋂₀ C := by
  obtain ⟨A, hA⟩ := hne
  exact Set.inter_eq_right.mpr ((Set.sInter_subset_of_mem hA).trans (h A hA))
abbrev BoundedIntersectionAgreesWhenNonempty := @theorem_P027L017

theorem theorem_P027L021 (E : Set α) : BoundedIntersection E ∅ = E := by
  simp [BoundedIntersection, definition_P027L012]
abbrev BoundedEmptyIntersection := @theorem_P027L021

theorem prose_candidate_P027L023 (E : Set α) (C : Set (Set α)) :
    BoundedIntersection E C = ⋂₀ insert E C := (Set.sInter_insert E C).symm
abbrev BoundedIntersectionByAdjoiningAmbient := @prose_candidate_P027L023

end Halmos.NaiveSetTheory.Section05
