import Kaplansky.SetTheoryAndMetricSpaces.Section1_1.Inclusion
import Mathlib.Data.Set.SymmDiff
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Order.Filter.Cofinite

/-! # Section 1.2: Operations on sets
All operations are Mathlib operations. Relative complements use a specified U;
indexed complement identities retain the empty-index cases from the audit.
-/
noncomputable section
set_option autoImplicit false
open scoped symmDiff
namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_2
universe u v
variable {α : Type u} {ι : Type v}

abbrev intersection (A B : Set α) := A ∩ B
abbrev Intersection := @intersection

abbrev union (A B : Set α) := A ∪ B
abbrev Union := @union

abbrev relativeComplement (U A : Set α) := U \ A
abbrev RelativeComplement := @relativeComplement

abbrev setDifference (A B : Set α) := A \ B
abbrev SetDifference := @setDifference

abbrev tripleIntersection (A B C : Set α) := A ∩ B ∩ C
abbrev TripleIntersection := @tripleIntersection

abbrev indexedIntersection (F : ι → Set α) := ⋂ i, F i
abbrev IndexedIntersection := @indexedIntersection

abbrev indexedUnion (F : ι → Set α) := ⋃ i, F i
abbrev IndexedUnion := @indexedUnion

abbrev finiteIntersection (s : Finset ι) (F : ι → Set α) := ⋂ i ∈ s, F i
abbrev FiniteIntersection := @finiteIntersection

abbrev definition_P022L029_FiniteSetCardinalityNotation := @Set.ncard
abbrev FiniteSetCardinalityNotation := @definition_P022L029_FiniteSetCardinalityNotation

abbrev symmetricDifference (A B : Set α) := A ∆ B
abbrev SymmetricDifference := @symmetricDifference

abbrev definition_P023L017_CofiniteSubset (A : Set α) (B : Set A) := B ∈ Filter.cofinite
abbrev CofiniteSubset := @definition_P023L017_CofiniteSubset

theorem intersectionMembership (A B : Set α) (x : α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
abbrev IntersectionMembership := @intersectionMembership

theorem equation_1 (A B : Set α) : A ∩ B = B ∩ A := Set.inter_comm A B
abbrev IntersectionIsCommutative := @equation_1

theorem equation_1_prime (A B : Set α) : A ∪ B = B ∪ A := Set.union_comm A B
abbrev UnionIsCommutative := @equation_1_prime

theorem equation_3 (A B : Set α) : A ∩ B = A ↔ A ⊆ B := Set.inter_eq_left
abbrev IntersectionEqualsLeftIffIncluded := @equation_3

theorem equation_3_prime (A B : Set α) : A ∪ B = A ↔ B ⊆ A := Set.union_eq_left
abbrev UnionEqualsLeftIffRightIncluded := @equation_3_prime

theorem equation_2 (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := Set.inter_assoc A B C
abbrev IntersectionIsAssociative := @equation_2

theorem equation_2_prime (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := Set.union_assoc A B C
abbrev UnionIsAssociative := @equation_2_prime

theorem equation_5 (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Set.inter_union_distrib_left A B C
abbrev IntersectionDistributesOverUnion := @equation_5

theorem equation_5_prime (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := Set.union_inter_distrib_left A B C
abbrev UnionDistributesOverIntersection := @equation_5_prime

theorem equation_4 (A : Set α) : A ∩ ∅ = ∅ := Set.inter_empty A
abbrev IntersectionWithEmptySet := @equation_4

theorem equation_4_prime (A : Set α) : A ∪ ∅ = A := Set.union_empty A
abbrev UnionWithEmptySet := @equation_4_prime

theorem equation_6 (U A : Set α) (hA : A ⊆ U) : U \ (U \ A) = A := Set.sdiff_sdiff_cancel_left hA

abbrev RelativeComplementInvolution := @equation_6

theorem equation_7 (U A : Set α) (hA : A ⊆ U) :
    A ∩ (U \ A) = ∅ ∧ A ∪ (U \ A) = U :=
  ⟨Set.inter_sdiff_self A U, by rw [Set.union_comm]; exact Set.sdiff_union_of_subset hA⟩
abbrev RelativeComplementPartition := @equation_7

theorem equation_8 (U A B : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) :
    U \ (A ∩ B) = (U \ A) ∪ (U \ B) := Set.sdiff_inter
abbrev RelativeComplementOfIntersection := @equation_8

theorem equation_9 (U A B : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) :
    U \ (A ∪ B) = (U \ A) ∩ (U \ B) := Set.sdiff_inter_sdiff.symm
abbrev RelativeComplementOfUnion := @equation_9

theorem complementAsDifference (U A : Set α) : relativeComplement U A = U \ A := rfl
abbrev ComplementAsDifference := @complementAsDifference

theorem relativeComplementDeterminesSubset (U A B : Set α) (hA : A ⊆ U) (hB : B ⊆ U)
    (h : U \ A = U \ B) : A = B := (sdiff_right_inj hA hB).mp h

abbrev RelativeComplementDeterminesSubset := @relativeComplementDeterminesSubset

theorem differenceRestrictsRightOperand (A B : Set α) : A \ B = A \ (A ∩ B) := by
  rw [Set.inter_comm, Set.sdiff_inter_self_eq_sdiff]
abbrev DifferenceRestrictsRightOperand := @differenceRestrictsRightOperand

theorem tripleIntersectionRegrouping (A B C : Set α) :
    tripleIntersection A B C = (A ∩ B) ∩ C ∧ tripleIntersection A B C = A ∩ (B ∩ C) :=
  ⟨rfl, Set.inter_assoc A B C⟩
abbrev TripleIntersectionRegrouping := @tripleIntersectionRegrouping

theorem equation_5_double_prime (A B C : Set α) :
    (A ∪ B ∪ C) \ (A ∩ (B ∪ C)) = (A ∪ B ∪ C) \ ((A ∩ B) ∪ (A ∩ C)) := by
  rw [Set.inter_union_distrib_left]
abbrev ComplementsOfDistributiveExpressionsAgree := @equation_5_double_prime

theorem example_P018L012_IntersectionExampleA : ({2, 4} : Set ℤ) ∩ {2, 7} = {2} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega
abbrev IntersectionExampleA := @example_P018L012_IntersectionExampleA

theorem example_P018L013_IntersectionExampleB : ({2, 3, 7} : Set ℤ) ∩ {2, 7} = {2, 7} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega
abbrev IntersectionExampleB := @example_P018L013_IntersectionExampleB

theorem example_P018L014_IntersectionExampleC : ({2, 3} : Set ℤ) ∩ {4, 7} = ∅ := by
  norm_num [Set.inter_def, Set.ext_iff]

abbrev IntersectionExampleC := @example_P018L014_IntersectionExampleC

theorem example_P018L036_UnionExamples  :
    ({2, 4} : Set ℤ) ∪ {2, 7} = {2, 4, 7} ∧
    ({2, 3, 7} : Set ℤ) ∪ {2, 7} = {2, 3, 7} ∧
    ({2, 3} : Set ℤ) ∪ {4, 7} = {2, 3, 4, 7} := by
  refine ⟨?_, ?_, ?_⟩
  all_goals ext x
  all_goals simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  all_goals tauto

abbrev UnionExamples := @example_P018L036_UnionExamples

theorem exercise_1 (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := Set.union_inter_distrib_left A B C
abbrev ProveUnionDistributivity := @exercise_1

theorem exercise_2 (U A B : Set α) (hA : A ⊆ U) (hB : B ⊆ U) :
    U \ (U \ A) = A ∧ (A ∩ (U \ A) = ∅ ∧ A ∪ (U \ A) = U) ∧
    U \ (A ∩ B) = (U \ A) ∪ (U \ B) ∧ U \ (A ∪ B) = (U \ A) ∩ (U \ B) :=
  ⟨equation_6 U A hA, equation_7 U A hA, equation_8 U A B hA hB, equation_9 U A B hA hB⟩
abbrev ProveComplementLaws := @exercise_2

theorem exercise_3_a  :
    ({n : ℕ+ | Even n.val} ∩ {n | 3 ∣ n.val} = {n | 6 ∣ n.val}) ∧
    ({n : ℕ+ | Odd n.val} ∩ ({n | 3 ∣ n.val}ᶜ) = {n | Odd n.val ∧ ¬3 ∣ n.val}) ∧
    ({n : ℕ+ | Odd n.val} ∪ {n | 3 ∣ n.val} = {n | Odd n.val ∨ 3 ∣ n.val}) := by
  refine ⟨?_, rfl, rfl⟩
  ext n
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Nat.even_iff, Nat.dvd_iff_mod_eq_zero]
  omega
abbrev PositiveIntegerSetDescriptions := @exercise_3_a

theorem exercise_3_b  :
    {n : ℕ+ | Even n.val} ∩ ({n | Odd n.val} ∪ {n | 3 ∣ n.val}) =
    ({n : ℕ+ | Even n.val} ∩ {n | Odd n.val}) ∪ ({n | Even n.val} ∩ {n | 3 ∣ n.val}) :=
  Set.inter_union_distrib_left _ _ _
abbrev PositiveIntegerDistributivity := @exercise_3_b

theorem exercise_3 :
    (({n : ℕ+ | Even n.val} ∩ {n | 3 ∣ n.val} = {n | 6 ∣ n.val}) ∧
      ({n : ℕ+ | Odd n.val} ∩ ({n | 3 ∣ n.val}ᶜ) = {n | Odd n.val ∧ ¬3 ∣ n.val}) ∧
      ({n : ℕ+ | Odd n.val} ∪ {n | 3 ∣ n.val} = {n | Odd n.val ∨ 3 ∣ n.val})) ∧
    ({n : ℕ+ | Even n.val} ∩ ({n | Odd n.val} ∪ {n | 3 ∣ n.val}) =
      ({n : ℕ+ | Even n.val} ∩ {n | Odd n.val}) ∪ ({n | Even n.val} ∩ {n | 3 ∣ n.val})) :=
  ⟨exercise_3_a, exercise_3_b⟩

abbrev PositiveIntegerSetOperations := @exercise_3

theorem exercise_4 (A B C : Set α) : (A ∩ B) ∪ C = A ∩ (B ∪ C) ↔ C ⊆ A := by
  constructor
  · intro h x hx
    have : x ∈ A ∩ (B ∪ C) := h ▸ (Or.inr hx : x ∈ (A ∩ B) ∪ C)
    exact this.1
  · intro h
    rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr h]
abbrev MixedDistributivityIffInclusion := @exercise_4

theorem exercise_5 (U A B : Set α) (hA : A ⊆ U) (_hB : B ⊆ U) :
    A ∩ (U \ B) = ∅ ↔ A ⊆ B := by
  constructor
  · intro h x hx
    by_contra hn
    have : x ∈ A ∩ (U \ B) := ⟨hx, hA hx, hn⟩
    rw [h] at this
    exact this
  · intro h
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    exact fun hx => hx.2.2 (h hx.1)
abbrev DisjointComplementIffInclusion := @exercise_5

theorem exercise_6 (A B : Set α) (hA : A.Finite) (hB : B.Finite) :
    (A ∩ B).ncard + (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_inter_add_ncard_union A B hA hB
abbrev FiniteInclusionExclusion := @exercise_6

theorem exercise_7_a (A B C : Set α) : C \ (A ∪ B) = (C \ A) ∩ (C \ B) := Set.sdiff_inter_sdiff.symm
abbrev DifferenceOfUnion := @exercise_7_a

theorem exercise_7_b (A B C : Set α) : C \ (A ∩ B) = (C \ A) ∪ (C \ B) := Set.sdiff_inter
abbrev DifferenceOfIntersection := @exercise_7_b

theorem exercise_7_c (A B : Set α) : B \ (B \ A) = A ∩ B := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto
abbrev DoubleDifference := @exercise_7_c

theorem exercise_7_d (A B : Set α) : (A \ B) ∪ (B \ A) = (A ∪ B) \ (A ∩ B) := by
  ext x
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
  tauto
abbrev SymmetricDifferenceAsUnionMinusIntersection := @exercise_7_d

theorem exercise_7 (A B C : Set α) :
    C \ (A ∪ B) = (C \ A) ∩ (C \ B) ∧ C \ (A ∩ B) = (C \ A) ∪ (C \ B) ∧
    B \ (B \ A) = A ∩ B ∧ (A \ B) ∪ (B \ A) = (A ∪ B) \ (A ∩ B) :=
  ⟨exercise_7_a A B C, exercise_7_b A B C, exercise_7_c A B, exercise_7_d A B⟩
abbrev DifferenceIdentities := @exercise_7

theorem exercise_8_a (A : Set α) (F : ι → Set α) : A ∪ (⋂ i, F i) = ⋂ i, A ∪ F i := Set.union_iInter A F
abbrev UnionDistributesOverIndexedIntersection := @exercise_8_a

theorem exercise_8_b (A : Set α) (F : ι → Set α) : A ∩ (⋃ i, F i) = ⋃ i, A ∩ F i := Set.inter_iUnion A F
abbrev IntersectionDistributesOverIndexedUnion := @exercise_8_b

theorem exercise_8_c (U : Set α) (F : ι → Set α) : U \ (⋃ i, F i) = U ∩ (⋂ i, U \ F i) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
  simp only [not_exists]
  constructor
  · intro h; exact ⟨h.1, fun i => ⟨h.1, h.2 i⟩⟩
  · intro h; exact ⟨h.1, fun i => (h.2 i).2⟩
abbrev RelativeComplementOfIndexedUnion := @exercise_8_c

theorem exercise_8_d (U : Set α) (F : ι → Set α) : U \ (U ∩ ⋂ i, F i) = ⋃ i, U \ F i := by
  rw [← Set.sdiff_iInter]
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff]
  tauto
abbrev RelativeComplementOfIndexedIntersection := @exercise_8_d

theorem exercise_8 (U A : Set α) (F : ι → Set α) :
    (A ∪ (⋂ i, F i) = ⋂ i, A ∪ F i) ∧ (A ∩ (⋃ i, F i) = ⋃ i, A ∩ F i) ∧
    (U \ (⋃ i, F i) = U ∩ (⋂ i, U \ F i)) ∧
    (U \ (U ∩ ⋂ i, F i) = ⋃ i, U \ F i) :=
  ⟨exercise_8_a A F, exercise_8_b A F, exercise_8_c U F, exercise_8_d U F⟩
abbrev IndexedSetIdentities := @exercise_8

theorem exercise_9_a (A B C : Set α) : A ∩ (B ∆ C) = (A ∩ B) ∆ (A ∩ C) := Set.inter_symmDiff_distrib_left A B C
abbrev IntersectionDistributesOverSymmetricDifference := @exercise_9_a

theorem exercise_9_b (A : Set α) : ∃ R : CommRing (Set A),
    R.add = (fun B C => B ∆ C) ∧ R.mul = (fun B C => B ∩ C) ∧
    R.one = Set.univ ∧ ∀ B, R.mul B B = B := by
  letI : BooleanRing (Set A) := BooleanAlgebra.toBooleanRing
  exact ⟨inferInstance, rfl, rfl, rfl, fun B => BooleanRing.mul_self B⟩
abbrev BooleanRingOfSubsets := @exercise_9_b

theorem exercise_9 (A : Set α) :
    (∀ B C D : Set A, B ∩ (C ∆ D) = (B ∩ C) ∆ (B ∩ D)) ∧
    (∃ R : CommRing (Set A), R.add = (fun B C => B ∆ C) ∧
      R.mul = (fun B C => B ∩ C) ∧ R.one = Set.univ ∧ ∀ B, R.mul B B = B) :=
  ⟨exercise_9_a, exercise_9_b A⟩
abbrev PowerSetBooleanRing := @exercise_9

theorem exercise_10 (A B C : Set α) (_hB : B ⊆ A) (_hC : C ⊆ A)
    (hB : (A \ B).Finite) (hC : (A \ C).Finite) : (A \ (B ∩ C)).Finite := by
  rw [Set.sdiff_inter]
  exact hB.union hC
abbrev IntersectionOfCofiniteSubsets := @exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section1_2
