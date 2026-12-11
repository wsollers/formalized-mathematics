import Mathlib.Data.Set.Card
import Mathlib.Data.PNat.Defs
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

/-! # Section 1.1: Inclusion

The reviewed definitions, claims, examples and exercises use Mathlib sets.
The mixed-depth empty-set example uses Mathlib's `ZFSet` as its ambient type.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_1
universe u
variable {α : Type u}

abbrev membership := @Set.Mem
abbrev Membership := @membership
abbrev definition_P015L016_EnumeratedSet (s : Finset α) : Set α := s
abbrev EnumeratedSet := @definition_P015L016_EnumeratedSet
abbrev definition_P015L024_PositiveIntegers := PNat
abbrev PositiveIntegers := definition_P015L024_PositiveIntegers
abbrev definition_P016L004_SetByMembershipCriterion := @setOf
abbrev SetByMembershipCriterion := @definition_P016L004_SetByMembershipCriterion
abbrev emptySet (α : Type u) : Set α := ∅
abbrev EmptySet := @emptySet
abbrev disjointSets (A B : Set α) := Disjoint A B
abbrev DisjointSets := @disjointSets
abbrev singleton (a : α) : Set α := {a}
abbrev Singleton := @singleton
abbrev inclusion := @Set.Subset
abbrev SetInclusion := @inclusion
abbrev properInclusion (A B : Set α) := A ⊂ B
abbrev ProperSetInclusion := @properInclusion
abbrev powerSet := @Set.powerset
abbrev PowerSet := @powerSet
abbrev reverseInclusion (A B : Set α) := B ⊆ A
abbrev ReverseInclusion := @reverseInclusion

theorem setExtensionality (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  Set.ext_iff
abbrev SetExtensionality := @setExtensionality

theorem inclusionAntisymmetry {A B : Set α} (hAB : A ⊆ B) (hBA : B ⊆ A) : A = B :=
  Set.Subset.antisymm hAB hBA
abbrev InclusionAntisymmetry := @inclusionAntisymmetry

theorem inclusionTransitivity {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) : A ⊆ C :=
  Set.Subset.trans hAB hBC
abbrev InclusionTransitivity := @inclusionTransitivity

theorem emptySetIsSubset (A : Set α) : ∅ ⊆ A := Set.empty_subset A
abbrev EmptySetIsSubset := @emptySetIsSubset

theorem inclusionReflexivity (A : Set α) : A ⊆ A := Set.Subset.refl A
abbrev InclusionReflexivity := @inclusionReflexivity

theorem example_P015L018_FiveElementEnumeration : ({1, 2, 3, 4, 5} : Set ℤ).ncard = 5 := by
  norm_num [Set.ncard_insert_of_notMem, Set.ncard_singleton]
abbrev FiveElementEnumeration := example_P015L018_FiveElementEnumeration

theorem example_P016L005_QuadraticMembershipExample :
    {x : ℤ | 1 ≤ x ∧ x ≤ 9 ∧ x ^ 2 - 5 * x = 14} = {7} := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlo, hhi, h⟩
    interval_cases x <;> norm_num at h
    rfl
  · rintro rfl
    norm_num
abbrev QuadraticMembershipExample := example_P016L005_QuadraticMembershipExample

theorem example_P016L027_NestedEmptySingletonSizes :
    (∅ : Set ℕ).ncard = 0 ∧ ({∅} : Set (Set ℕ)).ncard = 1 ∧
      ({{∅}} : Set (Set (Set ℕ))).ncard = 1 := by simp
abbrev NestedEmptySingletonSizes := example_P016L027_NestedEmptySingletonSizes

theorem exercise_1 (A : Set α) (h : ∀ B : Set α, A ⊆ B) : A = ∅ :=
  Set.subset_empty_iff.mp (h ∅)
abbrev SubsetOfEverySetIsEmpty := @exercise_1

theorem exercise_2 {A B C : Set α} (hAB : A ⊆ B) (hBC : B ⊆ C) (hCA : C ⊆ A) :
    A = B ∧ B = C :=
  ⟨hAB.antisymm (hBC.trans hCA), hBC.antisymm (hCA.trans hAB)⟩
abbrev CyclicInclusionGivesEquality := @exercise_2

theorem exercise_3 :
    (∅ : Set ZFSet.{0}).ncard = 0 ∧ ({∅} : Set ZFSet.{0}).ncard = 1 ∧
    ({{∅}} : Set ZFSet.{0}).ncard = 1 ∧ ({∅, {∅}} : Set ZFSet.{0}).ncard = 2 ∧
    ({∅, ∅} : Set ZFSet.{0}).ncard = 1 := by
  have hne : (∅ : ZFSet.{0}) ≠ {∅} := by
    intro h
    have hm : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm
    exact ZFSet.notMem_empty _ hm
  simp [Set.ncard_insert_of_notMem, hne]
abbrev NestedEmptySetEnumerationSizes := exercise_3

theorem exercise_4 :
    let A : Fin 4 → Set ℤ := ![{2, 4, 6}, {2, 4, 6, 8}, ∅,
      {x | 1 ≤ x ∧ x ≤ 9 ∧ Even x}]
    ∀ i j, A i ⊆ A j ↔ i = 2 ∨ j = 1 ∨ j = 3 ∨ i = j := by
  have he : {x : ℤ | 1 ≤ x ∧ x ≤ 9 ∧ Even x} = {2, 4, 6, 8} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Int.even_iff]
    omega
  dsimp only
  rw [he]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Set.insert_subset_iff, Set.singleton_subset_iff, Fin.ext_iff]
  all_goals exact (Set.insert_nonempty _ _).ne_empty
abbrev EvenIntegerInclusionTable := exercise_4

theorem exercise_5 :
    let A : Fin 4 → Set ℤ := ![{x | 1 ≤ x ∧ x ≤ 9 ∧ x ^ 2 - 5 * x = 14},
      {2, 7}, {-2, 7}, {7}]
    ∀ i j, A i ⊆ A j ↔ i = 0 ∨ i = 3 ∨ i = j := by
  dsimp only
  rw [example_P016L005_QuadraticMembershipExample]
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Set.insert_subset_iff, Set.singleton_subset_iff, Fin.ext_iff]
abbrev QuadraticIntegerInclusionTable := exercise_5

theorem exercise_6 :
    𝒫 ({1, 2} : Set ℕ) = {∅, {1}, {2}, {1, 2}} ∧
      (𝒫 ({1, 2} : Set ℕ)).ncard = 4 := by
  constructor
  · simp only [Set.powerset_insert, Set.powerset_singleton, Set.image_pair, insert_empty_eq]
    ext s
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · norm_num [Set.ncard_powerset, Set.ncard_insert_of_notMem]
abbrev TwoElementPowerSet := exercise_6

theorem exercise_7 :
    𝒫 ({1, 2, 3} : Set ℕ) = {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} ∧
      (𝒫 ({1, 2, 3} : Set ℕ)).ncard = 8 := by
  constructor
  · simp only [Set.powerset_insert, Set.powerset_singleton, Set.image_union,
      Set.image_pair, insert_empty_eq]
    ext s
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · norm_num [Set.ncard_powerset, Set.ncard_insert_of_notMem]
abbrev ThreeElementPowerSet := exercise_7

theorem exercise_8 (A : Set α) (hA : A.Finite) : (𝒫 A).ncard = 2 ^ A.ncard :=
  Set.ncard_powerset A hA
abbrev FinitePowerSetCardinality := @exercise_8

end Kaplansky.SetTheoryAndMetricSpaces.Section1_1
