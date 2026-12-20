import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-! §0.3.1. The book's non-strict inclusion is `⊆`, its proper inclusion `⊂`. -/

namespace Lebl.BasicAnalysis1.Chapter00

open Set

variable {α ι κ : Type*}

abbrev definition_0_3_1 (α : Type*) := Set α

abbrev CollectionOfElements := definition_0_3_1

theorem p008_l16 (A : Set α) : A = ∅ ↔ ∀ x, x ∉ A :=
  Set.eq_empty_iff_forall_notMem

abbrev EmptySetCriterion := @p008_l16

theorem p008_l20 (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  Set.ext_iff

abbrev SameMembers := @p008_l20

theorem p008_l22 :
    let S : Set ℕ := {0, 1, 2}
    0 ∈ S ∧ 1 ∈ S ∧ 2 ∈ S ∧ 7 ∉ S := by norm_num

abbrev ThreeElementMembership := p008_l22

abbrev p008_l32 (α : Type*) := (univ : Set α)

abbrev AmbientUniverse := p008_l32

theorem p008_l39 : ({0, 2} : Set ℕ) ⊆ {0, 1, 2} := by
  intro x hx
  simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
  tauto

abbrev TwoInsideThree := p008_l39

theorem definition_0_3_2 (A B : Set α) :
    (A ⊆ B ↔ ∀ x, x ∈ A → x ∈ B) ∧
    (A = B ↔ A ⊆ B ∧ B ⊆ A) ∧ (A ⊂ B ↔ A ⊆ B ∧ A ≠ B) :=
  ⟨iff_of_eq Set.subset_def, ⟨by rintro rfl; exact ⟨le_rfl, le_rfl⟩,
    fun h => Set.eq_of_subset_of_subset h.1 h.2⟩, Set.ssubset_iff_subset_ne⟩

abbrev InclusionEqualityProperInclusion := @definition_0_3_2

theorem p009_l18 : ({0, 2} : Set ℕ) ⊂ {0, 1, 2} :=
  (Set.ssubset_iff_of_subset p008_l39).mpr ⟨1, by simp, by norm_num⟩

abbrev ProperTwoInsideThree := p009_l18

abbrev p009_l20 (A : Set α) (P : α → Prop) := {x ∈ A | P x}

abbrev SelectByPredicate := @p009_l20

theorem p009_l26 : {x ∈ ({0, 1, 2} : Set ℕ) | x ≠ 2} = {0, 1} := by
  ext x
  change ((x ∈ ({0, 1, 2} : Set ℕ)) ∧ x ≠ 2) ↔ x ∈ ({0, 1} : Set ℕ)
  simp only [mem_insert_iff, mem_singleton_iff]
  omega

abbrev RemoveTwoBySelection := p009_l26

abbrev example_0_3_3_i := ℕ+
abbrev PositiveNaturals := example_0_3_3_i

abbrev example_0_3_3_ii := ℤ
abbrev AllIntegers := example_0_3_3_ii

theorem example_0_3_3_iii (q : ℚ) :
    ∃ m n : ℤ, n ≠ 0 ∧ (m : ℚ) / (n : ℚ) = q := by
  refine ⟨q.num, q.den, ?_, ?_⟩
  · exact_mod_cast q.den_ne_zero
  · simpa using Rat.num_div_den q

abbrev RationalPresentation := example_0_3_3_iii

abbrev example_0_3_3_iv := Set.range fun m : ℕ+ => 2 * m
abbrev EvenPositiveNaturals := example_0_3_3_iv

abbrev example_0_3_3_v := ℝ
abbrev RealLine := example_0_3_3_v

theorem example_0_3_3 :
    range (fun n : ℕ+ => ((n : ℕ) : ℝ)) ⊆ range (fun z : ℤ => (z : ℝ)) ∧
    range (fun z : ℤ => (z : ℝ)) ⊆ range (fun q : ℚ => (q : ℝ)) ∧
    range (fun q : ℚ => (q : ℝ)) ⊆ univ := by
  refine ⟨?_, ?_, subset_univ _⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨(n : ℕ), by simp⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨z, by simp⟩

abbrev NestedNumberSystems := example_0_3_3

theorem definition_0_3_4 (A B : Set α) (x : α) :
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ A \ B ↔ x ∈ A ∧ x ∉ B) ∧ (Bᶜ = univ \ B) ∧
    (Disjoint A B ↔ A ∩ B = ∅) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, by ext; simp, Set.disjoint_iff_inter_eq_empty⟩

abbrev BinarySetOperations := @definition_0_3_4

theorem exercise_0_3_1 (A B C : Set α) :
    A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  ext x
  simp only [mem_sdiff, mem_inter_iff, mem_union]
  tauto

abbrev DifferenceOfIntersection := @exercise_0_3_1

theorem theorem_0_3_5 (A B C : Set α) :
    (B ∪ C)ᶜ = Bᶜ ∩ Cᶜ ∧ (B ∩ C)ᶜ = Bᶜ ∪ Cᶜ ∧
    A \ (B ∪ C) = (A \ B) ∩ (A \ C) ∧ A \ (B ∩ C) = (A \ B) ∪ (A \ C) := by
  refine ⟨?_, ?_, ?_, exercise_0_3_1 A B C⟩ <;> ext x <;>
    simp only [mem_compl_iff, mem_sdiff, mem_inter_iff, mem_union] <;> tauto

abbrev BinaryDeMorgan := @theorem_0_3_5

theorem p011_l25 (A : Set α) (T : Set (Set α)) :
    (⋃₀ (∅ : Set (Set α))) = ∅ ∧ (⋂₀ (∅ : Set (Set α))) = univ ∧
    (⋃₀ insert A T) = A ∪ ⋃₀ T ∧ (⋂₀ insert A T) = A ∩ ⋂₀ T :=
  ⟨sUnion_empty, sInter_empty, sUnion_insert A T, sInter_insert A T⟩

abbrev FiniteFamilyRecursion := @p011_l25

theorem p011_l27 (A : ℕ+ → Set α) (x : α) :
    (x ∈ (⋃ n, A n) ↔ ∃ n, x ∈ A n) ∧ (x ∈ (⋂ n, A n) ↔ ∀ n, x ∈ A n) :=
  ⟨mem_iUnion, mem_iInter⟩

abbrev PositiveIndexedMembership := @p011_l27

theorem p011_l36 (A : ι → κ → Set α) (x : α) :
    (x ∈ (⋃ i, ⋃ j, A i j) ↔ ∃ i j, x ∈ A i j) ∧
    (x ∈ (⋂ i, ⋂ j, A i j) ↔ ∀ i j, x ∈ A i j) ∧
    (⋃ i, ⋃ j, A i j) = (⋃ j, ⋃ i, A i j) ∧ (⋂ i, ⋂ j, A i j) = (⋂ j, ⋂ i, A i j) :=
  ⟨mem_iUnion₂, mem_iInter₂, Set.iUnion_comm A, Set.iInter_comm A⟩

abbrev DoubleIndexExchange := @p011_l36

theorem p011_l55 :
    let F := fun n m : ℕ+ => {k : ℕ+ | (m : ℕ) * (k : ℕ) < (n : ℕ)}
    (∀ n, (⋂ m, F n m) = ∅) ∧ (⋃ n, ⋂ m, F n m) = ∅ ∧
    (∀ m, (⋃ n, F n m) = univ) ∧ (⋂ m, ⋃ n, F n m) = univ := by
  intro F
  have rows (n : ℕ+) : (⋂ m, F n m) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have h : (n : ℕ) * (k : ℕ) < (n : ℕ) := mem_iInter.mp hk n
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right _ k.2)) h
  have cols (m : ℕ+) : (⋃ n, F n m) = univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro k
    exact mem_iUnion.mpr ⟨⟨(m : ℕ) * (k : ℕ) + 1, Nat.succ_pos _⟩, Nat.lt_succ_self _⟩
  exact ⟨rows, by simp [rows], cols, by simp [cols]⟩

abbrev MixedOperationsDoNotCommute := p011_l55

theorem p012_l15 (I : Set ι) (A : ι → Set α) (x : α) :
    (x ∈ (⋃ i ∈ I, A i) ↔ ∃ i ∈ I, x ∈ A i) ∧
    (x ∈ (⋂ i ∈ I, A i) ↔ ∀ i ∈ I, x ∈ A i) := by simp

abbrev ArbitraryIndexedMembership := @p012_l15

end Lebl.BasicAnalysis1.Chapter00
