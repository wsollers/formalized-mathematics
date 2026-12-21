import Mathlib.Data.PNat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

namespace OSearcoid.MetricSpaces.AppendixB

open Set
variable {X : Type*} {n : ℕ+}

abbrev p275_l64 (n : ℕ+) (X : Type*) := Fin n.val → X
abbrev OrderedTuple := p275_l64

abbrev definition_b_9_1 {E : Fin n.val → Type*} (sets : ∀ i, Set (E i)) :=
  univ.pi sets
abbrev TupleProduct {n : ℕ+} {E : Fin n.val → Type*} := @definition_b_9_1 n E

abbrev p276_l12 (n : ℕ+) (S : Set X) : Set (OrderedTuple n X) :=
  univ.pi (fun _ => S)
abbrev CartesianPower := @p276_l12

def p276_l14 (X : Type*) : OrderedTuple 1 X ≃ X where
  toFun tuple := tuple 0
  invFun x _ := x
  left_inv tuple := funext fun i => congrArg tuple (Subsingleton.elim _ i)
  right_inv _ := rfl
abbrev OneCoordinateProduct := p276_l14

theorem p276_l15 {E : Fin n.val → Type*} (sets : ∀ i, Set (E i)) :
    TupleProduct sets = ∅ ↔ ∃ i, sets i = ∅ := univ_pi_eq_empty_iff
abbrev EmptyProductExactlyWhenSomeFactorIsEmpty := @p276_l15

abbrev example_b_9_2 (n : ℕ+) := OrderedTuple n ℝ
abbrev RealCoordinateSpace := example_b_9_2

def example_b_9_2_plane : (Fin 2 → ℝ) ≃ ℝ × ℝ := finTwoArrowEquiv ℝ
abbrev PlaneAsCoordinatePairs := example_b_9_2_plane

theorem p276_l27 (point : Fin 2 → ℝ) :
    example_b_9_2_plane point = (point 0, point 1) ∧
    (point 0, (0 : ℝ)) + (0, point 1) = example_b_9_2_plane point :=
  ⟨rfl, Prod.ext (add_zero _) (zero_add _)⟩
abbrev TwoAxisProjectionsRecoverThePoint := p276_l27

def example_b_9_2_space : (Fin 3 → ℝ) ≃ ℝ × ℝ × ℝ where
  toFun point := (point 0, point 1, point 2)
  invFun triple := ![triple.1, triple.2.1, triple.2.2]
  left_inv point := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl
abbrev ThreeSpaceAsTriples := example_b_9_2_space

variable (A B C : Set X) (family : Set (Set X))

theorem definition_b_10_1 (x : X) :
    (x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B) ∧ (x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B) ∧
    (x ∈ A \ B ↔ x ∈ A ∧ x ∉ B) := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
abbrev BinarySetOperations := @definition_b_10_1

theorem p277_l04 : A \ B = A ∩ Bᶜ := rfl
abbrev DifferenceAsIntersectionWithComplement := @p277_l04

theorem p277_l06 : A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A := ⟨union_comm A B, inter_comm A B⟩
abbrev UnionAndIntersectionCommute := @p277_l06

theorem p277_l08 : A \ B = B \ A ↔ A = B := by
  rw [Set.ext_iff, Set.ext_iff]
  simp only [mem_diff]
  exact ⟨fun agree x => by specialize agree x; tauto, fun agree x => by rw [agree x]⟩
abbrev DifferenceCommutesExactlyOnTheDiagonal := @p277_l08

theorem p277_l09 : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) ∧
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  constructor <;> ext <;> simp only [mem_inter_iff, mem_union] <;> tauto
abbrev TwoDistributiveLaws := @p277_l09

theorem p277_l11 : A \ (B ∩ C) = (A \ B) ∪ (A \ C) ∧
    A \ (B ∪ C) = (A \ B) ∩ (A \ C) := by
  constructor <;> ext <;> simp only [mem_diff, mem_inter_iff, mem_union] <;> tauto
abbrev DifferenceInterchangesIntersectionAndUnion := @p277_l11

theorem p277_l15 : (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧ (A ∩ B) ∩ C = A ∩ (B ∩ C) :=
  ⟨union_assoc A B C, inter_assoc A B C⟩
abbrev UnionAndIntersectionAssociate := @p277_l15

theorem p277_l19 : A \ (B \ C) = ((A \ B) \ C) ∪ (A ∩ C) := by
  ext; simp only [mem_diff, mem_inter_iff, mem_union]; tauto
abbrev DifferenceAssociatorFormula := @p277_l19

theorem p277_l20 : A \ (B \ C) = (A \ B) \ C ↔ A ∩ C = ∅ := by
  simp only [Set.ext_iff, mem_diff, mem_inter_iff, notMem_empty, iff_false]
  constructor <;> intro every x <;> specialize every x <;> tauto
abbrev ExactConditionForDifferenceToAssociate := @p277_l20

theorem p277_l19_counterexample : ∃ A B C : Set Unit, A \ (B \ C) ≠ (A \ B) \ C :=
  ⟨univ, ∅, univ, by simp⟩
abbrev DifferenceDoesNotAssociate := p277_l19_counterexample

theorem definition_b_10_2 : Disjoint A B ↔ A ∩ B = ∅ := disjoint_iff_inter_eq_empty
abbrev DisjointnessByEmptyIntersection := @definition_b_10_2

theorem definition_b_10_2_family : family.Pairwise Disjoint ↔
    ∀ U ∈ family, ∀ V ∈ family, U ≠ V → U ∩ V = ∅ :=
  ⟨fun pairwise _ hu _ hv different => disjoint_iff_inter_eq_empty.mp (pairwise hu hv different),
    fun separated U hu V hv different => disjoint_iff_inter_eq_empty.mpr
      (separated U hu V hv different)⟩
abbrev MutuallyDisjointFamily := @definition_b_10_2_family

theorem p277_l27 (_inhabited : family.Nonempty) (x : X) :
    (x ∈ ⋃₀ family ↔ ∃ U ∈ family, x ∈ U) ∧
    (x ∈ ⋂₀ family ↔ ∀ U ∈ family, x ∈ U) := ⟨mem_sUnion, mem_sInter⟩
abbrev MembershipInFamilyOperations := @p277_l27

theorem p277_l38 : ⋃₀ {A, B} = A ∪ B ∧ ⋂₀ {A, B} = A ∩ B :=
  ⟨sUnion_pair _ _, sInter_pair _ _⟩
abbrev TwoMemberFamilyOperations := @p277_l38

theorem p277_l43 (sets : Fin n.val → Set X) : ⋃₀ range sets = ⋃ i, sets i :=
  sUnion_range sets
abbrev UnionOfTupleAsIndexedUnion := @p277_l43

theorem p277_l46 : ⋃₀ {A} = A ∧ ⋂₀ {A} = A := ⟨sUnion_singleton _, sInter_singleton _⟩
abbrev SingletonFamilyOperations := @p277_l46

theorem p277_l48 : ⋃₀ (∅ : Set (Set X)) = ∅ := sUnion_empty
abbrev EmptyFamilyUnion := @p277_l48

def definition_b_11_1 : Prop := A ⊆ ⋃₀ family
abbrev Covers {X : Type*} := @definition_b_11_1 X

def definition_b_11_1_subcover (smaller : Set (Set X)) : Prop :=
  Covers A family ∧ smaller ⊆ family ∧ Covers A smaller
abbrev Subcover := @definition_b_11_1_subcover

theorem p278_l13 : (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ ∧ (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ := by
  constructor <;> ext <;> simp only [mem_compl_iff, mem_inter_iff, mem_union] <;> tauto
abbrev BinaryDeMorganLaws := @p278_l13

theorem theorem_b_11_2 (inhabited : family.Nonempty) :
    A \ ⋂₀ family = ⋃₀ ((fun U => A \ U) '' family) ∧
    A \ ⋃₀ family = ⋂₀ ((fun U => A \ U) '' family) := by
  obtain ⟨first, belongs⟩ := inhabited
  constructor
  · ext x
    simp only [mem_diff, mem_sInter, sUnion_image, mem_iUnion]
    constructor
    · rintro ⟨inside, missing⟩
      push Not at missing
      obtain ⟨U, inFamily, absent⟩ := missing
      exact ⟨U, inFamily, inside, absent⟩
    · rintro ⟨U, inFamily, inside, absent⟩
      exact ⟨inside, fun all => absent (all U inFamily)⟩
  · ext x
    simp only [mem_diff, mem_sUnion, sInter_image, mem_iInter]
    exact ⟨fun outside U member => ⟨outside.1, fun inside => outside.2 ⟨U, member, inside⟩⟩,
      fun all => ⟨(all first belongs).1, fun ⟨U, member, inside⟩ => (all U member).2 inside⟩⟩
abbrev RelativeDeMorganForNonemptyFamilies := @theorem_b_11_2

end OSearcoid.MetricSpaces.AppendixB
