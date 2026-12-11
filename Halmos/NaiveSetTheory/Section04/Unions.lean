import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Finset.Dedup

/-! Unions and intersections, with the source's nonempty intersection convention. -/
namespace Halmos.NaiveSetTheory.Section04

universe u
variable {α : Type u}

theorem axiom_P020L008 (C : ZFSet.{u}) :
    ∃ U : ZFSet.{u}, ∀ A ∈ C, ∀ x ∈ A, x ∈ U :=
  ⟨ZFSet.sUnion C, fun _ hA _ hx => ZFSet.mem_sUnion_of_mem hx hA⟩
abbrev Unions := @axiom_P020L008

theorem theorem_P020L015 (C : Set (Set α)) :
    ∃ U : Set α, ∀ x, x ∈ U ↔ ∃ A ∈ C, x ∈ A :=
  ⟨⋃₀ C, fun _ => Set.mem_sUnion⟩
abbrev ExactUnionExists := @theorem_P020L015

abbrev prose_candidate_P020L024 := @Set.sUnion α
abbrev Union := @prose_candidate_P020L024

theorem theorem_P021L007 (C : Set (Set α)) {U V : Set α}
    (hU : ∀ x, x ∈ U ↔ ∃ A ∈ C, x ∈ A)
    (hV : ∀ x, x ∈ V ↔ ∃ A ∈ C, x ∈ A) : U = V :=
  Set.ext fun x => (hU x).trans (hV x).symm
abbrev UnionIsUnique := @theorem_P021L007

theorem theorem_P021L023 : ⋃₀ (∅ : Set (Set α)) = ∅ := Set.sUnion_empty
abbrev UnionOfEmpty := @theorem_P021L023

theorem theorem_P021L026 (A : Set α) : ⋃₀ {A} = A := Set.sUnion_singleton A
abbrev UnionOfSingleton := @theorem_P021L026

abbrev definition_P021L039 (A B : Set α) := A ∪ B
abbrev BinaryUnion := @definition_P021L039

theorem BinaryUnionBridge (A B : Set α) : ⋃₀ {A, B} = BinaryUnion A B :=
  Set.sUnion_pair A B

theorem prose_candidate_P021L040 (x : α) (A B : Set α) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := Set.mem_union x A B
abbrev BinaryUnionMembership := @prose_candidate_P021L040

theorem theorem_P021L045 (A : Set α) : A ∪ ∅ = A := Set.union_empty A
abbrev UnionEmpty := @theorem_P021L045

theorem theorem_P021L047 (A B : Set α) : A ∪ B = B ∪ A := Set.union_comm A B
abbrev UnionCommutative := @theorem_P021L047

theorem theorem_P021L048 (A B C : Set α) : (A ∪ B) ∪ C = A ∪ (B ∪ C) := Set.union_assoc A B C
abbrev UnionAssociative := @theorem_P021L048

theorem theorem_P021L049 (A : Set α) : A ∪ A = A := Set.union_self A
abbrev UnionIdempotent := @theorem_P021L049

theorem prose_candidate_P021L051 (A B : Set α) : A ⊆ B ↔ A ∪ B = B := Set.union_eq_right.symm
abbrev SubsetIffUnionEqualsRight := @prose_candidate_P021L051

theorem theorem_P022L010 (a b : α) : ({a} : Set α) ∪ {b} = {a, b} := by ext; simp [or_comm]
abbrev UnionSingletons := @theorem_P022L010

abbrev prose_candidate_P022L012 (a b c : α) : Set α := {a, b, c}
abbrev UnorderedTriple := @prose_candidate_P022L012

theorem TripleBridge (a b c : α) : UnorderedTriple a b c = ({a} ∪ {b}) ∪ {c} := by
  ext; simp [UnorderedTriple, prose_candidate_P022L012, or_comm, or_left_comm]

theorem theorem_P022L019 (x a b c : α) : x ∈ UnorderedTriple a b c ↔ x = a ∨ x = b ∨ x = c :=
  by simp [UnorderedTriple, prose_candidate_P022L012]
abbrev TripleMembership := @theorem_P022L019

abbrev definition_P022L023 [DecidableEq α] (l : List α) : Set α := ↑l.toFinset
abbrev FiniteUnorderedCollection := @definition_P022L023

theorem FiniteCollectionBridge [DecidableEq α] (l : List α) (x : α) :
    x ∈ FiniteUnorderedCollection l ↔ x ∈ l := List.mem_toFinset

abbrev definition_P022L024 (A B : Set α) := A ∩ B
abbrev BinaryIntersection := @definition_P022L024

theorem prose_candidate_P022L029 (A B : Set α) : {x ∈ B | x ∈ A} = A ∩ B := Set.inter_comm B A
abbrev IntersectionSpecificationSymmetric := @prose_candidate_P022L029

theorem prose_candidate_P022L032 (x : α) (A B : Set α) : x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl
abbrev BinaryIntersectionMembership := @prose_candidate_P022L032

theorem theorem_P022L038 (A : Set α) : A ∩ ∅ = ∅ := Set.inter_empty A
abbrev IntersectionEmpty := @theorem_P022L038

theorem theorem_P022L039 (A B : Set α) : A ∩ B = B ∩ A := Set.inter_comm A B
abbrev IntersectionCommutative := @theorem_P022L039

theorem theorem_P022L041 (A B C : Set α) : (A ∩ B) ∩ C = A ∩ (B ∩ C) := Set.inter_assoc A B C
abbrev IntersectionAssociative := @theorem_P022L041

theorem theorem_P022L043 (A : Set α) : A ∩ A = A := Set.inter_self A
abbrev IntersectionIdempotent := @theorem_P022L043

theorem prose_candidate_P022L044 (A B : Set α) : A ⊆ B ↔ A ∩ B = A := Set.inter_eq_left.symm
abbrev SubsetIffIntersectionEqualsLeft := @prose_candidate_P022L044

abbrev definition_P023L009 (A B : Set α) := _root_.Disjoint A B
abbrev Disjoint := @definition_P023L009

theorem DisjointBridge (A B : Set α) : Disjoint A B ↔ A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty

abbrev definition_P023L011 (C : Set (Set α)) := C.PairwiseDisjoint id
abbrev PairwiseDisjoint := @definition_P023L011

theorem theorem_P023L014 (A B C : Set α) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) :=
  Set.inter_union_distrib_left A B C
abbrev IntersectionDistributesOverUnion := @theorem_P023L014

theorem theorem_P023L015 (A B C : Set α) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  Set.union_inter_distrib_left A B C
abbrev UnionDistributesOverIntersection := @theorem_P023L015

theorem theorem_P023L028 (C : Set (Set α)) (A : Set α) (hA : A ∈ C) :
    ∃ I : Set α, I ⊆ A ∧ ∀ x, x ∈ I ↔ ∀ B ∈ C, x ∈ B :=
  ⟨⋂₀ C, Set.sInter_subset_of_mem hA, fun _ => Set.mem_sInter⟩
abbrev NonemptyIntersectionExists := @theorem_P023L028

theorem theorem_P023L037 (C : Set (Set α)) (A B : Set α) (hA : A ∈ C) (hB : B ∈ C) :
    {x ∈ A | ∀ D ∈ C, x ∈ D} = {x ∈ B | ∀ D ∈ C, x ∈ D} := by
  ext x
  exact ⟨fun h => ⟨h.2 B hB, h.2⟩, fun h => ⟨h.2 A hA, h.2⟩⟩
abbrev IntersectionIndependentOfChosenMember := @theorem_P023L037

abbrev prose_candidate_P023L040 (C : Set (Set α)) (_h : C.Nonempty) := ⋂₀ C
abbrev NonemptyIntersection := @prose_candidate_P023L040

theorem exercise_P024L016 (A B C : Set α) :
    (A ∩ B) ∪ C = A ∩ (B ∪ C) ↔ C ⊆ A := by
  constructor
  · intro h x hx
    have hm : x ∈ (A ∩ B) ∪ C := Or.inr hx
    rw [h] at hm
    exact hm.1
  · intro h
    ext x
    constructor
    · rintro (⟨ha, hb⟩ | hc)
      · exact ⟨ha, Or.inl hb⟩
      · exact ⟨h hc, Or.inr hc⟩
    · rintro ⟨ha, hb | hc⟩
      · exact Or.inl ⟨ha, hb⟩
      · exact Or.inr hc
abbrev UnionIntersectionExchangeIffSubset := @exercise_P024L016

end Halmos.NaiveSetTheory.Section04
