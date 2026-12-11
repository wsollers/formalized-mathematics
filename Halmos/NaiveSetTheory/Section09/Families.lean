import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Prod

/-! Indexed unions and intersections. -/
namespace Halmos.NaiveSetTheory.Section09

universe u v w
variable {α : Type u} {ι : Type v} {κ : Type w}

abbrev definition_P042L005 := ι → α
abbrev IndexedFamily := @definition_P042L005

abbrev definition_P042L015 := ι → Set α
abbrev FamilyOfSubsets := @definition_P042L015

abbrev definition_P042L017 (A : ι → Set α) := ⋃ i, A i
abbrev FamilyUnion := @definition_P042L017

theorem FamilyUnionBridge (A : ι → Set α) : FamilyUnion A = ⋃₀ Set.range A := (Set.sUnion_range A).symm

theorem prose_candidate_P042L026 (A : ι → Set α) (x : α) : x ∈ FamilyUnion A ↔ ∃ i, x ∈ A i := Set.mem_iUnion
abbrev FamilyUnionMembership := @prose_candidate_P042L026

theorem theorem_P042L027 (A : Bool → Set α) : (⋃ i, A i) = A false ∪ A true := by
  ext x
  simp
abbrev TwoIndexedUnion := @theorem_P042L027

theorem theorem_P042L029 (C : Set α) : Set.range (Subtype.val : C → α) = C := Subtype.range_coe
abbrev CollectionIsFamilyRange := @theorem_P042L029

theorem theorem_P043L011 (I : κ → Set ι) (A : ι → Set α) :
    (⋃ i ∈ ⋃ j, I j, A i) = ⋃ j, ⋃ i ∈ I j, A i := by
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨i, ⟨j, hij⟩, hx⟩ => ⟨j, i, hij, hx⟩,
    fun ⟨j, i, hij, hx⟩ => ⟨i, ⟨j, hij⟩, hx⟩⟩
abbrev FamilyUnionAssociative := @theorem_P043L011

theorem exercise_P043L015 (e : ι ≃ κ) (A : κ → Set α) : (⋃ i, A (e i)) = ⋃ j, A j :=
  e.surjective.iUnion_comp A
abbrev FamilyUnionReindexing := @exercise_P043L015

theorem theorem_P043L017 [IsEmpty ι] (A : ι → Set α) : (⋃ i, A i) = ∅ := by simp
abbrev EmptyFamilyUnion := @theorem_P043L017

abbrev definition_P043L019 [Nonempty ι] (A : ι → Set α) := ⋂ i, A i
abbrev FamilyIntersection := @definition_P043L019

theorem FamilyIntersectionBridge [Nonempty ι] (A : ι → Set α) :
    FamilyIntersection A = ⋂₀ Set.range A := (Set.sInter_range A).symm

abbrev definition_P043L025 (_A : ι → α) := Nonempty ι
abbrev NonemptyFamily := @definition_P043L025

theorem prose_candidate_P043L026 [Nonempty ι] (A : ι → Set α) (x : α) :
    x ∈ FamilyIntersection A ↔ ∀ i, x ∈ A i := Set.mem_iInter
abbrev FamilyIntersectionMembership := @prose_candidate_P043L026

theorem theorem_P043L030 [Nonempty ι] (e : ι ≃ κ) (A : κ → Set α) :
    (⋂ i, A (e i)) = ⋂ j, A j := e.surjective.iInter_comp A
abbrev FamilyIntersectionReindexing := @theorem_P043L030

theorem theorem_P043L030O02 [Nonempty κ] (I : κ → Set ι) (_hne : ∀ j, (I j).Nonempty)
    (A : ι → Set α) : (⋂ i ∈ ⋃ j, I j, A i) = ⋂ j, ⋂ i ∈ I j, A i := by
  ext x
  simp only [Set.mem_iInter, Set.mem_iUnion]
  exact ⟨fun h j i hi => h i ⟨j, hi⟩, fun h i ⟨j, hi⟩ => h j i hi⟩
abbrev FamilyIntersectionAssociative := @theorem_P043L030O02

theorem theorem_P043L036 (B : Set α) (A : ι → Set α) : B ∩ (⋃ i, A i) = ⋃ i, B ∩ A i :=
  Set.inter_iUnion B A
abbrev IntersectionDistributesOverFamilyUnion := @theorem_P043L036

theorem theorem_P043L038 [Nonempty ι] (B : Set α) (A : ι → Set α) :
    B ∪ (⋂ i, A i) = ⋂ i, B ∪ A i := Set.union_iInter B A
abbrev UnionDistributesOverFamilyIntersection := @theorem_P043L038

theorem exercise_P043L043 (A : ι → Set α) (B : κ → Set α) :
    (⋃ i, A i) ∩ (⋃ j, B j) = ⋃ p : ι × κ, A p.1 ∩ B p.2 := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(i, j), hi, hj⟩,
    fun ⟨⟨i, j⟩, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
abbrev IntersectionOfFamilyUnions := @exercise_P043L043

theorem exercise_P043L044 [Nonempty ι] [Nonempty κ] (A : ι → Set α) (B : κ → Set α) :
    (⋂ i, A i) ∪ (⋂ j, B j) = ⋂ p : ι × κ, A p.1 ∪ B p.2 := by
  classical
  ext x
  simp only [Set.mem_union, Set.mem_iInter]
  constructor
  · rintro (h | h) p
    · exact Or.inl (h p.1)
    · exact Or.inr (h p.2)
  · intro h
    by_cases ha : ∀ i, x ∈ A i
    · exact Or.inl ha
    · push Not at ha
      obtain ⟨i, hi⟩ := ha
      exact Or.inr fun j => (h (i, j)).resolve_left hi
abbrev UnionOfFamilyIntersections := @exercise_P043L044

abbrev notation_P044L007 := ι × κ
abbrev DoubleIndexNotation := @notation_P044L007

end Halmos.NaiveSetTheory.Section09
