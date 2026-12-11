import Mathlib.Data.Setoid.Partition

/-! Equivalence relations on a carrier and their partitions. For a source set X,
take the carrier type to be the subtype X. -/
namespace Halmos.NaiveSetTheory.Section07

universe u
variable {α : Type u}

abbrev definition_P036L007 := Setoid α
abbrev EquivalenceRelation := @definition_P036L007

theorem EquivalenceRelationBridge (r : α → α → Prop) :
    Equivalence r ↔ ∃ s : Setoid α, s.r = r := by
  constructor
  · intro h; exact ⟨⟨r, h⟩, rfl⟩
  · rintro ⟨s, rfl⟩; exact s.iseqv

theorem theorem_P036L008 : Equivalence (⊥ : Setoid α).r ∧ ∀ r : Setoid α, ⊥ ≤ r :=
  ⟨(⊥ : Setoid α).iseqv, fun _ => bot_le⟩
abbrev EqualityIsLeastEquivalence := @theorem_P036L008

theorem theorem_P036L009 : Equivalence (⊤ : Setoid α).r ∧ ∀ r : Setoid α, r ≤ ⊤ :=
  ⟨(⊤ : Setoid α).iseqv, fun _ => le_top⟩
abbrev ProductIsGreatestEquivalence := @theorem_P036L009

abbrev prose_candidate_P036L011 := @Setoid.IsPartition α
abbrev Partition := @prose_candidate_P036L011

theorem PartitionBridge (C : Set (Set α)) : Setoid.IsPartition C ↔
    (∀ B ∈ C, B.Nonempty) ∧ C.PairwiseDisjoint id ∧ ⋃₀ C = Set.univ := by
  constructor
  · intro h
    exact ⟨fun _ hB => Setoid.nonempty_of_mem_partition h hB, h.pairwiseDisjoint, h.sUnion_eq_univ⟩
  · rintro ⟨hne, hd, hu⟩
    exact ⟨fun h => (hne ∅ h).ne_empty rfl, Setoid.eqv_classes_of_disjoint_union hu hd⟩

abbrev definition_P036L013 (r : Setoid α) (x : α) : Set α := {y | r y x}
abbrev EquivalenceClass := @definition_P036L013

theorem EquivalenceClassBridge (r : Setoid α) (x y : α) : y ∈ EquivalenceClass r x ↔ r x y :=
  r.comm'

theorem theorem_P036L016 (x : α) : EquivalenceClass (⊥ : Setoid α) x = {x} := rfl
abbrev EqualityClassesAreSingletons := @theorem_P036L016

theorem theorem_P036L017 :
    (∀ x : α, EquivalenceClass (⊤ : Setoid α) x = Set.univ) ∧
    (Nonempty α → (⊤ : Setoid α).classes = {Set.univ}) ∧
    (IsEmpty α → (⊤ : Setoid α).classes = ∅) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rintro ⟨x⟩
    ext B
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro h
      exact ⟨x, Set.mem_singleton_iff.mp h⟩
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro B ⟨x, _⟩
    exact h.false x
abbrev FullRelationClass := @theorem_P036L017

abbrev prose_candidate_P036L019 := @Setoid.classes α
abbrev QuotientSet := @prose_candidate_P036L019

theorem exercise_P036L021 (r : Setoid α) :
    r.classes = {B ∈ 𝒫 (Set.univ : Set α) | ∃ x, B = EquivalenceClass r x} := by
  ext B
  simp [Setoid.classes, EquivalenceClass, definition_P036L013]
abbrev QuotientSetExists := @exercise_P036L021

abbrev prose_candidate_P036L024 (C : Set (Set α)) (h : Setoid.IsPartition C) := Setoid.mkClasses C h.2
abbrev PartitionInducedRelation := @prose_candidate_P036L024

theorem PartitionInducedRelationBridge (C : Set (Set α)) (h : Setoid.IsPartition C) (x y : α) :
    PartitionInducedRelation C h x y ↔ ∃ B ∈ C, x ∈ B ∧ y ∈ B := by
  rw [Setoid.rel_iff_exists_classes, Setoid.classes_mkClasses C h]

theorem theorem_P036L033 (r : Setoid α) : Setoid.IsPartition r.classes := Setoid.isPartition_classes r
abbrev ClassesPartitionCarrier := @theorem_P036L033

theorem theorem_P036L033O02 (r : Setoid α) :
    PartitionInducedRelation r.classes (Setoid.isPartition_classes r) = r := Setoid.mkClasses_classes r
abbrev ClassPartitionInducesOriginalRelation := @theorem_P036L033O02

theorem theorem_P036L034 (C : Set (Set α)) (h : Setoid.IsPartition C) :
    Equivalence (PartitionInducedRelation C h).r := (PartitionInducedRelation C h).iseqv
abbrev PartitionInducesEquivalence := @theorem_P036L034

theorem theorem_P036L034O02 (C : Set (Set α)) (h : Setoid.IsPartition C) :
    (PartitionInducedRelation C h).classes = C := Setoid.classes_mkClasses C h
abbrev InducedClassesRecoverPartition := @theorem_P036L034O02

theorem theorem_P036L037 (r : Setoid α) (x : α) : x ∈ EquivalenceClass r x := r.refl' x
abbrev MemberBelongsToItsClass := @theorem_P036L037

theorem prose_candidate_P036L039 (r : Setoid α) (A B : Set α) (hA : A ∈ r.classes) (hB : B ∈ r.classes) :
    ((A ∩ B).Nonempty → A = B) ∧ (A ≠ B → Disjoint A B) := by
  constructor
  · rintro ⟨x, hx, hy⟩; exact Setoid.eq_of_mem_classes hA hx hB hy
  · exact (Setoid.isPartition_classes r).pairwiseDisjoint hA hB
abbrev IntersectingClassesAreEqual := @prose_candidate_P036L039

theorem theorem_P037L014 (C : Set (Set α)) (h : Setoid.IsPartition C) (x : α) :
    ∃! B, B ∈ C ∧ x ∈ B ∧ EquivalenceClass (PartitionInducedRelation C h) x = B := by
  refine ⟨EquivalenceClass (PartitionInducedRelation C h) x,
    ⟨Setoid.eqv_class_mem h.2, (PartitionInducedRelation C h).refl' x, rfl⟩, ?_⟩
  intro B hB
  exact hB.2.2.symm
abbrev InducedClassIsPartitionBlock := @theorem_P037L014

end Halmos.NaiveSetTheory.Section07
