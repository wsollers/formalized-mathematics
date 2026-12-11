import Halmos.NaiveSetTheory.Section05.Complements
import Mathlib.Data.Set.Card

/-! Power sets and complements of collections. -/
namespace Halmos.NaiveSetTheory.Section05

universe u
variable {α : Type u}

theorem axiom_P027L030 (E : ZFSet.{u}) : ∃ P : ZFSet.{u}, ∀ A, A ⊆ E → A ∈ P :=
  ⟨ZFSet.powerset E, fun _ h => ZFSet.mem_powerset.mpr h⟩
abbrev Powers := @axiom_P027L030

theorem theorem_P027L034 (E : Set α) : ∃ P : Set (Set α), ∀ A, A ∈ P ↔ A ⊆ E :=
  ⟨𝒫 E, fun _ => Iff.rfl⟩
abbrev ExactPowerSetExists := @theorem_P027L034

abbrev prose_candidate_P027L042 := @Set.powerset α
abbrev PowerSet := @prose_candidate_P027L042

theorem theorem_P027L042O02 (E : Set α) {P Q : Set (Set α)}
    (hP : ∀ A, A ∈ P ↔ A ⊆ E) (hQ : ∀ A, A ∈ Q ↔ A ⊆ E) : P = Q :=
  Set.ext fun A => (hP A).trans (hQ A).symm
abbrev PowerSetUnique := @theorem_P027L042O02

theorem theorem_P027L045 : 𝒫 (∅ : Set α) = {∅} := Set.powerset_empty
abbrev PowerSetEmpty := @theorem_P027L045

theorem theorem_P028L009 (a : α) : 𝒫 ({a} : Set α) = {∅, {a}} := Set.powerset_singleton a
abbrev PowerSetSingleton := @theorem_P028L009

theorem theorem_P028L011 (a b : α) : 𝒫 ({a, b} : Set α) = {∅, {a}, {b}, {a, b}} := by
  rw [Set.powerset_insert, Set.powerset_singleton]
  ext A
  simp [or_left_comm, or_assoc, eq_comm]
abbrev PowerSetPair := @theorem_P028L011

theorem theorem_P028L012 (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (𝒫 ({a, b, c} : Set α)).ncard = 8 := by
  rw [Set.ncard_powerset _ (((Set.finite_singleton c).insert b).insert a),
    Set.ncard_insert_of_notMem (by simp [hab, hac]) ((Set.finite_singleton c).insert b),
    Set.ncard_pair hbc]
  rfl
abbrev PowerSetTripleCardinality := @theorem_P028L012

theorem exercise_P028L014 (A : Set α) (h : A.Finite) : (𝒫 A).ncard = 2 ^ A.ncard :=
  Set.ncard_powerset A h
abbrev FinitePowerSetCardinality := @exercise_P028L014

abbrev definition_P028L019 (E : Set α) (C : Set (Set α)) := (fun A => E \ A) '' C
abbrev ComplementCollection := @definition_P028L019

theorem ComplementCollectionBridge (E : Set α) (C : Set (Set α))
    (hC : ∀ B ∈ C, B ⊆ E) (A : Set α) :
    A ∈ ComplementCollection E C ↔ A ⊆ E ∧ E \ A ∈ C := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨Set.sdiff_subset, ?_⟩
    change E \ (E \ B) ∈ C
    rw [sdiff_sdiff_eq_self (hC B hB)]
    exact hB
  · rintro ⟨hA, h⟩
    exact ⟨E \ A, h, sdiff_sdiff_eq_self hA⟩

theorem prose_candidate_P028L025 (E : Set α) (C : Set (Set α)) (A : Set α) :
    A ∈ ComplementCollection E C ↔ ∃ B ∈ C, ∀ x, x ∈ A ↔ x ∈ E ∧ x ∉ B := by
  constructor
  · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB, fun _ => Iff.rfl⟩
  · rintro ⟨B, hB, h⟩; exact ⟨B, hB, (Set.ext h).symm⟩
abbrev ComplementCollectionFormula := @prose_candidate_P028L025

abbrev prose_candidate_P028L030 (E : Set α) (C : Set (Set α)) :=
  (⋃₀ ComplementCollection E C, BoundedIntersection E (ComplementCollection E C))
abbrev ComplementFamilyUnionAndIntersection := @prose_candidate_P028L030

theorem theorem_P028L039 (E : Set α) (C : Set (Set α)) :
    E \ ⋃₀ C = BoundedIntersection E (ComplementCollection E C) := by
  ext x
  constructor
  · rintro ⟨he, hn⟩
    refine ⟨he, Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨he, fun hx => hn (Set.mem_sUnion.mpr ⟨A, hA, hx⟩)⟩
  · rintro ⟨he, h⟩
    refine ⟨he, ?_⟩
    rintro ⟨A, hA, hx⟩
    exact (Set.mem_sInter.mp h (E \ A) ⟨A, hA, rfl⟩).2 hx
abbrev ComplementGeneralUnion := @theorem_P028L039

theorem theorem_P028L041 (E : Set α) (C : Set (Set α)) :
    E \ BoundedIntersection E C = ⋃₀ ComplementCollection E C := by
  ext x
  constructor
  · rintro ⟨he, hn⟩
    have hn' : ¬ ∀ A ∈ C, x ∈ A := fun h => hn ⟨he, Set.mem_sInter.mpr h⟩
    push Not at hn'
    obtain ⟨A, hA, hx⟩ := hn'
    exact Set.mem_sUnion.mpr ⟨E \ A, ⟨A, hA, rfl⟩, he, hx⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, he, hx⟩
    exact ⟨he, fun h => hx (Set.mem_sInter.mp h.2 A hA)⟩
abbrev ComplementGeneralIntersection := @theorem_P028L041

theorem prose_candidate_P028L044 (E F : Set α) : 𝒫 E ∩ 𝒫 F = 𝒫 (E ∩ F) :=
  (Set.powerset_inter E F).symm
abbrev PowerSetIntersection := @prose_candidate_P028L044

theorem exercise_P028L044O02 (E F : Set α) : 𝒫 E ∪ 𝒫 F ⊆ 𝒫 (E ∪ F) := by
  rintro A (h | h)
  · exact h.trans Set.subset_union_left
  · exact h.trans Set.subset_union_right
abbrev PowerSetUnionInclusion := @exercise_P028L044O02

theorem exercise_P028L047 (E : Set α) (C : Set (Set α)) :
    BoundedIntersection (𝒫 E) (Set.powerset '' C) = 𝒫 (BoundedIntersection E C) := by
  ext A
  constructor
  · rintro ⟨he, hc⟩ x hx
    refine ⟨he hx, Set.mem_sInter.mpr ?_⟩
    intro B hB
    exact (Set.mem_sInter.mp hc (𝒫 B) ⟨B, hB, rfl⟩) hx
  · intro h
    refine ⟨fun x hx => (h hx).1, Set.mem_sInter.mpr ?_⟩
    rintro _ ⟨B, hB, rfl⟩ x hx
    exact Set.mem_sInter.mp (h hx).2 B hB
abbrev PowerSetGeneralIntersection := @exercise_P028L047

theorem exercise_P028L052 (C : Set (Set α)) : ⋃₀ (Set.powerset '' C) ⊆ 𝒫 (⋃₀ C) := by
  rintro A ⟨_, ⟨B, hB, rfl⟩, h⟩ x hx
  exact Set.mem_sUnion.mpr ⟨B, hB, h hx⟩
abbrev PowerSetGeneralUnionInclusion := @exercise_P028L052

theorem theorem_P029L008 (E : Set α) : ⋂₀ (𝒫 E) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => Set.mem_sInter.mp h ∅ (Set.empty_subset E)
abbrev IntersectionOfPowerSet := @theorem_P029L008

theorem theorem_P029L011 {E F : Set α} (h : E ⊆ F) : 𝒫 E ⊆ 𝒫 F := Set.powerset_mono.mpr h
abbrev PowerSetMonotone := @theorem_P029L011

theorem exercise_P029L014 (E : Set α) : ⋃₀ (𝒫 E) = E := by
  ext x
  exact ⟨fun ⟨_, hA, hx⟩ => hA hx, fun hx => ⟨E, Set.Subset.refl E, hx⟩⟩
abbrev UnionOfPowerSet := @exercise_P029L014

theorem exercise_P029L015 (C : Set (Set α)) :
    C ⊆ 𝒫 (⋃₀ C) ∧ (∅ : Set (Set α)) ⊂ 𝒫 (⋃₀ (∅ : Set (Set α))) := by
  constructor
  · intro A hA x hx; exact ⟨A, hA, hx⟩
  · simp
abbrev SubsetPowerSetOfUnion := @exercise_P029L015

end Halmos.NaiveSetTheory.Section05
