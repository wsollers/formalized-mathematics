import Tao.Analysis1.Chapter03.Fundamentals

/-! §3.1. Separation and Boolean operations relative to a set X. -/

namespace Tao.Analysis1.Chapter03

variable {α : Type*} (A B C X : Set α)

theorem axiom_3_5 (P : α → Prop) :
    ∃ B : Set α, ∀ x, x ∈ B ↔ x ∈ A ∧ P x :=
  ⟨{x ∈ A | P x}, fun _ => Iff.rfl⟩

abbrev Specification := @axiom_3_5

theorem p057_l37 (P : α → Prop) :
    {x ∈ A | P x} ⊆ A ∧ {x ∈ A | True} = A ∧ {x ∈ A | False} = ∅ ∧
    (A = B → {x ∈ A | P x} = {x ∈ B | P x}) := by
  exact ⟨fun _ h => h.1, by ext; simp, by ext; simp, by rintro rfl; rfl⟩

abbrev BoundsAndSubstitutionForSeparation := @p057_l37

theorem example_3_1_22 :
    let S : Set ℕ := {1,2,3,4,5}
    {n ∈ S | n < 4} = {1,2,3} ∧ {n ∈ S | n < 7} = S ∧ {n ∈ S | n < 1} = ∅ := by
  dsimp
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> simp <;> omega

abbrev ThreeCuts := example_3_1_22

theorem definition_3_1_23 : A ∩ B = {x ∈ A | x ∈ B} ∧
    ∀ x, x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := ⟨rfl, fun _ => Iff.rfl⟩

abbrev IntersectionBySeparation := @definition_3_1_23

theorem remark_3_1_24 (h : A = C) (k : B = X) :
    A ∩ B = C ∩ X ∧ A \ B = C \ X := by rw [h, k]; simp

abbrev SubstituteInDerivedOperations := @remark_3_1_24

theorem example_3_1_25 : ({1,2,4} : Set ℕ) ∩ {2,3,4} = {2,4} ∧
    ({1,2} : Set ℕ) ∩ {3,4} = ∅ ∧ ({2,3} : Set ℕ) ∪ ∅ = {2,3} ∧
    ({2,3} : Set ℕ) ∩ ∅ = ∅ := by
  refine ⟨?_, ?_, Set.union_empty _, Set.inter_empty _⟩ <;> ext x <;> simp <;> omega

abbrev IntersectionExamples := example_3_1_25

theorem remark_3_1_26 (boys girls single male : Set α) (x : α) :
    (x ∈ boys ∪ girls ↔ x ∈ boys ∨ x ∈ girls) ∧
    (x ∈ single ∩ male ↔ x ∈ single ∧ x ∈ male) ∧ (2 : ℕ) + 3 = 5 ∧
    ({2} : Set ℕ) ∪ {3} = {2,3} ∧ ({2} : Set ℕ) ∩ {3} = ∅ := by
  exact ⟨Iff.rfl, Iff.rfl, rfl, rfl, by ext; simp <;> omega⟩

abbrev CombiningGroupsVersusConditions := @remark_3_1_26

theorem p059_l10 : Disjoint A B ↔ A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty

abbrev DisjointByIntersection := @p059_l10

theorem p059_l11 : ({1,2,3} : Set ℕ) ≠ {2,3,4} ∧
    ¬ Disjoint ({1,2,3} : Set ℕ) {2,3,4} ∧ Disjoint (∅ : Set ℕ) ∅ := by
  refine ⟨fun h => ?_, fun h => Set.disjoint_left.mp h (show 2 ∈ ({1,2,3} : Set ℕ) by simp) (by simp), by simp⟩
  have : 1 ∈ ({2,3,4} : Set ℕ) := by rw [← h]; simp
  simp at this

abbrev DistinctDoesNotMeanDisjoint := p059_l11

theorem definition_3_1_27 : A \ B = {x ∈ A | x ∉ B} := rfl

abbrev DifferenceBySeparation := @definition_3_1_27

theorem p059_l19 : ({1,2,3,4} : Set ℕ) \ {2,4,6} = {1,3} ∧
    ¬ ({2,4,6} : Set ℕ) ⊆ {1,2,3,4} := by
  refine ⟨?_, fun h => ?_⟩
  · ext; simp <;> omega
  · have := h (show 6 ∈ ({2,4,6} : Set ℕ) by simp)
    simp at this

abbrev SubtractAnUncontainedSet := p059_l19

theorem proposition_3_1_28_a : A ∪ ∅ = A ∧ A ∩ ∅ = ∅ :=
  ⟨Set.union_empty _, Set.inter_empty _⟩

abbrev BottomLaws := @proposition_3_1_28_a

theorem proposition_3_1_28_b (h : A ⊆ X) : A ∪ X = X ∧ A ∩ X = A :=
  ⟨Set.union_eq_right.mpr h, Set.inter_eq_left.mpr h⟩

abbrev TopLaws := @proposition_3_1_28_b

theorem proposition_3_1_28_c : A ∩ A = A ∧ A ∪ A = A :=
  ⟨Set.inter_self _, Set.union_self _⟩

abbrev IdempotenceLaws := @proposition_3_1_28_c

theorem proposition_3_1_28_d : A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A :=
  ⟨Set.union_comm _ _, Set.inter_comm _ _⟩

abbrev CommutativityLaws := @proposition_3_1_28_d

theorem proposition_3_1_28_e : (A ∪ B) ∪ C = A ∪ (B ∪ C) ∧
    (A ∩ B) ∩ C = A ∩ (B ∩ C) := ⟨Set.union_assoc _ _ _, Set.inter_assoc _ _ _⟩

abbrev AssociativityLaws := @proposition_3_1_28_e

theorem proposition_3_1_28_f : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) :=
  ⟨Set.inter_union_distrib_left _ _ _, Set.union_inter_distrib_left _ _ _⟩

abbrev DistributivityLaws := @proposition_3_1_28_f

theorem proposition_3_1_28_g (h : A ⊆ X) : A ∪ (X \ A) = X ∧ A ∩ (X \ A) = ∅ := by
  constructor
  · ext x
    have k : x ∈ A → x ∈ X := fun m => h m
    simp only [Set.mem_union, Set.mem_sdiff]; tauto
  · ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false]; tauto

abbrev RelativePartition := @proposition_3_1_28_g

theorem proposition_3_1_28_h : X \ (A ∪ B) = (X \ A) ∩ (X \ B) ∧
    X \ (A ∩ B) = (X \ A) ∪ (X \ B) := by
  constructor <;> ext x <;> simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff] <;> tauto

abbrev RelativeDeMorgan := @proposition_3_1_28_h

theorem exercise_3_1_6 (ha : A ⊆ X) (_hb : B ⊆ X) (_hc : C ⊆ X) :
    (A ∪ ∅ = A ∧ A ∩ ∅ = ∅) ∧ (A ∪ X = X ∧ A ∩ X = A) ∧
    (A ∩ A = A ∧ A ∪ A = A) ∧ (A ∪ B = B ∪ A ∧ A ∩ B = B ∩ A) ∧
    ((A ∪ B) ∪ C = A ∪ (B ∪ C) ∧ (A ∩ B) ∩ C = A ∩ (B ∩ C)) ∧
    (A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) ∧ A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)) ∧
    (A ∪ (X \ A) = X ∧ A ∩ (X \ A) = ∅) ∧
    (X \ (A ∪ B) = (X \ A) ∩ (X \ B) ∧ X \ (A ∩ B) = (X \ A) ∪ (X \ B)) :=
  ⟨proposition_3_1_28_a A, proposition_3_1_28_b A X ha, proposition_3_1_28_c A,
    proposition_3_1_28_d A B, proposition_3_1_28_e A B C, proposition_3_1_28_f A B C,
    proposition_3_1_28_g A X ha, proposition_3_1_28_h A B X⟩

abbrev BooleanLawsTogether := @exercise_3_1_6

theorem remark_3_1_30 (h : A ⊆ X) :
    X \ X = ∅ ∧ X \ (∅ : Set α) = X ∧ X \ (X \ A) = A := by
  refine ⟨by simp, by simp, ?_⟩
  ext x
  have k : x ∈ A → x ∈ X := fun m => h m
  simp only [Set.mem_sdiff]; tauto

abbrev ComplementDuality := @remark_3_1_30

theorem p060_l18 (P Q : Prop) : (¬ (P ∨ Q) ↔ ¬P ∧ ¬Q) ∧
    (¬ (P ∧ Q) ↔ ¬P ∨ ¬Q) := by tauto

abbrev LogicalDuality := p060_l18

theorem exercise_3_1_5 : (A ⊆ B ↔ A ∪ B = B) ∧ (A ∪ B = B ↔ A ∩ B = A) :=
  ⟨remark_3_1_19 A B, Set.union_eq_right.trans Set.inter_eq_left.symm⟩

abbrev ThreeTestsForInclusion := @exercise_3_1_5

theorem exercise_3_1_7_inter : A ∩ B ⊆ A ∧ A ∩ B ⊆ B ∧
    (C ⊆ A ∧ C ⊆ B ↔ C ⊆ A ∩ B) :=
  ⟨Set.inter_subset_left, Set.inter_subset_right, Set.subset_inter_iff.symm⟩

abbrev IntersectionGreatestLowerBound := @exercise_3_1_7_inter

theorem exercise_3_1_7_union : A ⊆ A ∪ B ∧ B ⊆ A ∪ B ∧
    (A ⊆ C ∧ B ⊆ C ↔ A ∪ B ⊆ C) :=
  ⟨fun _ => Or.inl, fun _ => Or.inr, Set.union_subset_iff.symm⟩

abbrev UnionLeastUpperBound := @exercise_3_1_7_union

theorem exercise_3_1_8 : A ∩ (A ∪ B) = A ∧ A ∪ (A ∩ B) = A :=
  ⟨Set.inter_eq_left.mpr (exercise_3_1_7_union A B A).1,
    Set.union_eq_left.mpr Set.inter_subset_left⟩

abbrev AbsorptionLaws := @exercise_3_1_8

theorem exercise_3_1_9 (u : A ∪ B = X) (d : A ∩ B = ∅) :
    A = X \ B ∧ B = X \ A := by
  subst X
  constructor <;> ext x <;>
    have h : x ∈ A → x ∈ B → False := fun h => Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr d) h <;>
    simp only [Set.mem_sdiff, Set.mem_union] <;> tauto

abbrev PartitionDeterminesComplements := @exercise_3_1_9

theorem exercise_3_1_10 :
    Disjoint (A \ B) (A ∩ B) ∧ Disjoint (A \ B) (B \ A) ∧
    Disjoint (A ∩ B) (B \ A) ∧ (A \ B) ∪ (A ∩ B) ∪ (B \ A) = A ∪ B := by
  simp only [Set.disjoint_iff_inter_eq_empty]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_empty_iff_false] <;> tauto

abbrev DisjointThreeWayUnion := @exercise_3_1_10

end Tao.Analysis1.Chapter03
