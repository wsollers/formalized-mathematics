import Mathlib.SetTheory.ZFC.Basic
import Mathlib.Tactic.Tauto

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter02

open scoped ZFSet

theorem extensionality {A B : ZFSet} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B := ZFSet.ext h
abbrev Extensionality := @extensionality

theorem empty_set : ∃ B : ZFSet, ∀ x, x ∉ B := ⟨∅, ZFSet.notMem_empty⟩
abbrev EmptySetExists := @empty_set

theorem pairing (u v : ZFSet) : ∃ B : ZFSet, ∀ x, x ∈ B ↔ x = u ∨ x = v :=
  ⟨{u, v}, fun _ => ZFSet.mem_pair⟩
abbrev Pairing := @pairing

theorem binary_union (a b : ZFSet) : ∃ B : ZFSet, ∀ x, x ∈ B ↔ x ∈ a ∨ x ∈ b :=
  ⟨a ∪ b, fun _ => ZFSet.mem_union⟩
abbrev BinaryUnionExists := @binary_union

theorem power_set (a : ZFSet) : ∃ B : ZFSet, ∀ x, x ∈ B ↔ x ⊆ a :=
  ⟨a.powerset, fun _ => ZFSet.mem_powerset⟩
abbrev PowerSetExists := @power_set

theorem separation (C : ZFSet) (P : ZFSet → Prop) : ∃! B : ZFSet, ∀ x, x ∈ B ↔ x ∈ C ∧ P x := by
  refine ⟨C.sep P, fun _ => ZFSet.mem_sep, ?_⟩
  intro Y h
  exact ZFSet.ext fun x => (h x).trans ZFSet.mem_sep.symm
abbrev UniqueSeparation := @separation

theorem p031_l14 (A B : ZFSet) : A.sep (· ∈ B) = A ∩ B := rfl
abbrev IntersectionBySeparation := @p031_l14

theorem p031_l20 (A B : ZFSet) : A.sep (· ∉ B) = A \ B := rfl
abbrev RelativeComplement := @p031_l20

theorem theorem_2A : ¬ ∃ A : ZFSet, ∀ x, x ∈ A := by
  rintro ⟨A, hall⟩
  obtain ⟨B, h, _⟩ := separation A (fun x => x ∉ x)
  have hn : B ∉ B := fun hb => ((h B).mp hb).2 hb
  exact hn ((h B).mpr ⟨hall B, hn⟩)
abbrev NoUniversalSet := @theorem_2A

theorem union_set (A : ZFSet) : ∃ B : ZFSet, ∀ x, x ∈ B ↔ ∃ a ∈ A, x ∈ a :=
  ⟨⋃₀ A, fun _ => ZFSet.mem_sUnion⟩
abbrev FamilyUnion := @union_set

theorem p034_l23 (a b : ZFSet) : ⋃₀ ({a, b} : ZFSet) = a ∪ b := ZFSet.sUnion_pair a b
abbrev UnionOfPair := @p034_l23

theorem theorem_2B {A : ZFSet} (ha : A.Nonempty) : ∃! B : ZFSet, ∀ x, x ∈ B ↔ ∀ a ∈ A, x ∈ a := by
  refine ⟨⋂₀ A, fun _ => ZFSet.mem_sInter ha, ?_⟩
  intro Y h
  exact ZFSet.ext fun x => (h x).trans (ZFSet.mem_sInter ha).symm
abbrev UniqueIntersection := @theorem_2B

theorem p035_l28 (A : ZFSet) : ⋂₀ ({A} : ZFSet) = A := ZFSet.sInter_singleton
abbrev SingletonIntersection := @p035_l28

theorem p035_l31 {A B : ZFSet} (ha : A.Nonempty) (sub : A ⊆ B) : ⋂₀ B ⊆ ⋂₀ A :=
  fun _ hx => (ZFSet.mem_sInter ha).mpr fun _ ha' => ZFSet.mem_of_mem_sInter hx (sub ha')
abbrev IntersectionAntitone := @p035_l31

theorem exercise_2_3 {A B : ZFSet} (h : B ∈ A) : B ⊆ ⋃₀ A :=
  fun _ hx => ZFSet.mem_sUnion.mpr ⟨B, h, hx⟩
abbrev MemberBelowUnion := @exercise_2_3

theorem exercise_2_4 {A B : ZFSet} (h : A ⊆ B) : ⋃₀ A ⊆ ⋃₀ B := by
  intro x hx
  obtain ⟨Y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hx
  exact exercise_2_3 (h hy) hxy
abbrev UnionMonotone := @exercise_2_4

theorem exercise_2_5 {A B : ZFSet} (h : ∀ Y ∈ A, Y ⊆ B) : ⋃₀ A ⊆ B := by
  intro x hx
  obtain ⟨Y, hy, hxy⟩ := ZFSet.mem_sUnion.mp hx
  exact h Y hy hxy
abbrev UnionLeast := @exercise_2_5

theorem exercise_2_6_a (A : ZFSet) : ⋃₀ A.powerset = A := by
  apply ZFSet.ext
  intro x
  exact ⟨fun hx => exercise_2_5 (A := A.powerset) (B := A)
    (fun _ h => ZFSet.mem_powerset.mp h) hx,
    fun hx => ZFSet.mem_sUnion.mpr ⟨A, ZFSet.mem_powerset.mpr (fun _ h => h), hx⟩⟩
abbrev UnionPowerSet := @exercise_2_6_a

theorem exercise_2_6_b (A : ZFSet) : A ⊆ (⋃₀ A).powerset ∧
    (A = (⋃₀ A).powerset ↔ ∀ Y : ZFSet, Y ⊆ ⋃₀ A → Y ∈ A) := by
  have sub : A ⊆ (⋃₀ A).powerset := fun _ h => ZFSet.mem_powerset.mpr (exercise_2_3 h)
  refine ⟨sub, fun h Y hY => ?_, fun h => ZFSet.ext fun Y => ⟨fun hy => sub hy, ?_⟩⟩
  · rw [h]
    exact ZFSet.mem_powerset.mpr hY
  · exact fun hy => h Y (ZFSet.mem_powerset.mp hy)
abbrev PowerSetOfUnion := @exercise_2_6_b

theorem exercise_2_7_a (A B : ZFSet) : A.powerset ∩ B.powerset = (A ∩ B).powerset := by
  apply ZFSet.ext
  intro x
  rw [ZFSet.mem_inter, ZFSet.mem_powerset, ZFSet.mem_powerset, ZFSet.mem_powerset]
  exact ⟨fun h _ hx => ZFSet.mem_inter.mpr ⟨h.1 hx, h.2 hx⟩, fun h =>
    ⟨fun _ hx => (ZFSet.mem_inter.mp (h hx)).1, fun _ hx => (ZFSet.mem_inter.mp (h hx)).2⟩⟩
abbrev IntersectPowerSets := @exercise_2_7_a

theorem exercise_2_8 : ¬ ∃ A : ZFSet, ∀ x : ZFSet, ({x} : ZFSet) ∈ A := by
  rintro ⟨A, h⟩
  exact theorem_2A ⟨⋃₀ A, fun x => exercise_2_3 (h x) (ZFSet.mem_singleton.mpr rfl)⟩
abbrev NoAllSingletons := @exercise_2_8

theorem exercise_2_13 {A B : ZFSet} (C : ZFSet) (h : A ⊆ B) : C \ B ⊆ C \ A := by
  intro x hx
  obtain ⟨hc, hb⟩ := ZFSet.mem_sdiff.mp hx
  exact ZFSet.mem_sdiff.mpr ⟨hc, fun ha => hb (h ha)⟩
abbrev AntitoneSubtraction := @exercise_2_13

theorem exercise_2_35 {A B : ZFSet} (h : A.powerset = B.powerset) : A = B :=
  (exercise_2_6_a A).symm.trans ((congrArg (fun X : ZFSet => ⋃₀ X) h).trans (exercise_2_6_a B))
abbrev PowerSetInjective := @exercise_2_35

theorem p038_l14 (A B : ZFSet) : A ∪ B = B ∪ A := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev UnionComm := @p038_l14

theorem p038_l16 (A B : ZFSet) : A ∩ B = B ∩ A := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev IntersectionComm := @p038_l16

theorem p038_l18 (A B C : ZFSet) : A ∪ (B ∪ C) = (A ∪ B) ∪ C := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev UnionAssoc := @p038_l18

theorem p038_l19 (A B C : ZFSet) : A ∩ (B ∩ C) = (A ∩ B) ∩ C := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev IntersectionAssoc := @p038_l19

theorem p038_l21 (A B C : ZFSet) : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev IntersectionDistributes := @p038_l21

theorem p038_l22 (A B C : ZFSet) : A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev UnionDistributes := @p038_l22

theorem p038_l24 (A B C : ZFSet) : C \ (A ∪ B) = (C \ A) ∩ (C \ B) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev DeMorganUnion := @p038_l24

theorem p038_l25 (A B C : ZFSet) : C \ (A ∩ B) = (C \ A) ∪ (C \ B) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev DeMorganIntersection := @p038_l25

theorem exercise_2_11_a (A B : ZFSet) : A = (A ∩ B) ∪ (A \ B) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev SplitByMembership := @exercise_2_11_a

theorem exercise_2_11_b (A B : ZFSet) : A ∪ (B \ A) = A ∪ B := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev AbsorbOverlap := @exercise_2_11_b

theorem exercise_2_12 (A B C : ZFSet) : C \ (A ∩ B) = (C \ A) ∪ (C \ B) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev DifferenceOfIntersection := @exercise_2_12

theorem exercise_2_36_a (A B : ZFSet) : A \ (A ∩ B) = A \ B := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev RemoveOverlap := @exercise_2_36_a

theorem exercise_2_36_b (A B : ZFSet) : A \ (A \ B) = A ∩ B := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev RemoveDifference := @exercise_2_36_b

theorem exercise_2_37_a (A B C : ZFSet) : (A ∪ B) \ C = (A \ C) ∪ (B \ C) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev SubtractFromUnion := @exercise_2_37_a

theorem exercise_2_37_b (A B C : ZFSet) : A \ (B \ C) = (A \ B) ∪ (A ∩ C) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev SubtractDifference := @exercise_2_37_b

theorem exercise_2_37_c (A B C : ZFSet) : (A \ B) \ C = A \ (B ∪ C) := by
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_union, ZFSet.mem_inter, ZFSet.mem_sdiff]
  tauto
abbrev RemoveTwice := @exercise_2_37_c

end Enderton.ElementsOfSetTheory.Chapter02
