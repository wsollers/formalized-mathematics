import Mathlib.Data.Set.Basic
import Mathlib.SetTheory.ZFC.Basic

namespace Halmos.NaiveSetTheory.Section01
universe u

abbrev prose_candidate_P009L012 := ZFSet.{u}
abbrev PureSets := @prose_candidate_P009L012

abbrev primitive_P010L010 := @Membership.mem ZFSet.{u} ZFSet.{u} inferInstance
abbrev Membership := @primitive_P010L010

abbrev notation_P010L026 {α : Type u} := @Eq (Set α)
abbrev SetEquality := @notation_P010L026

theorem axiom_P010L035 (a b : ZFSet.{u}) : a = b ↔ ∀ x, x ∈ a ↔ x ∈ b :=
  ⟨fun h => h ▸ fun _ => Iff.rfl, ZFSet.ext⟩
abbrev Extension := @axiom_P010L035

abbrev prose_candidate_P011L014 {α : Type u} := @Set.Subset α
abbrev Subset := @prose_candidate_P011L014

theorem prose_candidate_P011L022 {α : Type u} (A : Set α) : A ⊆ A := Set.Subset.refl A
abbrev SubsetIsReflexive := @prose_candidate_P011L022

abbrev definition_P011L024O02 {α : Type u} := @LT.lt (Set α) inferInstance
abbrev ProperSubset := @definition_P011L024O02

theorem ProperSubsetBridge {α : Type u} (A B : Set α) : A ⊂ B ↔ A ⊆ B ∧ A ≠ B :=
  Set.ssubset_iff_subset_ne

theorem theorem_P011L024 {α : Type u} (A : Set α) : A = A := rfl
abbrev EqualityIsReflexive := @theorem_P011L024

theorem theorem_P011L025 {α : Type u} {A B C : Set α} (h : A ⊆ B) (k : B ⊆ C) : A ⊆ C :=
  h.trans k
abbrev SubsetIsTransitive := @theorem_P011L025

theorem theorem_P011L027 {α : Type u} {A B C : Set α} (h : A = B) (k : B = C) : A = C :=
  h.trans k
abbrev EqualityIsTransitive := @theorem_P011L027

theorem theorem_P011L028 {α : Type u} {A B : Set α} (h : A ⊆ B) (k : B ⊆ A) : A = B :=
  h.antisymm k
abbrev SubsetIsAntisymmetric := @theorem_P011L028

theorem theorem_P011L031 {α : Type u} {A B : Set α} (h : A = B) : B = A := h.symm
abbrev EqualityIsSymmetric := @theorem_P011L031

theorem theorem_P011L033 {α : Type u} (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A :=
  Set.Subset.antisymm_iff
abbrev EqualityIffMutualInclusion := @theorem_P011L033

theorem theorem_P011L043 : ∃ a b c : ZFSet.{u}, a ∈ b ∧ b ∈ c ∧ a ∉ c := by
  refine ⟨∅, {∅}, {{∅}}, by simp, by simp, ?_⟩
  simp only [ZFSet.mem_singleton]
  intro h
  have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := by simp
  rw [← h] at hm
  exact ZFSet.notMem_empty _ hm
abbrev MembershipIsNotTransitive := @theorem_P011L043

end Halmos.NaiveSetTheory.Section01
