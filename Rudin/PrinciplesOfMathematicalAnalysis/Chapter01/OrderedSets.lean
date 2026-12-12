import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Introduction
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.RelClasses

/-!
# Chapter 1, Definitions 1.3–1.8

SRC-000281, printed pages 3–4 / PDF 12–13. Sets use Mathlib's `Set`;
the source's non-strict inclusion sign is `⊆`, not `⊂`.
-/

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def definition_1_3_membership {α : Type*} (x : α) (A : Set α) : Prop := x ∈ A
abbrev SetMembership := @definition_1_3_membership

def definition_1_3_nonmembership {α : Type*} (x : α) (A : Set α) : Prop := x ∉ A
abbrev SetNonmembership := @definition_1_3_nonmembership

theorem definition_1_3_empty {α : Type*} (A : Set α) :
    A = ∅ ↔ ∀ x, x ∉ A := Set.eq_empty_iff_forall_notMem
abbrev EmptySetCharacterization := @definition_1_3_empty

def definition_1_3_nonempty {α : Type*} (A : Set α) : Prop := A.Nonempty
abbrev NonemptySet := @definition_1_3_nonempty

theorem definition_1_3_subset {α : Type*} (A B : Set α) :
    A ⊆ B ↔ ∀ x ∈ A, x ∈ B := Iff.rfl
abbrev SubsetCharacterization := @definition_1_3_subset

theorem definition_1_3_proper {α : Type*} (A B : Set α) :
    A ⊂ B ↔ A ⊆ B ∧ ∃ x ∈ B, x ∉ A := Set.ssubset_iff_subset_ne.trans (by
      constructor
      · rintro ⟨h, hn⟩
        refine ⟨h, ?_⟩
        by_contra hc
        push Not at hc
        exact hn (Set.Subset.antisymm h hc)
      · rintro ⟨h, x, hx, hn⟩
        refine ⟨h, ?_⟩
        intro he
        exact hn (he ▸ hx))
abbrev ProperSubsetCharacterization := @definition_1_3_proper

theorem claim_P012L021 {α : Type*} (A : Set α) : A ⊆ A := Set.Subset.rfl
abbrev EverySetIsSubsetOfItself := @claim_P012L021

theorem definition_1_3_equality {α : Type*} (A B : Set α) :
    A = B ↔ A ⊆ B ∧ B ⊆ A := ⟨fun h => by simp [h], fun h => Set.Subset.antisymm h.1 h.2⟩
abbrev SetEqualityByMutualInclusion := @definition_1_3_equality

def definition_1_4 : Type := ℚ
abbrev RationalNumbers := @definition_1_4

def definition_1_5 (α : Type*) (r : α → α → Prop) : Prop := IsStrictTotalOrder α r
abbrev StrictTotalOrderRelation := @definition_1_5

def definition_1_6 (α : Type*) := {r : α → α → Prop // StrictTotalOrderRelation α r}
abbrev OrderedSetStructure := @definition_1_6

theorem claim_P012L044 {α : Type*} [LinearOrder α] (x y : α) :
    (x ≤ y ↔ x < y ∨ x = y) ∧ (x ≤ y ↔ ¬ y < x) :=
  ⟨le_iff_lt_or_eq, not_lt.symm⟩
abbrev NonStrictOrderCharacterizations := @claim_P012L044

theorem example_1_6 : IsStrictTotalOrder ℚ (· < ·) := inferInstance
abbrev RationalsAreStrictlyTotallyOrdered := @example_1_6

theorem claim_P012L048 (r s : ℚ) : r < s ↔ 0 < s - r := sub_pos.symm
abbrev RationalOrderByPositiveDifference := @claim_P012L048

def definition_1_7_upper {α : Type*} [Preorder α] (E : Set α) := upperBounds E
abbrev UpperBounds := @definition_1_7_upper

def definition_1_7_bounded_above {α : Type*} [Preorder α] (E : Set α) : Prop := BddAbove E
abbrev BoundedAbove := @definition_1_7_bounded_above

def definition_1_7_lower {α : Type*} [Preorder α] (E : Set α) := lowerBounds E
abbrev LowerBounds := @definition_1_7_lower

def definition_1_7_bounded_below {α : Type*} [Preorder α] (E : Set α) : Prop := BddBelow E
abbrev BoundedBelow := @definition_1_7_bounded_below

theorem definition_1_8_supremum {α : Type*} [LinearOrder α] (E : Set α) (a : α) :
    IsLUB E a ↔ a ∈ upperBounds E ∧ ∀ y < a, y ∉ upperBounds E := by
  constructor
  · rintro ⟨ha, hl⟩
    exact ⟨ha, fun y hy hb => (not_le_of_gt hy) (hl hb)⟩
  · rintro ⟨ha, hl⟩
    exact ⟨ha, fun y hy => le_of_not_gt (fun h => hl y h hy)⟩
abbrev SupremumCharacterization := @definition_1_8_supremum

theorem claim_P013L009 {α : Type*} [PartialOrder α] {E : Set α} {a b : α}
    (ha : IsLUB E a) (hb : IsLUB E b) : a = b := ha.unique hb
abbrev SupremumIsUnique := @claim_P013L009

theorem definition_1_8_infimum {α : Type*} [LinearOrder α] (E : Set α) (a : α) :
    IsGLB E a ↔ a ∈ lowerBounds E ∧ ∀ y, a < y → y ∉ lowerBounds E := by
  constructor
  · rintro ⟨ha, hl⟩
    exact ⟨ha, fun y hy hb => (not_le_of_gt hy) (hl hb)⟩
  · rintro ⟨ha, hl⟩
    exact ⟨ha, fun y hy => le_of_not_gt (fun h => hl y h hy)⟩
abbrev InfimumCharacterization := @definition_1_8_infimum

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
