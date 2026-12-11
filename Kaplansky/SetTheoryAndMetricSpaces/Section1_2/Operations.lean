import Kaplansky.SetTheoryAndMetricSpaces.Section1_1.Inclusion

/-!
# Operations on sets

Source: Section 1.2, printed 4-7 (PDF 18-21).
Equation numbers here are local displayed equation labels, not theorem numbers.
Complements are relative to an explicit set U; no nonemptiness is assumed.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_2

open Section1_1
universe u
variable {α : Type u}

def intersection (A B : SetOf α) : SetOf α := fun x => A x ∧ B x
abbrev Intersection := @intersection

def union (A B : SetOf α) : SetOf α := fun x => A x ∨ B x
abbrev Union := @union

def relativeComplement (U A : SetOf α) : SetOf α := fun x => U x ∧ ¬ A x
abbrev RelativeComplement := @relativeComplement

def setDifference (A B : SetOf α) : SetOf α := fun x => A x ∧ ¬ B x
abbrev SetDifference := @setDifference

theorem intersectionMembership (A B : SetOf α) (x : α) :
    intersection A B x ↔ A x ∧ B x := Iff.rfl
abbrev IntersectionMembership := @intersectionMembership

theorem equation_1 (A B : SetOf α) : intersection A B = intersection B A :=
  setExtensionality.mpr fun _ => and_comm
abbrev IntersectionIsCommutative := @equation_1

theorem equation_2 (A B C : SetOf α) :
    intersection (intersection A B) C = intersection A (intersection B C) :=
  setExtensionality.mpr fun _ => and_assoc
abbrev IntersectionIsAssociative := @equation_2

theorem equation_3 (A B : SetOf α) : intersection A B = A ↔ inclusion A B := by
  constructor
  · intro h x hx
    have hx' : intersection A B x := by rw [h]; exact hx
    exact hx'.2
  · intro h
    exact setExtensionality.mpr fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, h x hx⟩⟩
abbrev IntersectionEqualsLeftIffIncluded := @equation_3

theorem equation_4 (A : SetOf α) : intersection A emptySet = emptySet :=
  setExtensionality.mpr fun _ => ⟨fun hx => hx.2, False.elim⟩
abbrev IntersectionWithEmptySet := @equation_4

theorem equation_1_prime (A B : SetOf α) : union A B = union B A :=
  setExtensionality.mpr fun _ => or_comm
abbrev UnionIsCommutative := @equation_1_prime

theorem equation_2_prime (A B C : SetOf α) :
    union (union A B) C = union A (union B C) :=
  setExtensionality.mpr fun _ => or_assoc
abbrev UnionIsAssociative := @equation_2_prime

theorem equation_3_prime (A B : SetOf α) : union A B = A ↔ inclusion B A := by
  constructor
  · intro h x hx
    have hx' : union A B x := Or.inr hx
    rw [h] at hx'
    exact hx'
  · intro h
    exact setExtensionality.mpr fun x =>
      ⟨fun hx => hx.elim id (h x), Or.inl⟩
abbrev UnionEqualsLeftIffRightIncluded := @equation_3_prime

theorem equation_4_prime (A : SetOf α) : union A emptySet = A :=
  setExtensionality.mpr fun _ => ⟨fun hx => hx.elim id False.elim, Or.inl⟩
abbrev UnionWithEmptySet := @equation_4_prime

theorem equation_5 (A B C : SetOf α) :
    intersection A (union B C) = union (intersection A B) (intersection A C) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro ⟨ha, hbc⟩
    exact hbc.elim (fun hb => Or.inl ⟨ha, hb⟩) (fun hc => Or.inr ⟨ha, hc⟩)
  · intro h
    exact h.elim (fun h => ⟨h.1, Or.inl h.2⟩) (fun h => ⟨h.1, Or.inr h.2⟩)
abbrev IntersectionDistributesOverUnion := @equation_5

theorem equation_5_prime (A B C : SetOf α) :
    union A (intersection B C) = intersection (union A B) (union A C) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h
    exact h.elim (fun ha => ⟨Or.inl ha, Or.inl ha⟩)
      (fun hbc => ⟨Or.inr hbc.1, Or.inr hbc.2⟩)
  · intro ⟨hab, hac⟩
    exact hab.elim Or.inl (fun hb => hac.elim Or.inl (fun hc => Or.inr ⟨hb, hc⟩))
abbrev UnionDistributesOverIntersection := @equation_5_prime

/-- The hypothesis A included in U is essential. -/
theorem equation_6 (U A : SetOf α) (hA : inclusion A U) :
    relativeComplement U (relativeComplement U A) = A := by
  classical
  apply setExtensionality.mpr
  intro x
  change (U x ∧ ¬ (U x ∧ ¬ A x)) ↔ A x
  by_cases ha : A x
  · simp [ha, hA x ha]
  · simp [ha]
abbrev RelativeComplementInvolution := @equation_6

theorem equation_7 (U A : SetOf α) (hA : inclusion A U) :
    intersection A (relativeComplement U A) = emptySet ∧
    union A (relativeComplement U A) = U := by
  classical
  constructor
  · exact setExtensionality.mpr fun _ => ⟨fun h => h.2.2 h.1, False.elim⟩
  · apply setExtensionality.mpr
    intro x
    change (A x ∨ (U x ∧ ¬ A x)) ↔ U x
    by_cases ha : A x
    · simp [ha, hA x ha]
    · simp [ha]
abbrev RelativeComplementPartition := @equation_7

theorem equation_8 (U A B : SetOf α) :
    relativeComplement U (intersection A B) =
      union (relativeComplement U A) (relativeComplement U B) := by
  classical
  apply setExtensionality.mpr
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;>
    simp [relativeComplement, intersection, union, ha, hb]
abbrev RelativeComplementOfIntersection := @equation_8

theorem equation_9 (U A B : SetOf α) :
    relativeComplement U (union A B) =
      intersection (relativeComplement U A) (relativeComplement U B) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h
    exact ⟨⟨h.1, fun ha => h.2 (Or.inl ha)⟩, ⟨h.1, fun hb => h.2 (Or.inr hb)⟩⟩
  · intro h
    exact ⟨h.1.1, fun hab => hab.elim h.1.2 h.2.2⟩
abbrev RelativeComplementOfUnion := @equation_9

theorem relativeComplementDeterminesSubset (U A B : SetOf α)
    (hA : inclusion A U) (hB : inclusion B U)
    (h : relativeComplement U A = relativeComplement U B) : A = B := by
  have hh := congrArg (relativeComplement U) h
  rw [equation_6 U A hA, equation_6 U B hB] at hh
  exact hh
abbrev RelativeComplementDeterminesSubset := @relativeComplementDeterminesSubset

theorem differenceRestrictsRightOperand (A B : SetOf α) :
    setDifference A B = setDifference A (intersection A B) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h
    exact ⟨h.1, fun hab => h.2 hab.2⟩
  · intro h
    exact ⟨h.1, fun hb => h.2 ⟨h.1, hb⟩⟩
abbrev DifferenceRestrictsRightOperand := @differenceRestrictsRightOperand

theorem complementAsDifference (U A : SetOf α) :
    relativeComplement U A = setDifference U A := rfl
abbrev ComplementAsDifference := @complementAsDifference

end Kaplansky.SetTheoryAndMetricSpaces.Section1_2
