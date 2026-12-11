import Kaplansky.SetTheoryAndMetricSpaces.Section1_3.Lattices

/-! Explicit complete complemented distributive structure on the powerset,
printed 12 (PDF 26, lines 49-51). Empty sets and empty families are included. -/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_3

open Section1_1 Section1_2
universe u
variable {α : Type u}

def subsetJoin (A : SetOf α) (B C : subsetsOf A) : subsetsOf A :=
  ⟨union B.val C.val, fun x hx => hx.elim (B.property x) (C.property x)⟩

def subsetMeet (A : SetOf α) (B C : subsetsOf A) : subsetsOf A :=
  ⟨intersection B.val C.val, fun x hx => B.property x hx.1⟩

def powerSetOperations (A : SetOf α) : LatticeOperations (powerSetPartialOrder A) where
  join := subsetJoin A
  meet := subsetMeet A
  le_join_left := fun _ _ _ hx => Or.inl hx
  le_join_right := fun _ _ _ hx => Or.inr hx
  join_le := fun _ _ _ h k x hx => hx.elim (h x) (k x)
  meet_le_left := fun _ _ _ hx => hx.1
  meet_le_right := fun _ _ _ hx => hx.2
  le_meet := fun _ _ _ h k x hx => ⟨h x hx, k x hx⟩

def subsetSupremum (A : SetOf α) (S : SetOf (subsetsOf A)) : subsetsOf A :=
  ⟨fun x => ∃ B, S B ∧ B.val x,
   fun x ⟨B, _, hx⟩ => B.property x hx⟩

/-- For an empty family this is A, not the full ambient type. -/
def subsetInfimum (A : SetOf α) (S : SetOf (subsetsOf A)) : subsetsOf A :=
  ⟨fun x => A x ∧ ∀ B, S B → B.val x, fun _ hx => hx.1⟩

theorem subsetSupremumSpec (A : SetOf α) (S : SetOf (subsetsOf A)) :
    leastUpperBound (powerSetPartialOrder A) S (subsetSupremum A S) := by
  constructor
  · intro B hB x hx
    exact ⟨B, hB, hx⟩
  · intro C hC x ⟨B, hB, hx⟩
    exact hC B hB x hx

theorem subsetInfimumSpec (A : SetOf α) (S : SetOf (subsetsOf A)) :
    greatestLowerBound (powerSetPartialOrder A) S (subsetInfimum A S) := by
  constructor
  · intro B hB x hx
    exact hx.2 B hB
  · intro C hC x hx
    exact ⟨C.property x hx, fun B hB => hC B hB x hx⟩

theorem powerSetCompleteComplementedDistributive (A : SetOf α) :
    completeLattice (powerSetPartialOrder A) ∧
    complementedLattice (powerSetOperations A) ∧
    distributiveLattice (powerSetOperations A) := by
  constructor
  · exact ⟨operationsGiveLattice (powerSetOperations A), fun S =>
      ⟨⟨subsetSupremum A S, subsetSupremumSpec A S⟩,
       ⟨subsetInfimum A S, subsetInfimumSpec A S⟩⟩⟩
  constructor
  · let zero : subsetsOf A := ⟨emptySet, emptySetIsSubset A⟩
    let one : subsetsOf A := ⟨A, inclusionReflexivity A⟩
    refine ⟨zero, one, ?_, ?_, ?_⟩
    · exact fun B => emptySetIsSubset B.val
    · exact fun B => B.property
    · intro B
      refine ⟨⟨relativeComplement A B.val, fun _ hx => hx.1⟩, ?_, ?_⟩
      · exact Subtype.ext (equation_7 A B.val B.property).1
      · exact Subtype.ext (equation_7 A B.val B.property).2
  · constructor
    · intro B C D
      exact Subtype.ext (equation_5 B.val C.val D.val)
    · intro B C D
      exact Subtype.ext (equation_5_prime B.val C.val D.val)
abbrev PowerSetCompleteComplementedDistributive := @powerSetCompleteComplementedDistributive

end Kaplansky.SetTheoryAndMetricSpaces.Section1_3
