/-!
# Inclusion

Kaplansky, Section 1.1, printed 1-3 (PDF 15-17).
Sets are predicates on an explicit ambient type. The type may be empty and
may itself be a type of sets. No unrestricted universal set is postulated.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces

universe u

/-- Implementation carrier for sets in a fixed universe. -/
abbrev SetOf (α : Type u) := α → Prop

namespace Section1_1

variable {α : Type u}

def membership (x : α) (A : SetOf α) : Prop := A x
abbrev Membership := @membership

def emptySet : SetOf α := fun _ => False
abbrev EmptySet := @emptySet

def singleton (a : α) : SetOf α := fun x => x = a
abbrev Singleton := @singleton

/-- Kaplansky's inclusion allows equality. -/
def inclusion (A B : SetOf α) : Prop := ∀ x, A x → B x
abbrev SetInclusion := @inclusion

def properInclusion (A B : SetOf α) : Prop := inclusion A B ∧ A ≠ B
abbrev ProperSetInclusion := @properInclusion

def powerSet (A : SetOf α) : SetOf (SetOf α) := fun B => inclusion B A
abbrev PowerSet := @powerSet

def reverseInclusion (A B : SetOf α) : Prop := inclusion B A
abbrev ReverseInclusion := @reverseInclusion

def disjointSets (A B : SetOf α) : Prop := ∀ x, ¬ (A x ∧ B x)
abbrev DisjointSets := @disjointSets

theorem setExtensionality {A B : SetOf α} :
    A = B ↔ ∀ x, A x ↔ B x := by
  constructor
  · intro h
    subst B
    exact fun _ => Iff.rfl
  · intro h
    exact funext fun x => propext (h x)
abbrev SetExtensionality := @setExtensionality

theorem inclusionAntisymmetry {A B : SetOf α}
    (hAB : inclusion A B) (hBA : inclusion B A) : A = B :=
  setExtensionality.mpr fun x => ⟨hAB x, hBA x⟩
abbrev InclusionAntisymmetry := @inclusionAntisymmetry

theorem inclusionTransitivity {A B C : SetOf α}
    (hAB : inclusion A B) (hBC : inclusion B C) : inclusion A C :=
  fun x hx => hBC x (hAB x hx)
abbrev InclusionTransitivity := @inclusionTransitivity

theorem emptySetIsSubset (A : SetOf α) : inclusion emptySet A :=
  fun _ hx => False.elim hx
abbrev EmptySetIsSubset := @emptySetIsSubset

theorem inclusionReflexivity (A : SetOf α) : inclusion A A := fun _ hx => hx
abbrev InclusionReflexivity := @inclusionReflexivity

/-- Exercise 1, printed 3. The quantified sets have the same ambient type. -/
theorem exercise_1 (A : SetOf α) (h : ∀ B : SetOf α, inclusion A B) :
    A = emptySet :=
  inclusionAntisymmetry (h emptySet) (emptySetIsSubset A)
abbrev SubsetOfEverySetIsEmpty := @exercise_1

/-- Exercise 2: all three inclusions, with both equalities in the conclusion. -/
theorem exercise_2 {A B C : SetOf α}
    (hAB : inclusion A B) (hBC : inclusion B C) (hCA : inclusion C A) :
    A = B ∧ B = C :=
  ⟨inclusionAntisymmetry hAB (inclusionTransitivity hBC hCA),
   inclusionAntisymmetry hBC (inclusionTransitivity hCA hAB)⟩
abbrev CyclicInclusionGivesEquality := @exercise_2

end Section1_1
end Kaplansky.SetTheoryAndMetricSpaces
