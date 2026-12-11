import Kaplansky.SetTheoryAndMetricSpaces.Section1_2.Operations

/-!
# Arbitrary families and exercises

Source: printed 7-9 (PDF 21-23). Index types may be empty. An unbounded
intersection lives in the ambient type; for complements inside a set U,
`boundedIndexedIntersection` makes the book's fixed-universe convention explicit.
-/

set_option autoImplicit false

namespace Kaplansky.SetTheoryAndMetricSpaces.Section1_2

open Section1_1
universe u v
variable {α : Type u} {ι : Type v}

def tripleIntersection (A B C : SetOf α) : SetOf α := fun x => A x ∧ B x ∧ C x
abbrev TripleIntersection := @tripleIntersection

theorem tripleIntersectionRegrouping (A B C : SetOf α) :
    tripleIntersection A B C = intersection A (intersection B C) ∧
    tripleIntersection A B C = intersection (intersection A B) C :=
  ⟨rfl, (equation_2 A B C).symm⟩
abbrev TripleIntersectionRegrouping := @tripleIntersectionRegrouping

def indexedIntersection (A : ι → SetOf α) : SetOf α := fun x => ∀ i, A i x
abbrev IndexedIntersection := @indexedIntersection

def indexedUnion (A : ι → SetOf α) : SetOf α := fun x => ∃ i, A i x
abbrev IndexedUnion := @indexedUnion

def finiteIntersection (n : Nat) (A : Fin n → SetOf α) : SetOf α :=
  indexedIntersection A
abbrev FiniteIntersection := @finiteIntersection

/-- Implementation of an intersection taken inside the specified set U. -/
def boundedIndexedIntersection (U : SetOf α) (A : ι → SetOf α) : SetOf α :=
  intersection U (indexedIntersection A)

def symmetricDifference (A B : SetOf α) : SetOf α :=
  union (setDifference A B) (setDifference B A)
abbrev SymmetricDifference := @symmetricDifference

/-- Display (5-double-prime), with the book's choice of ambient set. -/
theorem equation_5_double_prime (A B C : SetOf α) :
    relativeComplement (union (union A B) C) (union A (intersection B C)) =
    relativeComplement (union (union A B) C) (intersection (union A B) (union A C)) :=
  congrArg (relativeComplement (union (union A B) C)) (equation_5_prime A B C)
abbrev ComplementsOfDistributiveExpressionsAgree := @equation_5_double_prime

theorem exercise_1 (A B C : SetOf α) :
    union A (intersection B C) = intersection (union A B) (union A C) :=
  equation_5_prime A B C
abbrev ProveUnionDistributivity := @exercise_1

/-- The conjunction retains every equality requested in Exercise 2. -/
theorem exercise_2 (U A B : SetOf α) (hA : inclusion A U) :
    relativeComplement U (relativeComplement U A) = A ∧
    (intersection A (relativeComplement U A) = emptySet ∧
      union A (relativeComplement U A) = U) ∧
    relativeComplement U (intersection A B) =
      union (relativeComplement U A) (relativeComplement U B) ∧
    relativeComplement U (union A B) =
      intersection (relativeComplement U A) (relativeComplement U B) :=
  ⟨equation_6 U A hA, equation_7 U A hA, equation_8 U A B, equation_9 U A B⟩
abbrev ProveComplementLaws := @exercise_2

theorem exercise_4 (A B C : SetOf α) :
    union (intersection A B) C = intersection A (union B C) ↔ inclusion C A := by
  constructor
  · intro h x hc
    have hx : union (intersection A B) C x := Or.inr hc
    rw [h] at hx
    exact hx.1
  · intro h
    apply setExtensionality.mpr
    intro x
    constructor
    · intro hx
      exact hx.elim (fun hab => ⟨hab.1, Or.inl hab.2⟩) (fun hc => ⟨h x hc, Or.inr hc⟩)
    · intro hx
      exact hx.2.elim (fun hb => Or.inl ⟨hx.1, hb⟩) Or.inr
abbrev MixedDistributivityIffInclusion := @exercise_4

theorem exercise_5 (U A B : SetOf α) (hA : inclusion A U) :
    intersection A (relativeComplement U B) = emptySet ↔ inclusion A B := by
  classical
  constructor
  · intro h x ha
    apply Classical.byContradiction
    intro hb
    have hx : intersection A (relativeComplement U B) x := ⟨ha, hA x ha, hb⟩
    rw [h] at hx
    exact hx
  · intro h
    exact setExtensionality.mpr fun x =>
      ⟨fun hx => hx.2.2 (h x hx.1), False.elim⟩
abbrev DisjointComplementIffInclusion := @exercise_5

theorem exercise_7_a (A B C : SetOf α) :
    setDifference C (union A B) = intersection (setDifference C A) (setDifference C B) :=
  equation_9 C A B
abbrev DifferenceOfUnion := @exercise_7_a

theorem exercise_7_b (A B C : SetOf α) :
    setDifference C (intersection A B) = union (setDifference C A) (setDifference C B) :=
  equation_8 C A B
abbrev DifferenceOfIntersection := @exercise_7_b

theorem exercise_7_c (A B : SetOf α) :
    setDifference B (setDifference B A) = intersection A B := by
  classical
  apply setExtensionality.mpr
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;>
    simp [setDifference, intersection, ha, hb]
abbrev DoubleDifference := @exercise_7_c

theorem exercise_7_d (A B : SetOf α) :
    union (setDifference A B) (setDifference B A) =
      setDifference (union A B) (intersection A B) := by
  classical
  apply setExtensionality.mpr
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;>
    simp [setDifference, intersection, union, ha, hb]
abbrev SymmetricDifferenceAsUnionMinusIntersection := @exercise_7_d

theorem exercise_7 (A B C : SetOf α) :
    setDifference C (union A B) = intersection (setDifference C A) (setDifference C B) ∧
    setDifference C (intersection A B) = union (setDifference C A) (setDifference C B) ∧
    setDifference B (setDifference B A) = intersection A B ∧
    union (setDifference A B) (setDifference B A) =
      setDifference (union A B) (intersection A B) :=
  ⟨exercise_7_a A B C, exercise_7_b A B C, exercise_7_c A B, exercise_7_d A B⟩
abbrev DifferenceIdentities := @exercise_7

theorem exercise_8_a (A : SetOf α) (B : ι → SetOf α) :
    union A (indexedIntersection B) = indexedIntersection (fun i => union A (B i)) := by
  classical
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h i
    exact h.elim Or.inl (fun hb => Or.inr (hb i))
  · intro h
    by_cases ha : A x
    · exact Or.inl ha
    · exact Or.inr fun i => (h i).resolve_left ha
abbrev UnionDistributesOverIndexedIntersection := @exercise_8_a

theorem exercise_8_b (A : SetOf α) (B : ι → SetOf α) :
    intersection A (indexedUnion B) = indexedUnion (fun i => intersection A (B i)) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro ⟨ha, i, hb⟩
    exact ⟨i, ha, hb⟩
  · intro ⟨i, ha, hb⟩
    exact ⟨ha, i, hb⟩
abbrev IntersectionDistributesOverIndexedUnion := @exercise_8_b

/-- The U on the right is necessary when the index type is empty. -/
theorem exercise_8_c (U : SetOf α) (A : ι → SetOf α) :
    relativeComplement U (indexedUnion A) =
      boundedIndexedIntersection U (fun i => relativeComplement U (A i)) := by
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h
    exact ⟨h.1, fun i => ⟨h.1, fun hi => h.2 ⟨i, hi⟩⟩⟩
  · intro h
    exact ⟨h.1, fun ⟨i, hi⟩ => (h.2 i).2 hi⟩
abbrev RelativeComplementOfIndexedUnion := @exercise_8_c

theorem exercise_8_d (U : SetOf α) (A : ι → SetOf α) :
    relativeComplement U (boundedIndexedIntersection U A) =
      indexedUnion (fun i => relativeComplement U (A i)) := by
  classical
  apply setExtensionality.mpr
  intro x
  constructor
  · intro h
    by_cases he : ∃ i, ¬ A i x
    · obtain ⟨i, hi⟩ := he
      exact ⟨i, h.1, hi⟩
    · exact False.elim (h.2 ⟨h.1, fun i => Classical.byContradiction
        (fun hi => he ⟨i, hi⟩)⟩)
  · intro ⟨i, hu, hi⟩
    exact ⟨hu, fun h => hi (h.2 i)⟩
abbrev RelativeComplementOfIndexedIntersection := @exercise_8_d

theorem exercise_8 (U A : SetOf α) (B : ι → SetOf α) :
    union A (indexedIntersection B) = indexedIntersection (fun i => union A (B i)) ∧
    intersection A (indexedUnion B) = indexedUnion (fun i => intersection A (B i)) ∧
    relativeComplement U (indexedUnion B) =
      boundedIndexedIntersection U (fun i => relativeComplement U (B i)) ∧
    relativeComplement U (boundedIndexedIntersection U B) =
      indexedUnion (fun i => relativeComplement U (B i)) :=
  ⟨exercise_8_a A B, exercise_8_b A B, exercise_8_c U B, exercise_8_d U B⟩
abbrev IndexedSetIdentities := @exercise_8

theorem exercise_9_a (A B C : SetOf α) :
    intersection A (symmetricDifference B C) =
      symmetricDifference (intersection A B) (intersection A C) := by
  classical
  apply setExtensionality.mpr
  intro x
  by_cases ha : A x <;> by_cases hb : B x <;> by_cases hc : C x <;>
    simp [intersection, symmetricDifference, setDifference, union, ha, hb, hc]
abbrev IntersectionDistributesOverSymmetricDifference := @exercise_9_a

end Kaplansky.SetTheoryAndMetricSpaces.Section1_2
