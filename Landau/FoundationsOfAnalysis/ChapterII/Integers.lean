import Landau.FoundationsOfAnalysis.ChapterII.RationalArithmetic

/-!
# Positive integers inside the rational classes

Source: SRC-000372, Chapter II §5, printed pp. 39–42 (PDF 53–56).
Landau's integers here are positive, not signed integers. We retain the actual
subtype of rational classes and prove the natural-number correspondence.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

open ChapterI (Natural)
local infix:50 " ∼ " => definition_8

/-- Theorem 111 includes both directions of all three comparisons. -/
theorem theorem_111 (x y : Natural) :
    (definition_9 (x, 1) (y, 1) ↔ x > y) ∧
    ((x, 1) ∼ (y, 1) ↔ x = y) ∧
    (definition_10 (x, 1) (y, 1) ↔ x < y) := by
  simp only [definition_9, definition_8, definition_10, ChapterI.lt_iff_val,
    ChapterI.natural_eq_iff, ChapterI.mul_val, ChapterI.one_val, Nat.mul_one,
    iff_self, and_self]
abbrev DenominatorOnePreservesAndReflectsComparison := theorem_111

/-- Definition 25: a rational class containing a fraction with denominator one. -/
def definition_25 (X : Rational) : Prop := ∃ x : Natural, X.val (x, 1)
abbrev IsPositiveInteger := definition_25

def Integer := {X : Rational // definition_25 X}

theorem rational_member_iff (X : Rational) (x : Fraction) :
    X.val x ↔ X = rationalOfFraction x := by
  rcases rational_cases X with ⟨y, rfl⟩
  rw [rational_eq_iff]
  exact ⟨theorem_38, theorem_38⟩

def integerOfNatural (x : Natural) : Integer :=
  ⟨rationalOfFraction (x, 1), x, theorem_37 (x, 1)⟩

theorem integer_cases (I : Integer) : ∃ x, I = integerOfNatural x := by
  rcases I.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext ((rational_member_iff I.val (x, 1)).mp hx)⟩

theorem integerOfNatural_injective {x y : Natural} (h : integerOfNatural x = integerOfNatural y) :
    x = y := by
  have he := congrArg Subtype.val h
  exact (theorem_111 x y).2.1.mp ((rational_eq_iff (x, 1) (y, 1)).mp he)

/-- This inverse only chooses the unique natural represented by an integer. -/
noncomputable def integerToNatural (I : Integer) : Natural := Classical.choose (integer_cases I)

theorem integerToNatural_spec (I : Integer) : integerOfNatural (integerToNatural I) = I :=
  (Classical.choose_spec (integer_cases I)).symm

theorem integerToNatural_ofNatural (x : Natural) : integerToNatural (integerOfNatural x) = x :=
  integerOfNatural_injective (integerToNatural_spec (integerOfNatural x))

/-- Theorem 112 asserts both addition and multiplication compatibility. -/
theorem theorem_112 (x y : Natural) :
    definition_13 (x, 1) (y, 1) ∼ (x + y, 1) ∧
    definition_15 (x, 1) (y, 1) ∼ (x * y, 1) := by
  refine ⟨theorem_57 x y 1, ?_⟩
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val, ChapterI.one_val, Nat.mul_one]
abbrev DenominatorOnePreservesAdditionAndMultiplication := theorem_112

noncomputable def integerSuccessor (I : Integer) : Integer :=
  integerOfNatural (ChapterI.successor (integerToNatural I))

theorem integerSuccessor_ofNatural (x : Natural) :
    integerSuccessor (integerOfNatural x) = integerOfNatural (ChapterI.successor x) := by
  rw [integerSuccessor, integerToNatural_ofNatural]

namespace Section5

/-- The set of all integers in Theorem 113, printed p. 40, PDF 54, line 59. -/
def unnumbered_definition_p054_l059_o01 (X : Rational) : Prop := definition_25 X
abbrev PositiveIntegerDomain := unnumbered_definition_p054_l059_o01

/-- Pull back a set of integers to a set of naturals, PDF 55, line 52.
The set of integers is arbitrary; this is the new set defined in the proof. -/
def unnumbered_definition_p055_l052_o01 (P : Integer → Prop) (x : Natural) : Prop :=
  P (integerOfNatural x)
abbrev IntegerInductionPullback := unnumbered_definition_p055_l052_o01

end Section5

/-- Theorem 113 proves all five Peano properties for the integer subtype,
with the one and successor explicitly specified by Landau. -/
theorem theorem_113 :
    (∃ I : Integer, I = integerOfNatural 1) ∧
    (∀ I : Integer, UniqueExists (fun J => J = integerSuccessor I)) ∧
    (∀ I : Integer, integerSuccessor I ≠ integerOfNatural 1) ∧
    (∀ I J : Integer, integerSuccessor I = integerSuccessor J → I = J) ∧
    (∀ P : Integer → Prop, P (integerOfNatural 1) →
      (∀ I, P I → P (integerSuccessor I)) → ∀ I, P I) := by
  refine ⟨⟨integerOfNatural 1, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro I
    exact ⟨integerSuccessor I, rfl, fun _ h => h⟩
  · intro I h
    exact ChapterI.axiom_3 _ (integerOfNatural_injective h)
  · intro I J h
    have hn := ChapterI.axiom_4 (integerOfNatural_injective h)
    rw [← integerToNatural_spec I, ← integerToNatural_spec J, hn]
  · intro P base step I
    have induction := ChapterI.axiom_5 (Section5.IntegerInductionPullback P) base
      (fun x hx => by
        change P (integerOfNatural (ChapterI.successor x))
        simpa only [integerSuccessor_ofNatural] using step (integerOfNatural x) hx)
    rw [← integerToNatural_spec I]
    exact induction (integerToNatural I)
abbrev PositiveIntegersSatisfyThePeanoAxioms := theorem_113

/-- Definition 26 embeds the former natural number as its rational integer class. -/
def definition_26 (x : Natural) : Rational := rationalOfFraction (x, 1)
abbrev NaturalNumberAsRationalInteger := definition_26

/-- Theorem 114, with the correspondence hypothesis retained explicitly. -/
theorem theorem_114 (x y : Natural) (Z : Rational) (hZ : Z = rationalOfFraction (x, y)) :
    definition_24 (definition_26 y) Z = definition_26 x := by
  rw [hZ]
  unfold definition_26
  rw [rational_mul_ofFraction, rational_eq_iff]
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val, ChapterI.one_val, Nat.mul_one,
    Nat.mul_comm]
abbrev FractionClassSolvesIntegerMultiplication := theorem_114

/-- Definition 27 names the unique quotient class from Theorem 110. -/
noncomputable def definition_27 (X Y : Rational) : Rational := Classical.choose (theorem_110 X Y)
noncomputable abbrev RationalDivision := definition_27

theorem rational_division_spec (X Y : Rational) :
    definition_24 Y (definition_27 X Y) = X ∧
    ∀ V, definition_24 Y V = X → V = definition_27 X Y :=
  Classical.choose_spec (theorem_110 X Y)

/-- Theorem 115. A concrete integer exceeding the relevant cross product
gives an Archimedean bound while remaining in the positive domain. -/
theorem theorem_115 (X Y : Rational) :
    ∃ z : Natural, definition_18 (definition_24 (definition_26 z) X) Y := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  let z := ChapterI.successor (y.1 * x.2)
  refine ⟨z, ?_⟩
  unfold definition_26
  rw [rational_mul_ofFraction, rational_greater_iff]
  change y.1 * (1 * x.2) < (z * x.1) * y.2
  have hp := Nat.le_mul_of_pos_right z.val (x.1 * y.2).positive
  simp only [ChapterI.mul_val] at hp
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.one_val, Nat.one_mul]
  have hz : z.val = y.1.val * x.2.val + 1 := rfl
  rw [Nat.mul_assoc]
  omega
abbrev RationalArchimedeanProperty := theorem_115

namespace Section5

/-- Structural content of the identification paragraph, printed p. 41,
PDF 55, line 59. The inverse laws give a bijection, and the remaining clauses
preserve and reflect comparisons and preserve both operations. This is what
justifies transporting natural-number results to the integer domain. -/
theorem unnumbered_supporting_result_p055_l059_o01 :
    (∀ I, integerOfNatural (integerToNatural I) = I) ∧
    (∀ x, integerToNatural (integerOfNatural x) = x) ∧
    (∀ x y, (definition_18 (definition_26 x) (definition_26 y) ↔ x > y) ∧
      (definition_26 x = definition_26 y ↔ x = y) ∧
      (definition_19 (definition_26 x) (definition_26 y) ↔ x < y)) ∧
    (∀ x y, definition_22 (definition_26 x) (definition_26 y) = definition_26 (x + y) ∧
      definition_24 (definition_26 x) (definition_26 y) = definition_26 (x * y)) := by
  refine ⟨integerToNatural_spec, integerToNatural_ofNatural, ?_, ?_⟩
  · intro x y
    simpa only [definition_26, rational_greater_iff, rational_eq_iff, rational_less_iff]
      using theorem_111 x y
  · intro x y
    simpa only [definition_26, rational_add_ofFraction, rational_mul_ofFraction, rational_eq_iff]
      using theorem_112 x y
abbrev NaturalIntegerStructuralCorrespondence := unnumbered_supporting_result_p055_l059_o01

/-- The uniqueness assertion following Definition 25 (PDF 54, line 22). -/
theorem unnumbered_supporting_result_p054_l022_o01 (I : Integer) :
    UniqueExists (fun x => I = integerOfNatural x) := by
  rcases integer_cases I with ⟨x, hx⟩
  exact ⟨x, hx, fun y hy => integerOfNatural_injective (hy.symm.trans hx)⟩
abbrev IntegerHasUniqueNaturalRepresentative := unnumbered_supporting_result_p054_l022_o01

/-- Conversely, each natural belongs to exactly one integer class. -/
theorem unnumbered_supporting_result_p054_l022_o02 (x : Natural) :
    UniqueExists (fun I : Integer => I.val.val (x, 1)) := by
  refine ⟨integerOfNatural x, theorem_37 (x, 1), ?_⟩
  intro I hi
  exact Subtype.ext ((rational_member_iff I.val (x, 1)).mp hi)
abbrev NaturalDeterminesUniqueInteger := unnumbered_supporting_result_p054_l022_o02

/-- Preliminary remark to Theorem 112 (PDF 54, line 31). -/
theorem unnumbered_supporting_result_p054_l031_o01 (I J : Integer) :
    definition_25 (definition_22 I.val J.val) ∧ definition_25 (definition_24 I.val J.val) := by
  rcases integer_cases I with ⟨x, rfl⟩
  rcases integer_cases J with ⟨y, rfl⟩
  change definition_25 (definition_22 (rationalOfFraction (x, 1)) (rationalOfFraction (y, 1))) ∧
    definition_25 (definition_24 (rationalOfFraction (x, 1)) (rationalOfFraction (y, 1)))
  rw [rational_add_ofFraction, rational_mul_ofFraction]
  exact ⟨⟨x + y, theorem_38 (theorem_112 x y).1⟩,
    ⟨x * y, theorem_38 (theorem_112 x y).2⟩⟩
abbrev IntegerAdditionAndMultiplicationAreClosed := unnumbered_supporting_result_p054_l031_o01

/-- The example after Definition 26 (PDF 56, line 14). -/
theorem unnumbered_supporting_result_p056_l014_o01 (X : Rational) :
    definition_24 X (definition_26 1) = X := by
  rcases rational_cases X with ⟨x, rfl⟩
  unfold definition_26
  rw [rational_mul_ofFraction, rational_eq_iff]
  apply ChapterI.natural_ext
  simp only [definition_15, ChapterI.mul_val, ChapterI.one_val, Nat.mul_one]
abbrev RationalMultiplicationByOne := unnumbered_supporting_result_p056_l014_o01

/-- The two meanings of x/y agree (PDF 56, line 41). -/
theorem unnumbered_supporting_result_p056_l041_o01 (x y : Natural) :
    definition_27 (definition_26 x) (definition_26 y) = rationalOfFraction (x, y) :=
  ((rational_division_spec (definition_26 x) (definition_26 y)).2 _
    (theorem_114 x y _ rfl)).symm
abbrev IntegerQuotientAgreesWithFractionClass := unnumbered_supporting_result_p056_l041_o01

/-- Every positive rational is a quotient of positive integers (PDF 56, line 47). -/
theorem unnumbered_supporting_result_p056_l047_o01 (X : Rational) :
    ∃ x y : Natural, X = definition_27 (definition_26 x) (definition_26 y) := by
  rcases rational_cases X with ⟨⟨x, y⟩, rfl⟩
  exact ⟨x, y, (IntegerQuotientAgreesWithFractionClass x y).symm⟩
abbrev EveryRationalIsAnIntegerQuotient := unnumbered_supporting_result_p056_l047_o01

end Section5

end Landau.FoundationsOfAnalysis.ChapterII
