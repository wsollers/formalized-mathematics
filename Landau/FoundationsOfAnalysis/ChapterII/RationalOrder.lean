import Landau.FoundationsOfAnalysis.ChapterII.Multiplication

/-!
# Rational numbers as fraction classes

Source: SRC-000372, Chapter II §5, printed pp. 35–37 (PDF 49–51).
These are Landau's positive rational numbers. A class is represented literally
by its membership predicate, together with evidence that it is the class of a
fraction. Equality is extensional; no distinguished representative is stored.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

local infix:50 " ∼ " => definition_8

/-- Definition 16: exactly the sets that are equivalence classes of fractions. -/
def definition_16 := {C : Fraction → Prop // ∃ x, C = Section1.FractionEquivalenceClass x}
abbrev Rational := definition_16

def rationalOfFraction (x : Fraction) : Rational :=
  ⟨Section1.FractionEquivalenceClass x, x, rfl⟩

/-- Every rational is the class of a fraction, without selecting a canonical one. -/
theorem rational_cases (X : Rational) : ∃ x, X = rationalOfFraction x := by
  rcases X.property with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx⟩

theorem rational_eq_iff (x y : Fraction) : rationalOfFraction x = rationalOfFraction y ↔ x ∼ y := by
  constructor
  · intro h
    exact (Section1.EquivalenceIffSameClass x y).mpr (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext ((Section1.EquivalenceIffSameClass x y).mp h)

/-- Definition 17. Subtype equality is precisely equality of the member sets,
as verified by `rational_equality_is_extensional` below. -/
def definition_17 (X Y : Rational) : Prop := X = Y
abbrev RationalEquality := definition_17

/-- The inequality notation also introduced in Definition 17. -/
def rational_inequality (X Y : Rational) : Prop := ¬ definition_17 X Y

theorem rational_equality_is_extensional (X Y : Rational) :
    definition_17 X Y ↔ ∀ f, X.val f ↔ Y.val f := by
  constructor
  · intro h f
    change X = Y at h
    rw [h]
  · intro h
    exact Subtype.ext (funext fun f => propext (h f))

theorem theorem_78 (X : Rational) : definition_17 X X := rfl
abbrev RationalEqualityIsReflexive := theorem_78

theorem theorem_79 {X Y : Rational} (h : definition_17 X Y) : definition_17 Y X := h.symm
abbrev RationalEqualityIsSymmetric := @theorem_79

theorem theorem_80 {X Y Z : Rational} (hXY : definition_17 X Y)
    (hYZ : definition_17 Y Z) : definition_17 X Z := hXY.trans hYZ
abbrev RationalEqualityIsTransitive := @theorem_80

/-- Definition 18 quantifies over members, as in the source. -/
def definition_18 (X Y : Rational) : Prop :=
  ∃ x y, X.val x ∧ Y.val y ∧ definition_9 x y
abbrev RationalGreaterThan := definition_18

/-- Definition 19 likewise uses members of the two classes. -/
def definition_19 (X Y : Rational) : Prop :=
  ∃ x y, X.val x ∧ Y.val y ∧ definition_10 x y
abbrev RationalLessThan := definition_19

local infix:50 " >ᵣ " => definition_18
local infix:50 " <ᵣ " => definition_19

theorem rational_greater_iff (x y : Fraction) :
    rationalOfFraction x >ᵣ rationalOfFraction y ↔ definition_9 x y := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact theorem_44 h ha hb
  · intro h
    exact ⟨x, y, theorem_37 x, theorem_37 y, h⟩

theorem rational_less_iff (x y : Fraction) :
    rationalOfFraction x <ᵣ rationalOfFraction y ↔ definition_10 x y := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact theorem_45 h ha hb
  · intro h
    exact ⟨x, y, theorem_37 x, theorem_37 y, h⟩

theorem theorem_81 (X Y : Rational) : ExactlyOneOfThree (X = Y) (X >ᵣ Y) (X <ᵣ Y) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  simpa only [ExactlyOneOfThree, rational_eq_iff, rational_greater_iff, rational_less_iff]
    using theorem_41 x y
abbrev RationalComparisonTrichotomy := theorem_81

theorem theorem_82 {X Y : Rational} (h : X >ᵣ Y) : Y <ᵣ X := by
  rcases h with ⟨x, y, hx, hy, h⟩
  exact ⟨y, x, hy, hx, theorem_42 h⟩
abbrev RationalGreaterThanReversesToLessThan := @theorem_82

theorem theorem_83 {X Y : Rational} (h : X <ᵣ Y) : Y >ᵣ X := by
  rcases h with ⟨x, y, hx, hy, h⟩
  exact ⟨y, x, hy, hx, theorem_43 h⟩
abbrev RationalLessThanReversesToGreaterThan := @theorem_83

def definition_20 (X Y : Rational) : Prop := X >ᵣ Y ∨ X = Y
abbrev RationalGreaterOrEqual := definition_20

def definition_21 (X Y : Rational) : Prop := X <ᵣ Y ∨ X = Y
abbrev RationalLessOrEqual := definition_21

local infix:50 " ≥ᵣ " => definition_20
local infix:50 " ≤ᵣ " => definition_21

theorem theorem_84 {X Y : Rational} (h : X ≥ᵣ Y) : Y ≤ᵣ X := by
  rcases h with h | h
  · exact Or.inl (theorem_82 h)
  · exact Or.inr h.symm
abbrev RationalGreaterOrEqualReversesToLessOrEqual := @theorem_84

theorem theorem_85 {X Y : Rational} (h : X ≤ᵣ Y) : Y ≥ᵣ X := by
  rcases h with h | h
  · exact Or.inl (theorem_83 h)
  · exact Or.inr h.symm
abbrev RationalLessOrEqualReversesToGreaterOrEqual := @theorem_85

theorem theorem_86 {X Y Z : Rational} (hXY : X <ᵣ Y) (hYZ : Y <ᵣ Z) : X <ᵣ Z := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  exact (rational_less_iff x z).mpr
    (theorem_50 ((rational_less_iff x y).mp hXY) ((rational_less_iff y z).mp hYZ))
abbrev RationalStrictOrderIsTransitive := @theorem_86

theorem theorem_87 {X Y Z : Rational}
    (h : (X ≤ᵣ Y ∧ Y <ᵣ Z) ∨ (X <ᵣ Y ∧ Y ≤ᵣ Z)) : X <ᵣ Z := by
  rcases h with ⟨hXY, hYZ⟩ | ⟨hXY, hYZ⟩
  · rcases hXY with hXY | hXY
    · exact theorem_86 hXY hYZ
    · exact hXY ▸ hYZ
  · rcases hYZ with hYZ | hYZ
    · exact theorem_86 hXY hYZ
    · exact hYZ ▸ hXY
abbrev RationalMixedOrderIsTransitive := @theorem_87

theorem theorem_88 {X Y Z : Rational} (hXY : X ≤ᵣ Y) (hYZ : Y ≤ᵣ Z) : X ≤ᵣ Z := by
  rcases hXY with hXY | hXY
  · exact Or.inl (theorem_87 (Or.inr ⟨hXY, hYZ⟩))
  · exact hXY ▸ hYZ
abbrev RationalNonStrictOrderIsTransitive := @theorem_88

theorem theorem_89 (X : Rational) : ∃ Z, Z >ᵣ X := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases theorem_53 x with ⟨z, hz⟩
  exact ⟨rationalOfFraction z, (rational_greater_iff z x).mpr hz⟩
abbrev LargerRationalExists := theorem_89

theorem theorem_90 (X : Rational) : ∃ Z, Z <ᵣ X := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases theorem_54 x with ⟨z, hz⟩
  exact ⟨rationalOfFraction z, (rational_less_iff z x).mpr hz⟩
abbrev SmallerRationalExists := theorem_90

theorem theorem_91 {X Y : Rational} (h : X <ᵣ Y) : ∃ Z, X <ᵣ Z ∧ Z <ᵣ Y := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases theorem_55 ((rational_less_iff x y).mp h) with ⟨z, hxz, hzy⟩
  exact ⟨rationalOfFraction z, (rational_less_iff x z).mpr hxz, (rational_less_iff z y).mpr hzy⟩
abbrev RationalOrderIsDense := @theorem_91

end Landau.FoundationsOfAnalysis.ChapterII
