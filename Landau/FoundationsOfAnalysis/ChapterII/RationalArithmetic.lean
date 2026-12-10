import Landau.FoundationsOfAnalysis.ChapterII.RationalOrder

/-!
# Arithmetic of rational classes

Source: SRC-000372, Chapter II §5, printed pp. 37–39 (PDF 51–53).
Operations are defined as classes of results from member fractions. Their
well-definedness follows from the previously proved fraction equivalence laws.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

local infix:50 " ∼ " => definition_8
local infix:50 " >ᵣ " => definition_18
local infix:50 " <ᵣ " => definition_19
local infix:50 " ≥ᵣ " => definition_20
local infix:50 " ≤ᵣ " => definition_21

/-- Lift an operation known to respect fraction equivalence. The output set
contains all fractions equivalent to a result from any pair of members. -/
def rationalLiftBinary (op : Fraction → Fraction → Fraction)
    (respects : ∀ {a b c d}, a ∼ b → c ∼ d → op a c ∼ op b d)
    (X Y : Rational) : Rational :=
  ⟨fun f => ∃ a b, X.val a ∧ Y.val b ∧ f ∼ op a b, by
    rcases rational_cases X with ⟨x, rfl⟩
    rcases rational_cases Y with ⟨y, rfl⟩
    refine ⟨op x y, funext fun f => propext ?_⟩
    constructor
    · rintro ⟨a, b, ha, hb, hf⟩
      exact theorem_39 hf (respects ha hb)
    · intro hf
      exact ⟨x, y, theorem_37 x, theorem_37 y, hf⟩⟩

theorem rationalLiftBinary_ofFraction (op : Fraction → Fraction → Fraction)
    (respects : ∀ {a b c d}, a ∼ b → c ∼ d → op a c ∼ op b d)
    (x y : Fraction) :
    rationalLiftBinary op respects (rationalOfFraction x) (rationalOfFraction y) =
      rationalOfFraction (op x y) := by
  apply Subtype.ext
  funext f
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hf⟩
    exact theorem_39 hf (respects ha hb)
  · intro hf
    exact ⟨x, y, theorem_37 x, theorem_37 y, hf⟩

/-- Definition 22, printed p. 37 (PDF 51). -/
def definition_22 : Rational → Rational → Rational := rationalLiftBinary definition_13 theorem_56
abbrev RationalAddition := definition_22

local infixl:65 " +ᵣ " => definition_22

theorem rational_add_ofFraction (x y : Fraction) :
    (rationalOfFraction x +ᵣ rationalOfFraction y) = rationalOfFraction (definition_13 x y) :=
  rationalLiftBinary_ofFraction definition_13 theorem_56 x y

theorem theorem_92 (X Y : Rational) :
    (X +ᵣ Y) = (Y +ᵣ X) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  simpa only [rational_add_ofFraction, rational_eq_iff]
    using (@theorem_58 x y)
abbrev RationalAdditionIsCommutative := theorem_92

theorem theorem_93 (X Y Z : Rational) :
    ((X +ᵣ Y) +ᵣ Z) = (X +ᵣ (Y +ᵣ Z)) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_add_ofFraction, rational_eq_iff]
    using (@theorem_59 x y z)
abbrev RationalAdditionIsAssociative := theorem_93

theorem theorem_94 (X Y : Rational) :
    (X +ᵣ Y) >ᵣ X := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  simpa only [rational_add_ofFraction, rational_greater_iff]
    using (@theorem_60 x y)
abbrev RationalSumExceedsFirstSummand := theorem_94

theorem theorem_95 (X Y Z : Rational) :
    X >ᵣ Y → (X +ᵣ Z) >ᵣ (Y +ᵣ Z) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_add_ofFraction, rational_greater_iff]
    using (@theorem_61 x y z)
abbrev RationalAdditionPreservesStrictOrder := theorem_95

theorem theorem_96 (X Y Z : Rational) :
    (X >ᵣ Y → (X +ᵣ Z) >ᵣ (Y +ᵣ Z)) ∧
    (X = Y → (X +ᵣ Z) = (Y +ᵣ Z)) ∧
    (X <ᵣ Y → (X +ᵣ Z) <ᵣ (Y +ᵣ Z)) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_add_ofFraction, rational_eq_iff, rational_greater_iff, rational_less_iff]
    using (@theorem_62 x y z)
abbrev RationalAdditionPreservesComparison := theorem_96

theorem theorem_97 (X Y Z : Rational) :
    ((X +ᵣ Z) >ᵣ (Y +ᵣ Z) → X >ᵣ Y) ∧
    ((X +ᵣ Z) = (Y +ᵣ Z) → X = Y) ∧
    ((X +ᵣ Z) <ᵣ (Y +ᵣ Z) → X <ᵣ Y) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_add_ofFraction, rational_eq_iff, rational_greater_iff, rational_less_iff]
    using (@theorem_63 x y z)
abbrev RationalAdditionReflectsComparison := theorem_97

theorem theorem_98 (X Y Z U : Rational) :
    X >ᵣ Y → Z >ᵣ U → (X +ᵣ Z) >ᵣ (Y +ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [rational_add_ofFraction, rational_greater_iff]
    using (@theorem_64 x y z u)
abbrev RationalAdditionPreservesTwoStrictInequalities := theorem_98

theorem theorem_99 (X Y Z U : Rational) :
    ((X ≥ᵣ Y ∧ Z >ᵣ U) ∨ (X >ᵣ Y ∧ Z ≥ᵣ U)) →
    (X +ᵣ Z) >ᵣ (Y +ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [definition_20, rational_add_ofFraction, rational_eq_iff, rational_greater_iff, definition_11]
    using (@theorem_65 x y z u)
abbrev RationalAdditionPreservesMixedInequalities := theorem_99

theorem theorem_100 (X Y Z U : Rational) :
    X ≥ᵣ Y → Z ≥ᵣ U → (X +ᵣ Z) ≥ᵣ (Y +ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [definition_20, rational_add_ofFraction, rational_eq_iff, rational_greater_iff, definition_11]
    using (@theorem_66 x y z u)
abbrev RationalAdditionPreservesNonStrictOrder := theorem_100

/-- Theorem 101: uniqueness of classes, rather than of fraction representatives. -/
theorem theorem_101 {X Y : Rational} (h : X >ᵣ Y) :
    UniqueExists (fun U => (Y +ᵣ U) = X) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases theorem_67 ((rational_greater_iff x y).mp h) with ⟨⟨u, hu⟩, unique⟩
  refine ⟨rationalOfFraction u, ?_, ?_⟩
  · exact (rational_add_ofFraction y u).trans ((rational_eq_iff _ _).mpr hu)
  · intro V hv
    rcases rational_cases V with ⟨v, rfl⟩
    rw [rational_add_ofFraction, rational_eq_iff] at hv
    exact (rational_eq_iff v u).mpr (unique v u hv hu)
abbrev RationalSubtractionExistsAndIsUnique := @theorem_101

/-- Definition 23 names the unique positive rational solution. Classical choice
selects the already-proved unique class; it introduces no new mathematical axiom. -/
noncomputable def definition_23 (X Y : Rational) (h : X >ᵣ Y) : Rational :=
  Classical.choose (theorem_101 h)
noncomputable abbrev RationalSubtraction := definition_23

theorem rational_subtraction_spec (X Y : Rational) (h : X >ᵣ Y) :
    (Y +ᵣ definition_23 X Y h) = X ∧
    ∀ V, (Y +ᵣ V) = X → V = definition_23 X Y h :=
  Classical.choose_spec (theorem_101 h)

/-- Definition 24, printed p. 38 (PDF 52). -/
def definition_24 : Rational → Rational → Rational := rationalLiftBinary definition_15 theorem_68
abbrev RationalMultiplication := definition_24

local infixl:70 " *ᵣ " => definition_24

theorem rational_mul_ofFraction (x y : Fraction) :
    (rationalOfFraction x *ᵣ rationalOfFraction y) = rationalOfFraction (definition_15 x y) :=
  rationalLiftBinary_ofFraction definition_15 theorem_68 x y

theorem theorem_102 (X Y : Rational) :
    (X *ᵣ Y) = (Y *ᵣ X) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  simpa only [rational_mul_ofFraction, rational_eq_iff]
    using (@theorem_69 x y)
abbrev RationalMultiplicationIsCommutative := theorem_102

theorem theorem_103 (X Y Z : Rational) :
    ((X *ᵣ Y) *ᵣ Z) = (X *ᵣ (Y *ᵣ Z)) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_mul_ofFraction, rational_eq_iff]
    using (@theorem_70 x y z)
abbrev RationalMultiplicationIsAssociative := theorem_103

theorem theorem_104 (X Y Z : Rational) :
    (X *ᵣ (Y +ᵣ Z)) = ((X *ᵣ Y) +ᵣ (X *ᵣ Z)) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_mul_ofFraction, rational_add_ofFraction, rational_eq_iff]
    using (@theorem_71 x y z)
abbrev RationalMultiplicationDistributesOverAddition := theorem_104

theorem theorem_105 (X Y Z : Rational) :
    (X >ᵣ Y → (X *ᵣ Z) >ᵣ (Y *ᵣ Z)) ∧
    (X = Y → (X *ᵣ Z) = (Y *ᵣ Z)) ∧
    (X <ᵣ Y → (X *ᵣ Z) <ᵣ (Y *ᵣ Z)) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_mul_ofFraction, rational_eq_iff, rational_greater_iff, rational_less_iff]
    using (@theorem_72 x y z)
abbrev RationalMultiplicationPreservesComparison := theorem_105

theorem theorem_106 (X Y Z : Rational) :
    ((X *ᵣ Z) >ᵣ (Y *ᵣ Z) → X >ᵣ Y) ∧
    ((X *ᵣ Z) = (Y *ᵣ Z) → X = Y) ∧
    ((X *ᵣ Z) <ᵣ (Y *ᵣ Z) → X <ᵣ Y) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  simpa only [rational_mul_ofFraction, rational_eq_iff, rational_greater_iff, rational_less_iff]
    using (@theorem_73 x y z)
abbrev RationalMultiplicationReflectsComparison := theorem_106

theorem theorem_107 (X Y Z U : Rational) :
    X >ᵣ Y → Z >ᵣ U → (X *ᵣ Z) >ᵣ (Y *ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [rational_mul_ofFraction, rational_greater_iff]
    using (@theorem_74 x y z u)
abbrev RationalMultiplicationPreservesTwoStrictInequalities := theorem_107

theorem theorem_108 (X Y Z U : Rational) :
    ((X ≥ᵣ Y ∧ Z >ᵣ U) ∨ (X >ᵣ Y ∧ Z ≥ᵣ U)) →
    (X *ᵣ Z) >ᵣ (Y *ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [definition_20, rational_mul_ofFraction, rational_eq_iff, rational_greater_iff, definition_11]
    using (@theorem_75 x y z u)
abbrev RationalMultiplicationPreservesMixedInequalities := theorem_108

theorem theorem_109 (X Y Z U : Rational) :
    X ≥ᵣ Y → Z ≥ᵣ U → (X *ᵣ Z) ≥ᵣ (Y *ᵣ U) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases rational_cases Z with ⟨z, rfl⟩
  rcases rational_cases U with ⟨u, rfl⟩
  simpa only [definition_20, rational_mul_ofFraction, rational_eq_iff, rational_greater_iff, definition_11]
    using (@theorem_76 x y z u)
abbrev RationalMultiplicationPreservesNonStrictOrder := theorem_109

theorem theorem_110 (X Y : Rational) : UniqueExists (fun U => (Y *ᵣ U) = X) := by
  rcases rational_cases X with ⟨x, rfl⟩
  rcases rational_cases Y with ⟨y, rfl⟩
  rcases theorem_77 x y with ⟨⟨u, hu⟩, unique⟩
  refine ⟨rationalOfFraction u, ?_, ?_⟩
  · exact (rational_mul_ofFraction y u).trans ((rational_eq_iff _ _).mpr hu)
  · intro V hv
    rcases rational_cases V with ⟨v, rfl⟩
    rw [rational_mul_ofFraction, rational_eq_iff] at hv
    exact (rational_eq_iff v u).mpr (unique v u hv hu)
abbrev RationalDivisionExistsAndIsUnique := theorem_110

namespace Section5

/-- Preliminary remark to Theorem 101 (PDF 52, line 44). -/
theorem unnumbered_supporting_result_p052_l044_o01 {X Y : Rational}
    (h : X ≤ᵣ Y) : ¬ ∃ U, (Y +ᵣ U) = X := by
  rintro ⟨U, hU⟩
  have hg := theorem_94 Y U
  rw [hU] at hg
  have ht := theorem_81 X Y
  rcases h with hl | he
  · exact ht.2.2.2 ⟨hg, hl⟩
  · exact ht.2.1 ⟨he, hg⟩
abbrev NonpositiveRationalDifferenceHasNoSolution := @unnumbered_supporting_result_p052_l044_o01

end Section5

end Landau.FoundationsOfAnalysis.ChapterII
