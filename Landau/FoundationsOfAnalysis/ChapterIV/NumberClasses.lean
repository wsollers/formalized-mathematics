import Landau.FoundationsOfAnalysis.ChapterIV.Order

/-!
# Rational, irrational, and integral signed numbers

Source: SRC-000372, Chapter IV §2, printed pp. 73–74 (PDF 87–88).
Definitions 49–51 extend the existing positive classifications to zero and
negative numbers. We retain the positive cases in these total predicates.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV

def definition_49 : RealNumber → Prop
  | .positive ξ => ChapterIII.definition_39 ξ
  | .zero => True
  | .negative ξ => ChapterIII.definition_39 ξ
abbrev IsRationalReal := definition_49

def definition_50 (Ξ : RealNumber) : Prop := ¬definition_49 Ξ
abbrev IsIrrationalReal := definition_50

def definition_51 : RealNumber → Prop
  | .positive ξ => ChapterIII.definition_40 ξ
  | .zero => True
  | .negative ξ => ChapterIII.definition_40 ξ
abbrev IsIntegralReal := definition_51

namespace Section2

/-- The positive and negative irrational translates in the parenthesis following
Definition 50. The addition here is the already constructed positive cut sum. -/
theorem unnumbered_supporting_result_p087_l053_o01
    (ξ : ChapterIII.Cut) (hξ : ChapterIII.definition_42 ξ) (X : ChapterII.Rational) :
    definition_50 (.positive (ChapterIII.definition_34 ξ (ChapterIII.definition_41 X))) ∧
    definition_50 (.negative (ChapterIII.definition_34 ξ (ChapterIII.definition_41 X))) := by
  have hi : ChapterIII.definition_42
      (ChapterIII.definition_34 ξ (ChapterIII.definition_41 X)) := by
    rintro ⟨Y, he⟩
    have hg : ChapterIII.definition_30 (ChapterIII.definition_37 Y)
        (ChapterIII.definition_37 X) := by
      rw [← he, ChapterIII.theorem_130]
      exact ChapterIII.theorem_133 _ _
    have hYX := (ChapterIII.theorem_154 Y X).1.mpr hg
    let D := ChapterII.definition_23 Y X hYX
    have hsum : ChapterIII.definition_34 (ChapterIII.definition_37 D)
        (ChapterIII.definition_37 X) = ChapterIII.definition_37 Y := by
      rw [← ChapterIII.rationalCut_add, ChapterII.theorem_92]
      exact congrArg ChapterIII.definition_37 (ChapterII.rational_subtraction_spec Y X hYX).1
    apply hξ
    exact ⟨D, (ChapterIII.theorem_136 ξ (ChapterIII.definition_37 D)
      (ChapterIII.definition_37 X)).2.1 (he.trans hsum.symm)⟩
  exact ⟨hi, hi⟩
abbrev RationalTranslatesGivePositiveAndNegativeIrrationals :=
  unnumbered_supporting_result_p087_l053_o01

end Section2

theorem theorem_174 {Ξ : RealNumber} (h : definition_51 Ξ) : definition_49 Ξ := by
  cases Ξ with
  | zero => trivial
  | positive ξ =>
    rcases h with ⟨x, hx⟩
    exact ⟨ChapterII.definition_26 x, hx⟩
  | negative ξ =>
    rcases h with ⟨x, hx⟩
    exact ⟨ChapterII.definition_26 x, hx⟩
abbrev EveryRealIntegerIsRational := @theorem_174

end Landau.FoundationsOfAnalysis.ChapterIV
