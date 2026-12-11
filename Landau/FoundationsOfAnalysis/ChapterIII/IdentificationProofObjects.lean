import Landau.FoundationsOfAnalysis.ChapterIII.RationalIdentification

/-!
# The identification of rational numbers with rational cuts

Source: SRC-000372, Chapter III §5, printed p. 63 (PDF 77).
The old positive integers are represented by Chapter I's `Natural`, using the
integer correspondence already established in Chapter II. Predicates represent
the sets used in the induction argument. The structural correspondence below
states the bijection and all seven preserved relations/operations explicitly;
it does not postulate a transfer principle or identify distinct Lean types.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII.Section5

open ChapterII (Rational)

/-- The set of all integral cuts, represented as its subtype. -/
def unnumbered_definition_p077_l014_o01 := IntegralCut
abbrev IntegralCutDomain := unnumbered_definition_p077_l014_o01

/-- Pull back a set of integral cuts along the integer embedding. -/
def unnumbered_definition_p077_l039_o01 (M : IntegralCut → Prop)
    (x : ChapterI.Natural) : Prop := M (integralCutOfNatural x)
abbrev IntegralCutInductionPullback := unnumbered_definition_p077_l039_o01

/-- Every rational cut has exactly one old rational representative, and the
embedding preserves and reflects comparison and preserves all four operations.
Subtraction is asserted only on its original strictly positive domain. -/
theorem unnumbered_supporting_result_p077_l043_o01 :
    (∀ ξ : Cut, definition_39 ξ → UniqueExists (fun X : Rational => ξ = definition_37 X)) ∧
    (∀ X Y : Rational,
      (ChapterII.definition_18 X Y ↔ definition_30 (definition_37 X) (definition_37 Y)) ∧
      (X = Y ↔ definition_37 X = definition_37 Y) ∧
      (ChapterII.definition_19 X Y ↔ definition_31 (definition_37 X) (definition_37 Y)) ∧
      definition_37 (ChapterII.definition_22 X Y) =
        definition_34 (definition_37 X) (definition_37 Y) ∧
      (∀ h : ChapterII.definition_18 X Y,
        definition_37 (ChapterII.definition_23 X Y h) =
          definition_35 (definition_37 X) (definition_37 Y) ((theorem_154 X Y).1.mp h)) ∧
      definition_37 (ChapterII.definition_24 X Y) =
        definition_36 (definition_37 X) (definition_37 Y) ∧
      definition_37 (ChapterII.definition_27 X Y) =
        definition_38 (definition_37 X) (definition_37 Y)) := by
  constructor
  · rintro ξ ⟨X, hX⟩
    exact ⟨X, hX, fun Y hY => (theorem_154 Y X).2.1.mpr (hY.symm.trans hX)⟩
  · intro X Y
    exact ⟨(theorem_154 X Y).1, (theorem_154 X Y).2.1,
      (theorem_154 X Y).2.2, (theorem_155 X Y).1,
      (theorem_155 X Y).2.1, (theorem_155 X Y).2.2.1, (theorem_155 X Y).2.2.2⟩
abbrev RationalCutStructuralCorrespondence := unnumbered_supporting_result_p077_l043_o01

end Landau.FoundationsOfAnalysis.ChapterIII.Section5
