import Landau.FoundationsOfAnalysis.ChapterII.Integers

/-!
# Cuts of positive rational numbers

Source: SRC-000372, Chapter III §1, printed pp. 43–44 (PDF 57–58).
The lower class is a predicate on the positive rational classes of Chapter II.
Definition 28 retains the original separation and no-greatest-member conditions;
the equivalent construction criterion is proved separately.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19

namespace Section1

/-- The parenthetical definition inside Definition 28 (PDF 57, line 19). -/
def unnumbered_definition_p057_l019_o01 (A : Rational → Prop) (X : Rational) : Prop :=
  A X ∧ ∀ Y, A Y → Y ≠ X → Y <ᵣ X
abbrev GreatestElement := unnumbered_definition_p057_l019_o01

end Section1

/-- Definition 28: nonempty, proper, separated, and without a greatest member. -/
def definition_28 (A : Rational → Prop) : Prop :=
  (∃ X, A X) ∧ (∃ X, ¬ A X) ∧
  (∀ X Y, A X → ¬ A Y → X <ᵣ Y) ∧ ¬ ∃ X, Section1.GreatestElement A X
abbrev IsCut := definition_28

def Cut := {A : Rational → Prop // definition_28 A}

namespace Section1

def unnumbered_definition_p057_l022_o01 (ξ : Cut) : Rational → Prop := ξ.val
abbrev LowerClass := unnumbered_definition_p057_l022_o01

def unnumbered_definition_p057_l023_o01 (ξ : Cut) : Rational → Prop := fun X => ¬ ξ.val X
abbrev UpperClass := unnumbered_definition_p057_l023_o01

def unnumbered_definition_p057_l025_o01 (ξ : Cut) (X : Rational) : Prop := LowerClass ξ X
abbrev LowerNumber := unnumbered_definition_p057_l025_o01

def unnumbered_definition_p057_l025_o02 (ξ : Cut) (X : Rational) : Prop := UpperClass ξ X
abbrev UpperNumber := unnumbered_definition_p057_l025_o02

end Section1

/-- Definition 29 uses equality of the lower classes. -/
def definition_29 (ξ η : Cut) : Prop := ξ = η
abbrev CutEquality := definition_29

def cut_inequality (ξ η : Cut) : Prop := ¬ definition_29 ξ η

theorem cut_equality_is_extensional (ξ η : Cut) :
    definition_29 ξ η ↔ ∀ X, Section1.LowerNumber ξ X ↔ Section1.LowerNumber η X := by
  constructor
  · intro h X
    change ξ = η at h
    rw [h]
  · intro h
    exact Subtype.ext (funext fun X => propext (h X))

theorem theorem_116 (ξ : Cut) : definition_29 ξ ξ := rfl
abbrev CutEqualityIsReflexive := theorem_116

theorem theorem_117 {ξ η : Cut} (h : definition_29 ξ η) : definition_29 η ξ := h.symm
abbrev CutEqualityIsSymmetric := @theorem_117

theorem theorem_118 {ξ η ζ : Cut} (hξη : definition_29 ξ η)
    (hηζ : definition_29 η ζ) : definition_29 ξ ζ := hξη.trans hηζ
abbrev CutEqualityIsTransitive := @theorem_118

theorem theorem_119 (ξ : Cut) {X X₁ : Rational} (hX : Section1.UpperNumber ξ X)
    (h : ChapterII.definition_18 X₁ X) : Section1.UpperNumber ξ X₁ := by
  intro hX₁
  have opposite := ξ.property.2.2.1 X₁ X hX₁ hX
  exact (ChapterII.theorem_81 X₁ X).2.2.2 ⟨h, opposite⟩
abbrev UpperNumbersAreUpwardClosed := theorem_119

theorem theorem_120 (ξ : Cut) {X X₁ : Rational} (hX : Section1.LowerNumber ξ X)
    (h : X₁ <ᵣ X) : Section1.LowerNumber ξ X₁ := by
  classical
  by_cases hX₁ : ξ.val X₁
  · exact hX₁
  · have opposite := ξ.property.2.2.1 X X₁ hX hX₁
    exact False.elim ((ChapterII.theorem_81 X₁ X).2.2.2
      ⟨ChapterII.theorem_83 opposite, h⟩)
abbrev LowerNumbersAreDownwardClosed := theorem_120

namespace Section1

/-- The alternative construction criterion after Theorem 120 (PDF 58, line 19). -/
theorem unnumbered_supporting_result_p058_l019_o02 (A : Rational → Prop) :
    (∀ X Y, A X → ¬ A Y → X <ᵣ Y) ↔
      (∀ X Y, A X → Y <ᵣ X → A Y) := by
  classical
  constructor
  · intro separated X Y hX hYX
    by_cases hY : A Y
    · exact hY
    · exact False.elim ((ChapterII.theorem_81 X Y).2.2.2
        ⟨ChapterII.theorem_83 hYX, separated X Y hX hY⟩)
  · intro down X Y hX hY
    rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
    · exact False.elim (hY (he ▸ hX))
    · exact False.elim (hY (down X Y hX (ChapterII.theorem_82 hg)))
    · exact hl
abbrev SeparationIffDownwardClosure := unnumbered_supporting_result_p058_l019_o02

/-- The full construction criterion in the same paragraph. Unlike the preceding
equivalence, this also requires nonemptiness, properness, and no greatest member. -/
theorem unnumbered_supporting_result_p058_l019_o01 (A : Rational → Prop) :
    definition_28 A ↔
      (∃ X, A X) ∧ (∃ X, ¬ A X) ∧
      (∀ X Y, A X → Y <ᵣ X → A Y) ∧
      (∀ X, A X → ∃ Y, A Y ∧ X <ᵣ Y) := by
  classical
  constructor
  · intro hA
    refine ⟨hA.1, hA.2.1, ?_, ?_⟩
    · intro X Y hX hYX
      exact theorem_120 ⟨A, hA⟩ hX hYX
    · intro X hX
      by_cases larger : ∃ Y, A Y ∧ X <ᵣ Y
      · exact larger
      · apply False.elim
        apply hA.2.2.2
        refine ⟨X, hX, ?_⟩
        intro Y hY hne
        rcases (ChapterII.theorem_81 Y X).1 with he | hg | hl
        · exact False.elim (hne he)
        · exact False.elim (larger ⟨Y, hY, ChapterII.theorem_82 hg⟩)
        · exact hl
  · rintro ⟨nonempty, proper, down, larger⟩
    refine ⟨nonempty, proper, ?_, ?_⟩
    · intro X Y hX hY
      rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
      · exact False.elim (hY (he ▸ hX))
      · exact False.elim (hY (down X Y hX (ChapterII.theorem_82 hg)))
      · exact hl
    · rintro ⟨X, hX, greatest⟩
      rcases larger X hX with ⟨Y, hY, hXY⟩
      have hne : Y ≠ X := by
        intro he
        have hx := he ▸ hXY
        exact (ChapterII.theorem_81 X X).2.2.1 ⟨rfl, hx⟩
      exact (ChapterII.theorem_81 X Y).2.2.2
        ⟨ChapterII.theorem_83 (greatest Y hY hne), hXY⟩
abbrev CutCharacterization := unnumbered_supporting_result_p058_l019_o01

end Section1

end Landau.FoundationsOfAnalysis.ChapterIII
