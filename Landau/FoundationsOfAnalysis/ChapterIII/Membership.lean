import Landau.FoundationsOfAnalysis.ChapterIII.RationalIdentification

/-!
# Rational membership and cut order

Source: SRC-000372, Chapter III §5, printed pp. 64–65 (PDF 78–79).
Old rational members and the rational cuts denoted by the same letters in the
book are connected explicitly through Definition 41.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " ≤ᵣ " => ChapterII.definition_21
local infix:50 " >𝚌 " => definition_30
local infix:50 " <𝚌 " => definition_31
local infix:50 " ≥𝚌 " => definition_32
local infixl:70 " *𝚌 " => definition_36
local infixl:70 " *ᵣ " => ChapterII.definition_24

def leastUpperNumber (ξ : Cut) (X : Rational) : Prop :=
  ¬ ξ.val X ∧ ∀ Y, ¬ ξ.val Y → X ≤ᵣ Y

theorem leastUpperNumber_iff (ξ : Cut) (X : Rational) :
    leastUpperNumber ξ X ↔ ξ = definition_41 X := by
  constructor
  · rintro ⟨hX, least⟩
    apply Subtype.ext
    funext Y
    apply propext
    constructor
    · intro hY
      exact ξ.property.2.2.1 Y X hY hX
    · intro hYX
      classical
      by_cases hY : ξ.val Y
      · exact hY
      · rcases least Y hY with hXY | he
        · exact False.elim ((ChapterII.theorem_81 Y X).2.2.2
            ⟨ChapterII.theorem_83 hXY, hYX⟩)
        · exact False.elim ((ChapterII.theorem_81 Y X).2.2.1 ⟨he.symm, hYX⟩)
  · rintro rfl
    refine ⟨fun h => (ChapterII.theorem_81 X X).2.2.1 ⟨rfl, h⟩, ?_⟩
    intro Y hY
    rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
    · exact Or.inr he
    · exact False.elim (hY (ChapterII.theorem_82 hg))
    · exact Or.inl hl

/-- Theorem 157 includes both the existence characterization and identification
of the least upper rational with the represented rational cut. -/
theorem theorem_157 (ξ : Cut) :
    (definition_39 ξ ↔ ∃ X, leastUpperNumber ξ X) ∧
    (∀ X, leastUpperNumber ξ X → ξ = definition_41 X) := by
  refine ⟨⟨?_, ?_⟩, fun X h => (leastUpperNumber_iff ξ X).mp h⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, (leastUpperNumber_iff ξ X).mpr hX⟩
  · rintro ⟨X, hX⟩
    exact ⟨X, (leastUpperNumber_iff ξ X).mp hX⟩
abbrev RationalCutsAreExactlyCutsWithLeastUpperNumber := theorem_157

theorem theorem_158 (ξ : Cut) (X : Rational) :
    (ξ.val X ↔ definition_41 X <𝚌 ξ) ∧
    (¬ ξ.val X ↔ definition_41 X ≥𝚌 ξ) := by
  have lower : ξ.val X ↔ definition_41 X <𝚌 ξ := by
    constructor
    · intro hX
      exact ⟨X, fun h => (ChapterII.theorem_81 X X).2.2.1 ⟨rfl, h⟩, hX⟩
    · rintro ⟨Y, hYX, hY⟩
      rcases (ChapterII.theorem_81 X Y).1 with he | hg | hl
      · exact he.symm ▸ hY
      · exact False.elim (hYX (ChapterII.theorem_82 hg))
      · exact theorem_120 ξ hY hl
  refine ⟨lower, ⟨?_, ?_⟩⟩
  · intro hX
    rcases (theorem_123 (definition_41 X) ξ).1 with he | hg | hl
    · exact Or.inr he
    · exact Or.inl hg
    · exact False.elim (hX (lower.mpr hl))
  · intro h hX
    have hl := lower.mp hX
    rcases h with hg | he
    · exact (theorem_123 _ _).2.2.2 ⟨hg, hl⟩
    · exact (theorem_123 _ _).2.2.1 ⟨he, hl⟩
abbrev RationalMembershipCorrespondsToCutOrder := theorem_158

theorem theorem_159 {ξ η : Cut} (h : ξ <𝚌 η) :
    ∃ Z : Rational, ξ <𝚌 definition_41 Z ∧ definition_41 Z <𝚌 η := by
  rcases h with ⟨X, hξX, hηX⟩
  rcases ((Section1.CutCharacterization _).mp η.property).2.2.2 X hηX with ⟨Z, hZ, hXZ⟩
  exact ⟨Z, ⟨X, hξX, hXZ⟩, (theorem_158 η Z).1.mp hZ⟩
abbrev RationalCutsAreOrderDense := @theorem_159

/-- Theorem 160. Division and rational-cut density provide the two upper
factors directly, avoiding the source's longer product-error estimate. -/
theorem theorem_160 (ξ η : Cut) (Z : Rational) (h : definition_41 Z >𝚌 (ξ *𝚌 η)) :
    ∃ X Y : Rational, Z = X *ᵣ Y ∧ definition_41 X ≥𝚌 ξ ∧ definition_41 Y ≥𝚌 η := by
  let q := definition_38 (definition_41 Z) η
  have he : η *𝚌 q = definition_41 Z := (cut_division_spec (definition_41 Z) η).1
  have hq : q >𝚌 ξ := by
    apply (theorem_146 q ξ η).1
    rw [theorem_142 q η, he]
    exact h
  rcases theorem_159 (theorem_121 hq) with ⟨X, hξX, hXq⟩
  let Y := ChapterII.definition_27 Z X
  have hXY : X *ᵣ Y = Z := (ChapterII.rational_division_spec Z X).1
  have hcutXY : definition_41 Y *𝚌 definition_41 X = definition_41 Z := by
    rw [theorem_142]
    exact (rationalCut_mul X Y).symm.trans (congrArg definition_37 hXY)
  have hηX := (theorem_145 (definition_41 X) q η).2.2 hXq
  rw [theorem_142 q η, he] at hηX
  have hY : definition_41 Y >𝚌 η := by
    apply (theorem_146 (definition_41 Y) η (definition_41 X)).1
    rw [hcutXY, theorem_142 η (definition_41 X)]
    exact theorem_122 hηX
  exact ⟨X, Y, hXY.symm, Or.inl (theorem_122 hξX), Or.inl hY⟩
abbrev RationalAboveProductHasUpperRationalFactors := theorem_160

namespace Section5

/-- The example following Definition 41 (PDF 78, line 13). -/
theorem unnumbered_supporting_result_p078_l013_o01 (ξ : Cut) :
    (ξ *𝚌 definition_38 (definition_41 (ChapterII.definition_26 1)) ξ) =
      definition_41 (ChapterII.definition_26 1) :=
  (cut_division_spec (definition_41 (ChapterII.definition_26 1)) ξ).1
abbrev CutTimesReciprocalEqualsOne := unnumbered_supporting_result_p078_l013_o01

end Section5

end Landau.FoundationsOfAnalysis.ChapterIII
