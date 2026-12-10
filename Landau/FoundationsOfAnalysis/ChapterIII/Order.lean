import Landau.FoundationsOfAnalysis.ChapterIII.Cuts

/-!
# Ordering cuts

Source: SRC-000372, Chapter III §2, printed pp. 45–47 (PDF 59–61).
Strict comparisons have the source's explicit lower/upper witness, not an
assumed order on an abstract real-number type.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

/-- Definition 30: a lower number of the first cut is upper for the second. -/
def definition_30 (ξ η : Cut) : Prop := ∃ X, ξ.val X ∧ ¬ η.val X
abbrev CutGreaterThan := definition_30

/-- Definition 31: an upper number of the first cut is lower for the second. -/
def definition_31 (ξ η : Cut) : Prop := ∃ X, ¬ ξ.val X ∧ η.val X
abbrev CutLessThan := definition_31

local infix:50 " >𝚌 " => definition_30
local infix:50 " <𝚌 " => definition_31

theorem theorem_121 {ξ η : Cut} (h : ξ >𝚌 η) : η <𝚌 ξ := by
  rcases h with ⟨X, hξ, hη⟩
  exact ⟨X, hη, hξ⟩
abbrev CutGreaterThanReversesToLessThan := @theorem_121

theorem theorem_122 {ξ η : Cut} (h : ξ <𝚌 η) : η >𝚌 ξ := by
  rcases h with ⟨X, hξ, hη⟩
  exact ⟨X, hη, hξ⟩
abbrev CutLessThanReversesToGreaterThan := @theorem_122

theorem theorem_123 (ξ η : Cut) : ExactlyOneOfThree (ξ = η) (ξ >𝚌 η) (ξ <𝚌 η) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hg : ξ >𝚌 η
    · exact Or.inr (Or.inl hg)
    · by_cases hl : ξ <𝚌 η
      · exact Or.inr (Or.inr hl)
      · apply Or.inl
        apply Subtype.ext
        funext X
        apply propext
        constructor
        · intro hξ
          by_cases hη : η.val X
          · exact hη
          · exact False.elim (hg ⟨X, hξ, hη⟩)
        · intro hη
          by_cases hξ : ξ.val X
          · exact hξ
          · exact False.elim (hl ⟨X, hξ, hη⟩)
  · rintro ⟨he, X, hξ, hη⟩
    exact hη (he ▸ hξ)
  · rintro ⟨he, X, hξ, hη⟩
    exact hξ (he.symm ▸ hη)
  · rintro ⟨⟨X, hξX, hηX⟩, Y, hξY, hηY⟩
    have hXY := ξ.property.2.2.1 X Y hξX hξY
    have hYX := η.property.2.2.1 Y X hηY hηX
    exact (ChapterII.theorem_81 X Y).2.2.2 ⟨ChapterII.theorem_83 hYX, hXY⟩
abbrev CutComparisonTrichotomy := theorem_123

def definition_32 (ξ η : Cut) : Prop := ξ >𝚌 η ∨ ξ = η
abbrev CutGreaterOrEqual := definition_32

def definition_33 (ξ η : Cut) : Prop := ξ <𝚌 η ∨ ξ = η
abbrev CutLessOrEqual := definition_33

local infix:50 " ≥𝚌 " => definition_32
local infix:50 " ≤𝚌 " => definition_33

theorem theorem_124 {ξ η : Cut} (h : ξ ≥𝚌 η) : η ≤𝚌 ξ := by
  rcases h with h | h
  · exact Or.inl (theorem_121 h)
  · exact Or.inr h.symm
abbrev CutGreaterOrEqualReversesToLessOrEqual := @theorem_124

theorem theorem_125 {ξ η : Cut} (h : ξ ≤𝚌 η) : η ≥𝚌 ξ := by
  rcases h with h | h
  · exact Or.inl (theorem_122 h)
  · exact Or.inr h.symm
abbrev CutLessOrEqualReversesToGreaterOrEqual := @theorem_125

theorem theorem_126 {ξ η ζ : Cut} (hξη : ξ <𝚌 η) (hηζ : η <𝚌 ζ) : ξ <𝚌 ζ := by
  rcases hξη with ⟨X, hξX, hηX⟩
  rcases hηζ with ⟨Y, hηY, hζY⟩
  have hXY := η.property.2.2.1 X Y hηX hηY
  exact ⟨Y, theorem_119 ξ hξX (ChapterII.theorem_83 hXY), hζY⟩
abbrev CutStrictOrderIsTransitive := @theorem_126

theorem theorem_127 {ξ η ζ : Cut}
    (h : (ξ ≤𝚌 η ∧ η <𝚌 ζ) ∨ (ξ <𝚌 η ∧ η ≤𝚌 ζ)) : ξ <𝚌 ζ := by
  rcases h with ⟨hξη, hηζ⟩ | ⟨hξη, hηζ⟩
  · rcases hξη with hξη | hξη
    · exact theorem_126 hξη hηζ
    · exact hξη ▸ hηζ
  · rcases hηζ with hηζ | hηζ
    · exact theorem_126 hξη hηζ
    · exact hηζ ▸ hξη
abbrev CutMixedOrderIsTransitive := @theorem_127

theorem theorem_128 {ξ η ζ : Cut} (hξη : ξ ≤𝚌 η) (hηζ : η ≤𝚌 ζ) : ξ ≤𝚌 ζ := by
  rcases hξη with hξη | hξη
  · exact Or.inl (theorem_127 (Or.inr ⟨hξη, hηζ⟩))
  · exact hξη ▸ hηζ
abbrev CutNonStrictOrderIsTransitive := @theorem_128

end Landau.FoundationsOfAnalysis.ChapterIII
