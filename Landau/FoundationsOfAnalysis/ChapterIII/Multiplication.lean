import Landau.FoundationsOfAnalysis.ChapterIII.Subtraction

/-!
# Multiplication of cuts

Source: SRC-000372, Chapter III §4, printed pp. 54–57 (PDF 68–71).
The lower class consists of actual products of two lower numbers.
Downward closure uses positive rational division, preserving the source domain.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infixl:70 " *ᵣ " => ChapterII.definition_24
local infixl:65 " +ᵣ " => ChapterII.definition_22

def productLowerClass (ξ η : Cut) (Z : Rational) : Prop :=
  ∃ X Y, ξ.val X ∧ η.val Y ∧ Z = X *ᵣ Y

/-- Both parts of Theorem 141: the product class is a cut, and products of two upper
numbers do not belong to it. -/
theorem theorem_141 (ξ η : Cut) :
    definition_28 (productLowerClass ξ η) ∧
    (∀ Z, productLowerClass ξ η Z →
      ¬ ∃ U V, ¬ ξ.val U ∧ ¬ η.val V ∧ Z = U *ᵣ V) := by
  have excluded : ∀ Z, productLowerClass ξ η Z →
      ¬ ∃ U V, ¬ ξ.val U ∧ ¬ η.val V ∧ Z = U *ᵣ V := by
    rintro Z ⟨X, Y, hX, hY, hZ⟩ ⟨U, V, hU, hV, hUV⟩
    have hXU := ξ.property.2.2.1 X U hX hU
    have hYV := η.property.2.2.1 Y V hY hV
    have hgt := ChapterII.theorem_107 U X V Y
      (ChapterII.theorem_83 hXU) (ChapterII.theorem_83 hYV)
    exact (ChapterII.theorem_81 (U *ᵣ V) (X *ᵣ Y)).2.1 ⟨hUV.symm.trans hZ, hgt⟩
  refine ⟨(Section1.CutCharacterization _).mpr ?_, excluded⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases ξ.property.1 with ⟨X, hX⟩
    rcases η.property.1 with ⟨Y, hY⟩
    exact ⟨X *ᵣ Y, X, Y, hX, hY, rfl⟩
  · rcases ξ.property.2.1 with ⟨U, hU⟩
    rcases η.property.2.1 with ⟨V, hV⟩
    exact ⟨U *ᵣ V, fun h => excluded _ h ⟨U, V, hU, hV, rfl⟩⟩
  · rintro S Z ⟨X, Y, hX, hY, rfl⟩ hZ
    let T := ChapterII.definition_27 Z X
    have he : X *ᵣ T = Z := (ChapterII.rational_division_spec Z X).1
    have hTY : T <ᵣ Y := by
      apply (ChapterII.theorem_106 T Y X).2.2
      rw [ChapterII.theorem_102 T X, ChapterII.theorem_102 Y X, he]
      exact hZ
    exact ⟨X, T, hX, theorem_120 η hY hTY, he.symm⟩
  · rintro S ⟨X, Y, hX, hY, rfl⟩
    rcases ((Section1.CutCharacterization _).mp ξ.property).2.2.2 X hX with ⟨X₁, hX₁, hXX₁⟩
    exact ⟨X₁ *ᵣ Y, ⟨X₁, Y, hX₁, hY, rfl⟩,
      (ChapterII.theorem_105 X X₁ Y).2.2 hXX₁⟩
abbrev ProductOfLowerNumbersFormsCutAndExcludesUpperProducts := theorem_141

/-- Definition 36 selects exactly the cut proved in Theorem 141. -/
def definition_36 (ξ η : Cut) : Cut := ⟨productLowerClass ξ η, (theorem_141 ξ η).1⟩
abbrev CutMultiplication := definition_36

local infixl:70 " *𝚌 " => definition_36
local infixl:65 " +𝚌 " => definition_34
local infix:50 " >𝚌 " => definition_30
local infix:50 " <𝚌 " => definition_31
local infix:50 " ≥𝚌 " => definition_32

theorem theorem_142 (ξ η : Cut) : (ξ *𝚌 η) = (η *𝚌 ξ) := by
  apply Subtype.ext
  funext Z
  apply propext
  constructor
  · rintro ⟨X, Y, hX, hY, hZ⟩
    exact ⟨Y, X, hY, hX, hZ.trans (ChapterII.theorem_102 X Y)⟩
  · rintro ⟨Y, X, hY, hX, hZ⟩
    exact ⟨X, Y, hX, hY, hZ.trans (ChapterII.theorem_102 Y X)⟩
abbrev CutMultiplicationIsCommutative := theorem_142

theorem theorem_143 (ξ η ζ : Cut) : ((ξ *𝚌 η) *𝚌 ζ) = (ξ *𝚌 (η *𝚌 ζ)) := by
  apply Subtype.ext
  funext W
  apply propext
  constructor
  · rintro ⟨S, Z, ⟨X, Y, hX, hY, rfl⟩, hZ, hW⟩
    exact ⟨X, Y *ᵣ Z, hX, ⟨Y, Z, hY, hZ, rfl⟩,
      hW.trans (ChapterII.theorem_103 X Y Z)⟩
  · rintro ⟨X, S, hX, ⟨Y, Z, hY, hZ, rfl⟩, hW⟩
    exact ⟨X *ᵣ Y, Z, ⟨X, Y, hX, hY, rfl⟩, hZ,
      hW.trans (ChapterII.theorem_103 X Y Z).symm⟩
abbrev CutMultiplicationIsAssociative := theorem_143

/-- Theorem 144. For the reverse inclusion choose the larger of the two
lower factors of ξ, then use downward closure of the product cut. -/
theorem theorem_144 (ξ η ζ : Cut) : (ξ *𝚌 (η +𝚌 ζ)) = ((ξ *𝚌 η) +𝚌 (ξ *𝚌 ζ)) := by
  apply Subtype.ext
  funext W
  apply propext
  constructor
  · rintro ⟨X, S, hX, ⟨Y, Z, hY, hZ, rfl⟩, hW⟩
    exact ⟨X *ᵣ Y, X *ᵣ Z, ⟨X, Y, hX, hY, rfl⟩, ⟨X, Z, hX, hZ, rfl⟩,
      hW.trans (ChapterII.theorem_104 X Y Z)⟩
  · rintro ⟨S, T, ⟨X, Y, hX, hY, rfl⟩, ⟨X₁, Z, hX₁, hZ, rfl⟩, rfl⟩
    rcases (ChapterII.theorem_81 X X₁).1 with he | hg | hl
    · subst X₁
      exact ⟨X, Y +ᵣ Z, hX, ⟨Y, Z, hY, hZ, rfl⟩,
        (ChapterII.theorem_104 X Y Z).symm⟩
    · have hbound : (ξ *𝚌 (η +𝚌 ζ)).val (X *ᵣ (Y +ᵣ Z)) :=
        ⟨X, Y +ᵣ Z, hX, ⟨Y, Z, hY, hZ, rfl⟩, rfl⟩
      apply theorem_120 (ξ *𝚌 (η +𝚌 ζ)) hbound
      rw [ChapterII.theorem_104, ChapterII.theorem_92 (X *ᵣ Y) (X₁ *ᵣ Z),
        ChapterII.theorem_92 (X *ᵣ Y) (X *ᵣ Z)]
      exact (ChapterII.theorem_96 (X₁ *ᵣ Z) (X *ᵣ Z) (X *ᵣ Y)).2.2
        (ChapterII.theorem_82 ((ChapterII.theorem_105 X X₁ Z).1 hg))
    · have hbound : (ξ *𝚌 (η +𝚌 ζ)).val (X₁ *ᵣ (Y +ᵣ Z)) :=
        ⟨X₁, Y +ᵣ Z, hX₁, ⟨Y, Z, hY, hZ, rfl⟩, rfl⟩
      apply theorem_120 (ξ *𝚌 (η +𝚌 ζ)) hbound
      rw [ChapterII.theorem_104]
      exact (ChapterII.theorem_96 (X *ᵣ Y) (X₁ *ᵣ Y) (X₁ *ᵣ Z)).2.2
        ((ChapterII.theorem_105 X X₁ Y).2.2 hl)
abbrev CutMultiplicationDistributesOverAddition := theorem_144

theorem theorem_145 (ξ η ζ : Cut) :
    (ξ >𝚌 η → (ξ *𝚌 ζ) >𝚌 (η *𝚌 ζ)) ∧
    (ξ = η → (ξ *𝚌 ζ) = (η *𝚌 ζ)) ∧
    (ξ <𝚌 η → (ξ *𝚌 ζ) <𝚌 (η *𝚌 ζ)) := by
  have greater (α β : Cut) (h : α >𝚌 β) : (α *𝚌 ζ) >𝚌 (β *𝚌 ζ) := by
    rcases theorem_140 h with ⟨υ, he, _⟩
    rw [← he, theorem_142 (β +𝚌 υ) ζ, theorem_144,
      theorem_142 ζ β, theorem_142 ζ υ]
    exact theorem_133 _ _
  exact ⟨greater ξ η, fun h => congrArg (fun κ => κ *𝚌 ζ) h,
    fun h => theorem_121 (greater η ξ (theorem_122 h))⟩
abbrev CutMultiplicationPreservesComparison := theorem_145

theorem theorem_146 (ξ η ζ : Cut) :
    ((ξ *𝚌 ζ) >𝚌 (η *𝚌 ζ) → ξ >𝚌 η) ∧
    ((ξ *𝚌 ζ) = (η *𝚌 ζ) → ξ = η) ∧
    ((ξ *𝚌 ζ) <𝚌 (η *𝚌 ζ) → ξ <𝚌 η) := by
  have h := theorem_145 ξ η ζ
  have hξη := theorem_123 ξ η
  have hsum := theorem_123 (ξ *𝚌 ζ) (η *𝚌 ζ)
  refine ⟨?_, ?_, ?_⟩
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact False.elim (hsum.2.1 ⟨h.2.1 he, hs⟩)
    · exact hg
    · exact False.elim (hsum.2.2.2 ⟨hs, h.2.2 hl⟩)
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact he
    · exact False.elim (hsum.2.1 ⟨hs, h.1 hg⟩)
    · exact False.elim (hsum.2.2.1 ⟨hs, h.2.2 hl⟩)
  · intro hs
    rcases hξη.1 with he | hg | hl
    · exact False.elim (hsum.2.2.1 ⟨h.2.1 he, hs⟩)
    · exact False.elim (hsum.2.2.2 ⟨h.1 hg, hs⟩)
    · exact hl
abbrev CutMultiplicationReflectsComparison := theorem_146

theorem theorem_147 {ξ η ζ υ : Cut} (hξη : ξ >𝚌 η) (hζυ : ζ >𝚌 υ) :
    (ξ *𝚌 ζ) >𝚌 (η *𝚌 υ) := by
  have h₁ := (theorem_145 ξ η ζ).1 hξη
  have h₂ := (theorem_145 ζ υ η).1 hζυ
  rw [theorem_142 ζ η, theorem_142 υ η] at h₂
  exact theorem_122 (theorem_126 (theorem_121 h₂) (theorem_121 h₁))
abbrev CutMultiplicationPreservesTwoStrictInequalities := @theorem_147

theorem theorem_148 {ξ η ζ υ : Cut}
    (h : (ξ ≥𝚌 η ∧ ζ >𝚌 υ) ∨ (ξ >𝚌 η ∧ ζ ≥𝚌 υ)) :
    (ξ *𝚌 ζ) >𝚌 (η *𝚌 υ) := by
  rcases h with ⟨hξη, hζυ⟩ | ⟨hξη, hζυ⟩
  · rcases hξη with hξη | hξη
    · exact theorem_147 hξη hζυ
    · rw [hξη, theorem_142 η ζ, theorem_142 η υ]
      exact (theorem_145 ζ υ η).1 hζυ
  · rcases hζυ with hζυ | hζυ
    · exact theorem_147 hξη hζυ
    · rw [hζυ]
      exact (theorem_145 ξ η υ).1 hξη
abbrev CutMultiplicationPreservesMixedInequalities := @theorem_148

theorem theorem_149 {ξ η ζ υ : Cut} (hξη : ξ ≥𝚌 η) (hζυ : ζ ≥𝚌 υ) :
    (ξ *𝚌 ζ) ≥𝚌 (η *𝚌 υ) := by
  rcases hξη with hξη | hξη
  · exact Or.inl (theorem_148 (Or.inr ⟨hξη, hζυ⟩))
  · rcases hζυ with hζυ | hζυ
    · exact Or.inl (theorem_148 (Or.inl ⟨Or.inr hξη, hζυ⟩))
    · exact Or.inr (by rw [hξη, hζυ])
abbrev CutMultiplicationPreservesNonStrictOrder := @theorem_149

end Landau.FoundationsOfAnalysis.ChapterIII
