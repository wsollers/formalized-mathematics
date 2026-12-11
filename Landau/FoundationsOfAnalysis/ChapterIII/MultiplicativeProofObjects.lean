import Landau.FoundationsOfAnalysis.ChapterIII.Reciprocals

/-!
# Auxiliary constructions in multiplication and reciprocals

SRC-000372, printed pp. 55–59 (PDF 69–73). The maximum chosen in the
distributivity proof and the unit-product factor are defined explicitly.
The reciprocal class excludes a possible least upper number, as in the source.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIII.Section4

open ChapterII (Rational)
local infix:50 " <ᵣ " => ChapterII.definition_19
local infix:50 " ≥ᵣ " => ChapterII.definition_20
local infixl:70 " *ᵣ " => ChapterII.definition_24

/-- X₂ in Theorem 144, PDF 69, line 32: X if X≥X₁, otherwise X₁. -/
noncomputable def unnumbered_definition_p069_l032_o01 (X X₁ : Rational) : Rational := by
  classical
  exact if X ≥ᵣ X₁ then X else X₁
noncomputable abbrev DistributivityCommonLowerNumber := unnumbered_definition_p069_l032_o01

/-- The selected number stays lower and bounds both factors, PDF 69, lines 33–38. -/
theorem unnumbered_supporting_result_p069_l033_o01 (ξ : Cut) (X X₁ : Rational)
    (hX : ξ.val X) (hX₁ : ξ.val X₁) :
    ξ.val (DistributivityCommonLowerNumber X X₁) ∧
      DistributivityCommonLowerNumber X X₁ ≥ᵣ X ∧
      DistributivityCommonLowerNumber X X₁ ≥ᵣ X₁ := by
  classical
  unfold DistributivityCommonLowerNumber unnumbered_definition_p069_l032_o01
  split
  · rename_i h
    exact ⟨hX, Or.inr rfl, h⟩
  · rename_i h
    rcases (ChapterII.theorem_81 X X₁).1 with he | hg | hl
    · exact False.elim (h (Or.inr he))
    · exact False.elim (h (Or.inl hg))
    · exact ⟨hX₁, Or.inl (ChapterII.theorem_83 hl), Or.inr rfl⟩
abbrev CommonLowerNumberBoundsBothFactors := unnumbered_supporting_result_p069_l033_o01

/-- Y=(1/X₁)X in Theorem 151, PDF 71, line 50. -/
noncomputable def unnumbered_definition_p071_l050_o01 (X X₁ : Rational) : Rational :=
  ChapterII.definition_27 (ChapterII.definition_26 1) X₁ *ᵣ X
noncomputable abbrev CutUnitProductFactor := unnumbered_definition_p071_l050_o01

/-- The factor is below one and multiplies back to X, PDF 71, lines 52–59. -/
theorem unnumbered_supporting_result_p071_l052_o01 (X X₁ : Rational) (h : X <ᵣ X₁) :
    CutUnitProductFactor X X₁ <ᵣ ChapterII.definition_26 1 ∧
      X₁ *ᵣ CutUnitProductFactor X X₁ = X := by
  have solve : X₁ *ᵣ CutUnitProductFactor X X₁ = X := by
    unfold CutUnitProductFactor unnumbered_definition_p071_l050_o01
    rw [← ChapterII.theorem_103, (ChapterII.rational_division_spec _ X₁).1,
      ChapterII.theorem_102, ChapterII.Section5.RationalMultiplicationByOne]
  refine ⟨?_, solve⟩
  apply (ChapterII.theorem_106 _ _ X₁).2.2
  rw [ChapterII.theorem_102 (CutUnitProductFactor X X₁) X₁, solve,
    ChapterII.theorem_102 (ChapterII.definition_26 1) X₁,
    ChapterII.Section5.RationalMultiplicationByOne]
  exact h
abbrev CutUnitProductFactorIsBelowOne := unnumbered_supporting_result_p071_l052_o01

/-- The literal class of reciprocals in Theorem 152, PDF 72, line 9. -/
def unnumbered_definition_p072_l009_o01 (ξ : Cut) (D : Rational) : Prop :=
  ∃ X, ¬ ξ.val X ∧ (¬ ∀ V, ¬ ξ.val V → V ≠ X → X <ᵣ V) ∧
    D = ChapterII.definition_27 (ChapterII.definition_26 1) X
abbrev ReciprocalsOfNonleastUpperNumbers := unnumbered_definition_p072_l009_o01

/-- The cut named ν after checking its three properties, PDF 73, line 25. -/
def unnumbered_definition_p073_l025_o01 (ξ : Cut) : Cut :=
  ⟨ReciprocalsOfNonleastUpperNumbers ξ, ReciprocalsOfNonleastUpperNumbersFormCut ξ⟩
abbrev ConstructedReciprocalCut := unnumbered_definition_p073_l025_o01

/-- The product assertion for that specific cut, PDF 73, line 27. -/
theorem unnumbered_supporting_result_p073_l027_o01 (ξ : Cut) :
    definition_36 ξ (ConstructedReciprocalCut ξ) = definition_37 (ChapterII.definition_26 1) := by
  have he : ConstructedReciprocalCut ξ = reciprocalCut ξ := by
    apply Subtype.ext
    funext D
    apply propext
    change ReciprocalsOfNonleastUpperNumbers ξ D ↔ reciprocalLowerClass ξ D
    simp only [ReciprocalsOfNonleastUpperNumbers, unnumbered_definition_p072_l009_o01,
      upper_not_least_iff, reciprocalLowerClass_iff]
  rw [he]
  exact reciprocalCut_product ξ
abbrev ConstructedReciprocalMultipliesToOne := unnumbered_supporting_result_p073_l027_o01

end Landau.FoundationsOfAnalysis.ChapterIII.Section4
