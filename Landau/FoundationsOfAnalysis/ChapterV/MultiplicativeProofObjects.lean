import Landau.FoundationsOfAnalysis.ChapterV.Division

/-!
# Supporting constructions in complex multiplication

SRC-000372, Chapter V §3, printed pp. 97–99 (PDF 111–113).
The real sum of coordinate squares is strictly positive exactly off complex
zero. It is the named denominator in the source's division construction.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV.Section3

open ChapterIV (RealNumber)
local infixl:65 " +ᵣ " => ChapterIV.definition_52
local infixl:70 " *ᵣ " => ChapterIV.definition_55

/-- The nonzero condition is equivalent to positivity of the sum of squares. -/
theorem unnumbered_supporting_result_p111_l008_o01 (y : ComplexNumber) :
    y ≠ definition_58 ↔ ChapterIV.definition_45 (y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2) .zero := by
  rcases y with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [definition_58, ChapterIV.definition_55,
      ChapterIV.definition_52, ChapterIV.definition_45]
  all_goals intro h; cases h
abbrev NonzeroComplexHasPositiveCoordinateSquareSum := unnumbered_supporting_result_p111_l008_o01

/-- The cyclic rearrangements used to compare the two triple-product expansions. -/
theorem unnumbered_supporting_result_p112_l048_o01 (A B C : RealNumber) :
    RealTripleProduct A B C = RealTripleProduct B C A ∧
    RealTripleSum A B C = RealTripleSum B C A := by
  constructor
  · exact (ChapterIV.theorem_199 A B C).trans (ChapterIV.theorem_194 A (B *ᵣ C))
  · exact (ChapterIV.theorem_186 A B C).trans (ChapterIV.theorem_175 A (B +ᵣ C))
abbrev RealTripleExpressionsAreCyclic := unnumbered_supporting_result_p112_l048_o01

/-- H=H₁H₁+H₂H₂ in the proof of Theorem 229. -/
noncomputable def unnumbered_definition_p113_l046_o01 (y : ComplexNumber) : RealNumber :=
  y.1 *ᵣ y.1 +ᵣ y.2 *ᵣ y.2
noncomputable abbrev ComplexDivisionSquareDenominator := unnumbered_definition_p113_l046_o01

end Landau.FoundationsOfAnalysis.ChapterV.Section3
