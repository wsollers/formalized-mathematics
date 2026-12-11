import Landau.FoundationsOfAnalysis.ChapterIV.AdditionLaws

/-!
# Supporting assertions in signed addition

SRC-000372, Chapter IV §3, printed pp. 76–79 (PDF 90–93).
These assertions justify the extension of negation, substitution of a negative
variable for an arbitrary real, and the rearrangement of four positive summands.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterIV.Section3

/-- Total negation agrees with the negative copy introduced in Definition 43. -/
theorem unnumbered_supporting_result_p090_l041_o01 (ξ : ChapterIII.Cut) :
    definition_53 (.positive ξ) = .negative ξ := rfl
abbrev RealNegationAgreesWithNegativeCopy := unnumbered_supporting_result_p090_l041_o01

/-- A negated variable still ranges over every real number. -/
theorem unnumbered_supporting_result_p092_l027_o01 (Ξ : RealNumber) :
    ∃ Η, definition_53 Η = Ξ :=
  ⟨definition_53 Ξ, theorem_177 Ξ⟩
abbrev RealNegationIsSurjective := unnumbered_supporting_result_p092_l027_o01

local infixl:65 " +𝚌 " => ChapterIII.definition_34

/-- The general four-summand rearrangement in the positive case of Theorem 185. -/
theorem unnumbered_supporting_result_p093_l058_o01 (α β γ δ : ChapterIII.Cut) :
    (α +𝚌 β) +𝚌 (γ +𝚌 δ) = (γ +𝚌 α) +𝚌 (β +𝚌 δ) := by
  simp only [ChapterIII.theorem_130, cut_add_left_comm]
abbrev PositiveFourSummandRearrangement := unnumbered_supporting_result_p093_l058_o01

end Landau.FoundationsOfAnalysis.ChapterIV.Section3
