import Landau.FoundationsOfAnalysis.ChapterV.CanonicalArithmetic

/-!
# The identification of real and real complex numbers

Source: SRC-000372, Chapter V §10, printed pp. 131–132 (PDF 145–146).
The embedding remains explicit in Lean. Its bijection onto the real complex
subtype and its preserved operations and relations justify the identification;
no transfer axiom or equality between different types is postulated.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV.Section10

open ChapterIV (RealNumber)

/-- The set `[Z]` of positive integral complex numbers (PDF 145, line 42). -/
def unnumbered_definition_p145_l042_o01 := ComplexNatural
abbrev PositiveIntegralComplexDomain := unnumbered_definition_p145_l042_o01

/-- The set pulled back along the natural embedding in the induction proof
of Theorem 299 (PDF 146, lines 24–26). -/
def unnumbered_definition_p146_l024_o01 (M : ComplexNatural → Prop)
    (x : ChapterI.Natural) : Prop := M (complexNaturalOfNatural x)
abbrev ComplexNaturalInductionPullback := unnumbered_definition_p146_l024_o01

/-- The structural correspondence used to identify real numbers with their
complex images (PDF 146, lines 30–42). The six arithmetic clauses are written
out, and comparison is restricted to the real complex subtype. -/
theorem unnumbered_supporting_result_p146_l030_o01 :
    (∀ z : ComplexNumber, IsRealComplex z → UniqueExists (fun Ξ : RealNumber => z = definition_72 Ξ)) ∧
    (∀ Ξ Η : RealNumber,
      (Ξ = Η ↔ definition_72 Ξ = definition_72 Η) ∧
      (ChapterIV.definition_45 Ξ Η ↔ unnumbered_definition_p146_l036_o01
        ⟨definition_72 Ξ, Ξ, rfl⟩ ⟨definition_72 Η, Η, rfl⟩) ∧
      (ChapterIV.definition_46 Ξ Η ↔ unnumbered_definition_p146_l037_o01
        ⟨definition_72 Ξ, Ξ, rfl⟩ ⟨definition_72 Η, Η, rfl⟩) ∧
      definition_72 (ChapterIV.definition_52 Ξ Η) = definition_60 (definition_72 Ξ) (definition_72 Η) ∧
      definition_72 (ChapterIV.definition_54 Ξ Η) = definition_61 (definition_72 Ξ) (definition_72 Η) ∧
      definition_72 (ChapterIV.definition_55 Ξ Η) = definition_63 (definition_72 Ξ) (definition_72 Η) ∧
      (∀ h : Η ≠ .zero, definition_72 (ChapterIV.definition_56 Ξ Η h) =
        definition_64 (definition_72 Ξ) (definition_72 Η) (real_pair_ne_zero Η h)) ∧
      definition_72 (ChapterIV.definition_53 Ξ) = definition_62 (definition_72 Ξ) ∧
      definition_68 (definition_72 Ξ) = ChapterIV.definition_44 Ξ) := by
  constructor
  · rintro z ⟨Ξ, hΞ⟩
    refine ⟨Ξ, hΞ, ?_⟩
    intro Η hΗ
    exact congrArg Prod.fst (hΗ.symm.trans hΞ)
  · intro Ξ Η
    refine ⟨⟨fun h => congrArg definition_72 h, fun h => congrArg Prod.fst h⟩,
      Iff.rfl, Iff.rfl, ?_⟩
    exact theorem_298 Ξ Η
abbrev RealComplexStructuralCorrespondence := unnumbered_supporting_result_p146_l030_o01

end Landau.FoundationsOfAnalysis.ChapterV.Section10
