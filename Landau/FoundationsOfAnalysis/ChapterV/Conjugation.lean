import Landau.FoundationsOfAnalysis.ChapterV.QuotientLaws

/-!
# Complex conjugates

Source: SRC-000372, Chapter V §6, printed pp. 106–107 (PDF 120–121).
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

def definition_65 (x : ComplexNumber) : ComplexNumber := (x.1, ChapterIV.definition_53 x.2)
abbrev ComplexConjugate := definition_65

theorem theorem_257 (x : ComplexNumber) : definition_65 (definition_65 x) = x :=
  Prod.ext rfl (ChapterIV.theorem_177 x.2)
abbrev ComplexConjugationIsInvolutive := theorem_257

theorem theorem_258 (x : ComplexNumber) : definition_65 x = definition_58 ↔ x = definition_58 := by
  constructor
  · intro h
    calc
      x = definition_65 (definition_65 x) := (theorem_257 x).symm
      _ = definition_65 definition_58 := congrArg definition_65 h
      _ = definition_58 := rfl
  · rintro rfl
    rfl
abbrev ComplexConjugateIsZeroExactlyWhenZero := theorem_258

theorem theorem_259 (x : ComplexNumber) :
    definition_65 x = x ↔ ∃ Ξ : ChapterIV.RealNumber, x = (Ξ, .zero) := by
  constructor
  · intro h
    have hs : ChapterIV.definition_53 x.2 = x.2 := congrArg Prod.snd h
    have hz : x.2 = ChapterIV.definition_43.zero := by
      cases he : x.2 with
      | zero => rfl
      | positive ξ => rw [he] at hs; cases hs
      | negative ξ => rw [he] at hs; cases hs
    exact ⟨x.1, Prod.ext rfl hz⟩
  · rintro ⟨Ξ, rfl⟩
    rfl
abbrev ComplexConjugationFixesExactlyRealPairs := theorem_259

theorem theorem_260 (x y : ComplexNumber) :
    definition_65 (definition_60 x y) = definition_60 (definition_65 x) (definition_65 y) :=
  Prod.ext rfl (ChapterIV.theorem_180 x.2 y.2)
abbrev ComplexConjugationPreservesAddition := theorem_260

theorem theorem_261 (x y : ComplexNumber) :
    definition_65 (definition_63 x y) = definition_63 (definition_65 x) (definition_65 y) := by
  apply Prod.ext
  · simp only [definition_63, definition_65, ChapterIV.theorem_198]
  · simp only [definition_63, definition_65, ChapterIV.theorem_180,
      ChapterIV.real_neg_mul, (ChapterIV.theorem_197 _ _).2]
abbrev ComplexConjugationPreservesMultiplication := theorem_261

theorem theorem_262 (x y : ComplexNumber) :
    definition_65 (definition_61 x y) = definition_61 (definition_65 x) (definition_65 y) := by
  apply (theorem_212 _ _).2
  rw [← theorem_260, theorem_209]
  exact congrArg definition_65 (theorem_230 x y)
abbrev ComplexConjugationPreservesSubtraction := theorem_262

theorem theorem_263 (x y : ComplexNumber) (hy : y ≠ definition_58) :
    definition_65 (definition_64 x y hy) =
      definition_64 (definition_65 x) (definition_65 y) (fun h => hy ((theorem_258 y).mp h)) := by
  apply (complex_division_spec _ _ _).2
  rw [← theorem_261, (complex_division_spec x y hy).1]
abbrev ComplexConjugationPreservesDivision := theorem_263

end Landau.FoundationsOfAnalysis.ChapterV
