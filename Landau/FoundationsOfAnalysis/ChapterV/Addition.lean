import Landau.FoundationsOfAnalysis.ChapterV.ComplexNumbers

/-!
# Complex addition, subtraction, and negation

Source: SRC-000372, Chapter V §2, printed pp. 93–95 (PDF 107–109).
All operations are built on the already proved real operations coordinatewise.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

noncomputable def definition_60 (x y : ComplexNumber) : ComplexNumber :=
  (ChapterIV.definition_52 x.1 y.1, ChapterIV.definition_52 x.2 y.2)
noncomputable abbrev ComplexAddition := definition_60

theorem theorem_209 (x y : ComplexNumber) : definition_60 x y = definition_60 y x := by
  apply Prod.ext <;> exact ChapterIV.theorem_175 _ _
abbrev ComplexAdditionIsCommutative := theorem_209

theorem theorem_210 (x : ComplexNumber) : definition_60 x definition_58 = x := by
  apply Prod.ext <;> exact ChapterIV.real_add_zero _
abbrev ComplexAdditionByZero := theorem_210

theorem theorem_211 (x y z : ComplexNumber) :
    definition_60 (definition_60 x y) z = definition_60 x (definition_60 y z) := by
  apply Prod.ext <;> exact ChapterIV.theorem_186 _ _ _
abbrev ComplexAdditionIsAssociative := theorem_211

/-- The unique solution is given explicitly by the two real differences. -/
theorem theorem_212 (x y : ComplexNumber) :
    definition_60 y (ChapterIV.definition_54 x.1 y.1, ChapterIV.definition_54 x.2 y.2) = x ∧
    ∀ u, definition_60 y u = x →
      u = (ChapterIV.definition_54 x.1 y.1, ChapterIV.definition_54 x.2 y.2) := by
  constructor
  · apply Prod.ext <;> exact (ChapterIV.theorem_187 _ _).1
  · intro u hu
    exact Prod.ext ((ChapterIV.theorem_187 _ _).2 u.1 (congrArg Prod.fst hu))
      ((ChapterIV.theorem_187 _ _).2 u.2 (congrArg Prod.snd hu))
abbrev ComplexAdditionHasUniqueDifferenceSolution := theorem_212

noncomputable def definition_61 (x y : ComplexNumber) : ComplexNumber :=
  (ChapterIV.definition_54 x.1 y.1, ChapterIV.definition_54 x.2 y.2)
noncomputable abbrev ComplexSubtraction := definition_61

theorem theorem_213 (x y : ComplexNumber) : definition_61 x y = definition_58 ↔ x = y := by
  constructor
  · intro h
    exact Prod.ext ((ChapterIV.theorem_182 _ _).2.1.mp (congrArg Prod.fst h))
      ((ChapterIV.theorem_182 _ _).2.1.mp (congrArg Prod.snd h))
  · rintro rfl
    apply Prod.ext <;> exact (ChapterIV.theorem_182 _ _).2.1.mpr rfl
abbrev ComplexDifferenceIsZeroExactlyWhenEqual := theorem_213

noncomputable def definition_62 (x : ComplexNumber) : ComplexNumber := definition_61 definition_58 x
noncomputable abbrev ComplexNegation := definition_62

theorem theorem_214 (Ξ₁ Ξ₂ : ChapterIV.RealNumber) :
    definition_62 (Ξ₁, Ξ₂) = (ChapterIV.definition_53 Ξ₁, ChapterIV.definition_53 Ξ₂) := rfl
abbrev ComplexNegationIsComponentwise := theorem_214

theorem theorem_215 (x : ComplexNumber) : definition_62 (definition_62 x) = x := by
  apply Prod.ext <;> exact ChapterIV.theorem_177 _
abbrev ComplexNegationIsInvolutive := theorem_215

theorem theorem_216 (x : ComplexNumber) : definition_60 x (definition_62 x) = definition_58 := by
  apply Prod.ext <;> exact ChapterIV.theorem_179 _
abbrev ComplexPlusItsNegativeIsZero := theorem_216

theorem theorem_217 (x y : ComplexNumber) :
    definition_62 (definition_60 x y) = definition_60 (definition_62 x) (definition_62 y) := by
  apply Prod.ext <;> exact ChapterIV.theorem_180 _ _
abbrev ComplexNegationDistributesOverAddition := theorem_217

theorem theorem_218 (x y : ComplexNumber) : definition_61 x y = definition_60 x (definition_62 y) := rfl
abbrev ComplexSubtractionIsAdditionOfNegative := theorem_218

theorem theorem_219 (x y : ComplexNumber) : definition_62 (definition_61 x y) = definition_61 y x := by
  apply Prod.ext <;> exact ChapterIV.theorem_181 _ _
abbrev NegatingComplexDifferenceReversesOperands := theorem_219

end Landau.FoundationsOfAnalysis.ChapterV
