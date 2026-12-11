import Landau.FoundationsOfAnalysis.ChapterV.Division

/-!
# Complex subtraction identities

Source: SRC-000372, Chapter V §4, printed p. 101 (PDF 115).
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterV

local infixl:65 " +𝚌 " => definition_60
local infixl:65 " -𝚌 " => definition_61

theorem theorem_230 (x y : ComplexNumber) : (x -𝚌 y) +𝚌 y = x := by
  rw [theorem_209]
  exact (theorem_212 x y).1
abbrev ComplexSubtractThenAddCancels := theorem_230

theorem theorem_231 (x y : ComplexNumber) : (x +𝚌 y) -𝚌 y = x := by
  exact ((theorem_212 (x +𝚌 y) y).2 x (theorem_209 y x)).symm
abbrev ComplexAddThenSubtractCancels := theorem_231

theorem theorem_232 (x y : ComplexNumber) : x -𝚌 (x -𝚌 y) = y := by
  exact ((theorem_212 x (x -𝚌 y)).2 y (theorem_230 x y)).symm
abbrev ComplexSubtractingDifferenceRecoversSubtrahend := theorem_232

theorem theorem_233 (x y z : ComplexNumber) : (x -𝚌 y) -𝚌 z = x -𝚌 (y +𝚌 z) := by
  simp only [theorem_218, theorem_217, theorem_211]
abbrev ComplexSuccessiveSubtractionsCombine := theorem_233

theorem theorem_234 (x y z : ComplexNumber) : (x +𝚌 y) -𝚌 z = x +𝚌 (y -𝚌 z) := by
  simp only [theorem_218, theorem_211]
abbrev ComplexSumMinusThirdReassociates := theorem_234

theorem theorem_235 (x y z : ComplexNumber) : (x -𝚌 y) +𝚌 z = x -𝚌 (y -𝚌 z) := by
  simp only [theorem_218, theorem_217, theorem_215, theorem_211]
abbrev ComplexAddingToDifferenceReassociates := theorem_235

theorem theorem_236 (x y z : ComplexNumber) : (x +𝚌 z) -𝚌 (y +𝚌 z) = x -𝚌 y := by
  apply Prod.ext <;> exact ChapterIV.realDifference_add_cancel _ _ _
abbrev ComplexDifferenceCancelsCommonSummand := theorem_236

theorem complex_add_left_comm (x y z : ComplexNumber) : x +𝚌 (y +𝚌 z) = y +𝚌 (x +𝚌 z) := by
  rw [← theorem_211, theorem_209 x y, theorem_211]

theorem theorem_237 (x y z u : ComplexNumber) :
    (x -𝚌 y) +𝚌 (z -𝚌 u) = (x +𝚌 z) -𝚌 (y +𝚌 u) := by
  simp only [theorem_218, theorem_217, theorem_211, complex_add_left_comm]
abbrev ComplexSumOfDifferences := theorem_237

theorem theorem_238 (x y z u : ComplexNumber) :
    (x -𝚌 y) -𝚌 (z -𝚌 u) = (x +𝚌 u) -𝚌 (y +𝚌 z) := by
  simp only [theorem_218, theorem_217, theorem_215, theorem_211, theorem_209, complex_add_left_comm]
abbrev ComplexDifferenceOfDifferences := theorem_238

theorem theorem_239 (x y z u : ComplexNumber) :
    x -𝚌 y = z -𝚌 u ↔ x +𝚌 u = y +𝚌 z := by
  rw [← theorem_213 (x -𝚌 y) (z -𝚌 u), theorem_238, theorem_213]
abbrev ComplexEqualDifferencesHaveEqualCrossSums := theorem_239

end Landau.FoundationsOfAnalysis.ChapterV
