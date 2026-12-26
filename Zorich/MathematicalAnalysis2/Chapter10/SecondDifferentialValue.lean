import Zorich.MathematicalAnalysis2.Chapter10.FirstDifferentialValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}

-- PDF 99:8–14. The tangent to the first derivative at x is
-- operator-valued. Use its natural domain from Definition 1.
def secondDifferentialAt (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain) :
    continuousLinearSubspace ℝ X (continuousLinearSubspace ℝ X Y) :=
  differentialAt (U := (definition_10_5_1 ℝ U f 1).domain)
    (f := (definition_10_5_1 ℝ U f 1).representative) (x := x) (K := ℝ) twice

theorem secondDifferentialOperator (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain) :
    (definition_10_5_1 ℝ U f 2).representative x = secondDifferentialAt twice := by
  let first := definition_10_5_1 ℝ U f 1
  have tangent : definition_10_3_1 first.domain first.representative x ℝ := twice
  exact ((formula_10_60 ℝ U f 1 twice).2 _ (differentialAt_spec tangent)).symm

-- PDF 99:15–19. Grouping the two arguments as one plus one
-- evaluates the outer operator at h₁ before using h₂.
theorem formula_10_65 (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain) (h₁ h₂ : X) :
    (multilinearDifferential 1 twice).val ![h₁, h₂] =
      ((secondDifferentialAt twice).val h₁).val h₂ := by
  rw [← secondDifferentialOperator twice]
  rfl

abbrev SecondDifferentialValue := @formula_10_65

end
end Zorich.MathematicalAnalysis2.Chapter10
