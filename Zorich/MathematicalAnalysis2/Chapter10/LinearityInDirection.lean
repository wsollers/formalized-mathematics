import Zorich.MathematicalAnalysis2.Chapter10.VectorDerivativeFromDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {U : Set X} {f : X → Y} {x : X}

-- At this point (10.62) supplies existence for every direction.
-- Keep the value defined by the limit of Definition 2.
def directionalValue (domain : IsOpen U) (d : definition_10_3_1 U f x ℝ) (h : X) : Y :=
  vectorDerivative (U := U) (f := f) (x := x) (h := h) ⟨_, formula_10_62 domain d h⟩

theorem directionalValueEq (domain : IsOpen U) (d : definition_10_3_1 U f x ℝ) (h : X) :
    directionalValue domain d h = (differentialAt d).val h :=
  uniqueVectorDerivative (vectorDerivative_spec ⟨_, formula_10_62 domain d h⟩)
    (formula_10_62 domain d h)

-- PDF 98:41–46. Apply the same linear tangent map at x to the
-- combined direction and to each of its two summands.
theorem formula_10_63 (domain : IsOpen U) (d : definition_10_3_1 U f x ℝ)
    (h₁ h₂ : X) (c₁ c₂ : ℝ) :
    directionalValue domain d (c₁ • h₁ + c₂ • h₂) =
      c₁ • directionalValue domain d h₁ + c₂ • directionalValue domain d h₂ := by
  simp only [directionalValueEq, map_add, map_smul]

abbrev LinearityInTheDirectionVector := @formula_10_63

end
end Zorich.MathematicalAnalysis2.Chapter10
