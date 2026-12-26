import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferentialValue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}

-- The domain of a derivative need not be open. At an interior
-- point the same expansion works on its open interior, so (10.62)
-- still applies without assuming differentiability elsewhere.
theorem directionalLimitOnInterior (d : definition_10_3_1 U f x ℝ) (h : X) :
    definition_10_5_2 (interior U) f x h ((differentialAt d).val h) := by
  obtain ⟨inside, α, expansion, small⟩ := differentialAt_spec d
  have restricted : definition_10_3_2 (interior U) f x (differentialAt d) := by
    refine ⟨by rwa [interior_interior], α, ?_, small.mono ?_⟩
    · exact fun k member => expansion k (interior_subset member)
    exact nhdsWithin_mono _ (fun _ step => ⟨step.1, interior_subset step.2⟩)
  have existsTangent : definition_10_3_1 (interior U) f x ℝ :=
    ⟨restricted.1, differentialAt d, restricted.2⟩
  have same := (proposition_10_3_1 existsTangent).unique (differentialAt_spec existsTangent)
    restricted
  rw [← same]
  exact formula_10_62 isOpen_interior existsTangent h

-- PDF 99:20–24. Apply (10.62) to the operator-valued mapping f′.
theorem directionalFirstDifferentialLimit (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain)
    (h : X) :
    let first := definition_10_5_1 ℝ U f 1
    definition_10_5_2 (interior first.domain) first.representative x h
      ((secondDifferentialAt twice).val h) := by
  let first := definition_10_5_1 ℝ U f 1
  have tangent : definition_10_3_1 first.domain first.representative x ℝ := twice
  exact directionalLimitOnInterior tangent h

def directionalFirstDifferential (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain)
    (h : X) : continuousLinearSubspace ℝ X Y :=
  let first := definition_10_5_1 ℝ U f 1
  vectorDerivative (Y := (derivativeRange ℝ X Y 1).carrier) (U := interior first.domain)
    (f := first.representative) (x := x) (h := h)
    ⟨_, directionalFirstDifferentialLimit twice h⟩

-- PDF 99:25–29. Evaluate the resulting operator on the second vector.
theorem formula_10_66 (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain) (h₁ h₂ : X) :
    (multilinearDifferential 1 twice).val ![h₁, h₂] =
      (directionalFirstDifferential twice h₁).val h₂ := by
  have limit := directionalFirstDifferentialLimit twice h₁
  have same : (secondDifferentialAt twice).val h₁ = directionalFirstDifferential twice h₁ :=
    uniqueVectorDerivative (Y := (derivativeRange ℝ X Y 1).carrier) limit
      (vectorDerivative_spec ⟨_, limit⟩)
  rw [formula_10_65 twice, same]

abbrev SecondDifferentialByDirectionalLimit := @formula_10_66

end
end Zorich.MathematicalAnalysis2.Chapter10
