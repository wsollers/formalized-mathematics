import Zorich.MathematicalAnalysis2.Chapter10.DirectionalFirstDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DirectionalPostcomposition
import Zorich.MathematicalAnalysis2.Chapter10.EvaluationAtVector

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u
variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X}

-- Use the directional mapping on its domain. Outside the domain
-- the value is immaterial, as in the construction of f′.
def directionalRepresentative (U : Set X) (f : X → Y) (h z : X) : Y := by
  classical
  exact if existsLimit : ∃ v, definition_10_5_2 U f z h v then
    directionalMapping U f h ⟨z, existsLimit⟩ else 0

theorem directionalRepresentativeAt {h : X} {v : Y}
    (limit : definition_10_5_2 U f x h v) : directionalRepresentative U f h x = v := by
  have existsLimit : ∃ w, definition_10_5_2 U f x h w := ⟨v, limit⟩
  rw [directionalRepresentative, dif_pos existsLimit]
  exact uniqueVectorDerivative (vectorDerivative_spec existsLimit) limit

-- PDF 99:33–37. Apply (10.64) to evaluation at h₂, keeping h₂
-- fixed while differentiating the operator-valued mapping along h₁.
theorem evaluateDirectionalLimit (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain)
    (h₁ h₂ : X) :
    let first := definition_10_5_1 ℝ U f 1
    definition_10_5_2 (interior first.domain)
      (fun z => (tangentRepresentative ℝ U f z).val h₂) x h₁
      ((directionalFirstDifferential twice h₁).val h₂) := by
  have limit := directionalFirstDifferentialLimit twice h₁
  exact formula_10_64 (Y := (derivativeRange ℝ X Y 1).carrier)
    (evaluationOperator ℝ Y h₂) (vectorDerivative_spec ⟨_, limit⟩)

-- PDF 99:33–41. On a neighborhood of x, (10.62) identifies
-- the function being differentiated with D_{h₂}f. By (10.66)
-- its derivative along h₁ is the value of the second differential.
theorem p099_l33 (domain : IsOpen U) (twice : x ∈ (definition_10_5_1 ℝ U f 2).domain)
    (h₁ h₂ : X) :
    definition_10_5_2 (interior (definition_10_5_1 ℝ U f 1).domain)
      (directionalRepresentative U f h₂) x h₁ ((multilinearDifferential 1 twice).val ![h₁, h₂]) := by
  rw [formula_10_66 twice]
  apply vectorDerivativeOnRestriction (evaluateDirectionalLimit twice h₁ h₂)
  funext z
  have member : z.val ∈ (definition_10_5_1 ℝ U f 1).domain := interior_subset z.property
  have d : definition_10_3_1 U f z.val ℝ := member
  change (tangentRepresentative ℝ U f z.val).val h₂ = directionalRepresentative U f h₂ z.val
  rw [directionalRepresentativeAt (formula_10_62 domain d h₂)]
  exact congrArg (fun A : continuousLinearSubspace ℝ X Y => A.val h₂)
    (firstDifferentialOperator d)

abbrev SecondDifferentialBySuccessiveDirections := @p099_l33

end
end Zorich.MathematicalAnalysis2.Chapter10
