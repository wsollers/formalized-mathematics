import Zorich.MathematicalAnalysis2.Chapter10.SecondDifferential
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

variable (K : Type*) [RCLike K] {X : Type*} (Y : Type*)
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 99:30–32. With the input h fixed, the pointwise operations
-- on the operator space make evaluation linear in the operator.
def evaluateAtVector (h : X) : continuousLinearSubspace K X Y →ₗ[K] Y where
  toFun A := A.val h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- To use (10.64), continuity is needed as well. Formula (10.28)
-- bounds evaluation at this vector by the fixed constant ‖h‖.
theorem evaluationEstimate (h : X) (A : continuousLinearSubspace K X Y) :
    ‖evaluateAtVector K Y h A‖ ≤ ‖h‖ * ‖A‖ := by
  rw [mul_comm]
  exact formula_10_28 A.val ((finiteLinearNorm_iff_continuous A.val).mpr A.property) h

def evaluationOperator (h : X) :
    continuousLinearSubspace K (continuousLinearSubspace K X Y) Y :=
  ⟨evaluateAtVector K Y h,
    ((evaluateAtVector K Y h).mkContinuous ‖h‖ (evaluationEstimate K Y h)).continuous⟩

-- Either argument can be held fixed in the pairing (A,h) ↦ Ah.
theorem p099_l30 (h : X) (A : continuousLinearSubspace K X Y) :
    (evaluationOperator K Y h).val A = A.val h ∧
      Continuous (fun B : continuousLinearSubspace K X Y => B.val h) ∧
      Continuous (fun k : X => A.val k) :=
  ⟨rfl, (evaluationOperator K Y h).property, A.property⟩

abbrev ContinuousLinearEvaluationAtVector := @p099_l30

end
end Zorich.MathematicalAnalysis2.Chapter10
