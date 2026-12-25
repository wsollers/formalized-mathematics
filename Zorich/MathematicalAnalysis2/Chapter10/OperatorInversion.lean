import Zorich.MathematicalAnalysis2.Chapter10.NormedTransformationSpaces
import Mathlib.Analysis.Normed.Operator.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- Bundling the linear map with its continuity proof gives exactly
-- the continuous linear transformations of §10.2.
def textbookOperator (A : X →L[K] Y) : continuousLinearSubspace K X Y :=
  ⟨A.toLinearMap, A.continuous⟩

-- PDF 83:46–50. Both A and its two-sided inverse must be continuous.
def invertibleOperators (K : Type*) [RCLike K] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y] :
    Set (X →L[K] Y) :=
  {A | ∃ B : Y →L[K] X, Function.LeftInverse B A ∧ Function.RightInverse B A}

-- The total extension is convenient for increments. Only its values
-- on the specified domain enter the map in Example 6.
def operatorInverse (A : X →L[K] Y) : Y →L[K] X := by
  classical
  exact if member : A ∈ invertibleOperators K X Y then Classical.choose member else 0

-- PDF 83:51–56. The source domain U is retained as the input type.
def example_10_3_6 (A : invertibleOperators K X Y) : Y →L[K] X :=
  operatorInverse A.val

theorem operatorInverse_spec {A : X →L[K] Y} (member : A ∈ invertibleOperators K X Y) :
    Function.LeftInverse (operatorInverse A) A ∧ Function.RightInverse (operatorInverse A) A := by
  rw [operatorInverse, dif_pos member]
  exact Classical.choose_spec member

-- Any candidate B with both identities is the operator selected by
-- inversion. Apply the left inverse to the identity A(B y) = y.
theorem operatorInverse_eq {A : X →L[K] Y} {B : Y →L[K] X}
    (left : Function.LeftInverse B A) (right : Function.RightInverse B A) :
    operatorInverse A = B := by
  have member : A ∈ invertibleOperators K X Y := ⟨B, left, right⟩
  ext y
  calc
    operatorInverse A y = operatorInverse A (A (B y)) := congrArg _ (right y).symm
    _ = B y := (operatorInverse_spec member).1 (B y)

abbrev InversionOfContinuousLinearOperators := @example_10_3_6

end
end Zorich.MathematicalAnalysis2.Chapter10
