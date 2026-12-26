import Zorich.MathematicalAnalysis2.Chapter10.AttachedVectors
import Zorich.MathematicalAnalysis2.Chapter10.ContinuousDifferentiability

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- The same vector based at a different point. Detaching at the first
-- point and attaching at the second preserves lengths and linear operations.
def tangentTranslation (K : Type*) [RCLike K] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace K X] (x y : X) :
    attachedVectors X x ≃ₗᵢ[K] attachedVectors X y :=
  (attachVector K X x).symm.trans (attachVector K X y)

variable {K X Y : Type*} [RCLike K]
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {U : Set X} {f : X → Y}

-- PDF 94:27–29. To form the differences in (10.52) and (10.53),
-- translate the input to y, then translate the result back to f(x).
-- In these common spaces the difference acts by f′(y) − f′(x).
theorem p094_l27 (d : differentiableOnOpenSet K U f) (x y : U)
    (v : attachedVectors X x.val) :
    tangentTranslation K (f y) (f x)
      ((attachedLinearMap y.val (f y) (formula_10_51 d y)).val
        (tangentTranslation K x.val y.val v)) -
      (attachedLinearMap x.val (f x) (formula_10_51 d x)).val v =
      (attachedLinearMap x.val (f x) (formula_10_51 d y - formula_10_51 d x)).val v := by
  let h := (attachVector K X x.val).symm v
  let atSource := attachVector K X y.val
  let atTarget := attachVector K Y (f y)
  let atBase := attachVector K Y (f x)
  change atBase (atTarget.symm (atTarget ((formula_10_51 d y).val
      (atSource.symm (atSource h))))) - atBase ((formula_10_51 d x).val h) =
    atBase ((formula_10_51 d y).val h - (formula_10_51 d x).val h)
  rw [atSource.symm_apply_apply, atTarget.symm_apply_apply, map_sub]

abbrev DifferentialDifferenceUnderTranslation := @p094_l27

end
end Zorich.MathematicalAnalysis2.Chapter10
