import Zorich.MathematicalAnalysis2.Chapter10.EvaluationFunctional
import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformationNorm
import Mathlib.Topology.ContinuousMap.Compact

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set
open scoped ENNReal

variable {a b : ℝ}

-- PDF 70:31–33. Use the maximum norm on the closed interval.
theorem example_10_2_2_prime (x₀ : Icc a b) :
    linearTransformationNorm (evaluationIsLinear x₀).toLinearMap = 1 := by
  let A := (evaluationIsLinear x₀).toLinearMap
  have bound (f : ScalarCurve ℝ a b) (small : ‖f‖ ≤ 1) : ‖A f‖ ≤ 1 :=
    (f.norm_coe_le_norm x₀).trans small
  have equality (f : ScalarCurve ℝ a b) (value : f x₀ = 1) : ‖A f‖ = 1 := by
    change ‖f x₀‖ = 1
    rw [value, norm_one]
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply le_antisymm
  · apply iSup₂_le
    intro f unit
    exact (ENNReal.ofReal_le_ofReal (bound f unit.le)).trans_eq ENNReal.ofReal_one
  -- The constant function one has unit norm and takes value one at x₀.
  letI : Nonempty (Icc a b) := ⟨x₀⟩
  refine le_iSup₂_of_le (1 : ScalarCurve ℝ a b) norm_one ?_
  rw [equality 1 rfl, ENNReal.ofReal_one]

abbrev PointEvaluationMaximumNorm := @example_10_2_2_prime

end Zorich.MathematicalAnalysis2.Chapter10
