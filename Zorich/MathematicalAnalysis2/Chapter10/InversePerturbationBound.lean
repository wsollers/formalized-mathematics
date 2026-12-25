import Zorich.MathematicalAnalysis2.Chapter10.OperatorInversion
import Zorich.MathematicalAnalysis2.Chapter10.CompositionNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

-- The operator norm on the bundled space is exactly the norm in §10.2.
-- Formula (10.28) supplies one bound. Conversely, bound each ratio in (10.26).
theorem textbookOperatorNorm (A : X →L[K] Y) :
    continuousLinearNorm K X Y (textbookOperator A) = ‖A‖ := by
  have finite := (finiteLinearNorm_iff_continuous A.toLinearMap).mpr A.continuous
  change (linearTransformationNorm A.toLinearMap).toReal = ‖A‖
  apply le_antisymm
  · have bound : linearTransformationNorm A.toLinearMap ≤ ENNReal.ofReal ‖A‖ := by
      rw [(formula_10_26 _).1]
      apply iSup₂_le
      intro x nonzero
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (norm_pos_iff.mpr nonzero)).mpr (A.le_opNorm x))
    simpa only [ENNReal.toReal_ofReal (norm_nonneg A)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
  exact A.opNorm_le_bound ENNReal.toReal_nonneg (formula_10_28 A.toLinearMap finite)

-- Transport the supplement to Proposition 2 of §10.2 to this notation.
theorem compositionNormBound (B : Y →L[K] Z) (A : X →L[K] Y) :
    ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := by
  rw [← textbookOperatorNorm, ← textbookOperatorNorm B, ← textbookOperatorNorm A]
  exact supplement_10_2_2 (textbookOperator A) (textbookOperator B)

-- PDF 84:3–6 and 17–20. Set Δ = −A⁻¹h. The strict radius condition
-- permits the choice q = ‖A⁻¹‖ ‖h‖ for the geometric series.
theorem proposition_10_3_2_operator_norm (A : invertibleOperators K X Y) (h : X →L[K] Y)
    (small : ‖h‖ < ‖example_10_3_6 A‖⁻¹) :
    ‖-((example_10_3_6 A).comp h)‖ ≤ ‖example_10_3_6 A‖ * ‖h‖ ∧
      ‖example_10_3_6 A‖ * ‖h‖ < 1 := by
  have positive : 0 < ‖example_10_3_6 A‖ := inv_pos.mp ((norm_nonneg h).trans_lt small)
  constructor
  · rw [norm_neg]
    exact compositionNormBound _ _
  calc
    _ < ‖example_10_3_6 A‖ * ‖example_10_3_6 A‖⁻¹ := mul_lt_mul_of_pos_left small positive
    _ = 1 := mul_inv_cancel₀ positive.ne'

abbrev BoundForInversePerturbation := @proposition_10_3_2_operator_norm

end Zorich.MathematicalAnalysis2.Chapter10
