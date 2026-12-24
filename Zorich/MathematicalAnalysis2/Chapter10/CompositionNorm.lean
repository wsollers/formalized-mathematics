import Zorich.MathematicalAnalysis2.Chapter10.NormedTransformationSpaces
import Zorich.MathematicalAnalysis2.Chapter10.LinearContinuityCriterion

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace K X]
  [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup Z] [NormedSpace K Z]

def composeContinuousLinear (B : continuousLinearSubspace K Y Z)
    (A : continuousLinearSubspace K X Y) : continuousLinearSubspace K X Z :=
  ⟨B.val.comp A.val, (show Continuous B.val from B.property).comp A.property⟩

-- PDF 75:8–25. Apply (10.28) at A x, divide by ‖x‖ and
-- take the constant factor ‖B‖ outside the supremum.
theorem supplement_10_2_2 (A : continuousLinearSubspace K X Y)
    (B : continuousLinearSubspace K Y Z) :
    continuousLinearNorm K X Z (composeContinuousLinear B A) ≤
      continuousLinearNorm K Y Z B * continuousLinearNorm K X Y A := by
  have finiteA := (finiteLinearNorm_iff_continuous A.val).mpr A.property
  have finiteB := (finiteLinearNorm_iff_continuous B.val).mpr B.property
  have bound : linearTransformationNorm (B.val.comp A.val) ≤
      linearTransformationNorm B.val * linearTransformationNorm A.val := by
    rw [(formula_10_26 _).1, (formula_10_26 A.val).1,
      ← ENNReal.ofReal_toReal finiteB.ne]
    simp_rw [ENNReal.mul_iSup]
    apply iSup_mono
    intro x
    apply iSup_mono
    intro _
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (formula_10_28 B.val finiteB (A.val x)) (norm_nonneg _))
  have realBound := ENNReal.toReal_mono (ENNReal.mul_ne_top finiteB.ne finiteA.ne) bound
  rw [ENNReal.toReal_mul] at realBound
  exact realBound

abbrev NormOfComposition := @supplement_10_2_2

end
end Zorich.MathematicalAnalysis2.Chapter10
