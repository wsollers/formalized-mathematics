import Zorich.MathematicalAnalysis2.Chapter10.AngularVelocityMatrix
import Zorich.MathematicalAnalysis2.Chapter10.LinearityOfDifferentiation
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix.Norms.L2Operator ContDiff

-- Express a time derivative through the increment in (10.31).
theorem textbookTimeDerivative {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → Y} {v : Y} {t : ℝ} (velocity : HasDerivAt f v t) :
    ∃ d : definition_10_3_1 Set.univ f t ℝ, (differentialAt d).val 1 = v := by
  let L : continuousLinearSubspace ℝ ℝ Y :=
    ⟨{ toFun := fun h => h • v
       map_add' := fun a b => add_smul a b v
       map_smul' := fun a b => mul_smul a b v },
      continuous_id.smul continuous_const⟩
  have expansion : formula_10_31 Set.univ f t L (fun h => f (t + h) - f t - h • v) := by
    refine ⟨?_, (hasDerivAt_iff_isLittleO_nhds_zero.mp velocity).mono nhdsWithin_le_nhds⟩
    intro h _
    exact (add_sub_cancel (h • v) (f (t + h) - f t)).symm
  obtain ⟨d, linearPart⟩ := differentialOfExpansion (by simp) expansion
  refine ⟨d, ?_⟩
  rw [linearPart]
  exact one_smul ℝ v

-- PDF 89:48–50. The order O⁻¹ Ȯ measures angular velocity in the
-- moving frame. In SO(3) the inverse equals the transpose.
def bodyAngularMatrix (motion : TopMotion) (t : ℝ) : FrameMatrix :=
  ((motion t)⁻¹).val * deriv (frameMatrix motion) t

theorem exercise_10_3_5_d (motion : TopMotion) (smooth : ContDiff ℝ ∞ (frameMatrix motion))
    (t : ℝ) : bodyAngularMatrix motion t ∈ skewFrameMatrices := by
  obtain ⟨d, value⟩ := textbookTimeDerivative ((smooth.differentiable (by simp) t).hasDerivAt)
  have inverse : (frameMatrix motion t).transpose * frameMatrix motion t = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp (motion t).property).1
  have velocity : frameVelocity d = deriv (frameMatrix motion) t := value
  have multiplied := congrArg (fun M : FrameMatrix => (frameMatrix motion t).transpose * M)
    (formula_10_41 d)
  simp only [mul_neg, ← mul_assoc, inverse, one_mul, velocity] at multiplied
  change bodyAngularMatrix motion t = -(bodyAngularMatrix motion t).transpose
  have inverseTranspose : ((motion t)⁻¹).val = (frameMatrix motion t).transpose := rfl
  rw [bodyAngularMatrix, inverseTranspose, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact multiplied

abbrev BodyAngularVelocityIsSkew := exercise_10_3_5_d

end
end Zorich.MathematicalAnalysis2.Chapter10
