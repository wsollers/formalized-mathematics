import Zorich.MathematicalAnalysis2.Chapter10.AngularVelocityMatrix
import Zorich.MathematicalAnalysis2.Chapter10.CrossProductLieAlgebra
import Mathlib.Tactic.NoncommRing

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- The transpose reverses each product and both minus signs cancel.
def skewCommutator (A B : skewFrameMatrices) : skewFrameMatrices :=
  ⟨A.val * B.val - B.val * A.val, by
    have first : A.val.transpose = -A.val := neg_eq_iff_eq_neg.mp A.property.symm
    have second : B.val.transpose = -B.val := neg_eq_iff_eq_neg.mp B.property.symm
    change A.val * B.val - B.val * A.val = -(A.val * B.val - B.val * A.val).transpose
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      first, second, neg_mul_neg, neg_mul_neg, neg_sub]⟩

-- PDF 89:26–29. Multiplication distributes in both arguments.
-- In the Jacobi sum each ordered triple product occurs with both signs.
theorem exercise_10_3_5_a : p089_l18 ℝ skewCommutator := by
  refine ⟨bilinearOfLinearSections skewCommutator ?_ ?_, ?_, ?_⟩
  · intro B
    constructor
    · intro A C
      apply Subtype.ext
      change (A.val + C.val) * B.val - B.val * (A.val + C.val) =
        (A.val * B.val - B.val * A.val) + (C.val * B.val - B.val * C.val)
      noncomm_ring
    · intro t A
      apply Subtype.ext
      change (t • A.val) * B.val - B.val * (t • A.val) = t • (A.val * B.val - B.val * A.val)
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro A
    constructor
    · intro B C
      apply Subtype.ext
      change A.val * (B.val + C.val) - (B.val + C.val) * A.val =
        (A.val * B.val - B.val * A.val) + (A.val * C.val - C.val * A.val)
      noncomm_ring
    · intro t B
      apply Subtype.ext
      change A.val * (t • B.val) - (t • B.val) * A.val = t • (A.val * B.val - B.val * A.val)
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  · intro A B
    exact Subtype.ext (neg_sub (B.val * A.val) (A.val * B.val)).symm
  · intro A B C
    apply Subtype.ext
    simp only [skewCommutator, Submodule.coe_add, Submodule.coe_zero]
    noncomm_ring

abbrev SkewSymmetricMatrixLieAlgebra := exercise_10_3_5_a

end
end Zorich.MathematicalAnalysis2.Chapter10
