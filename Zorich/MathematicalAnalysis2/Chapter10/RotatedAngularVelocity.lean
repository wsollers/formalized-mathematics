import Zorich.MathematicalAnalysis2.Chapter10.AngularLieIsomorphism
import Zorich.MathematicalAnalysis2.Chapter10.SpatialAngularVelocity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix

-- Rotating all three arguments of the scalar triple product
-- multiplies its determinant by det P, which is one.
private theorem rotatedTripleProduct (P : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x u v : Fin 3 → ℝ) :
    (P.val *ᵥ x) ⬝ᵥ crossProduct (P.val *ᵥ u) (P.val *ᵥ v) = x ⬝ᵥ crossProduct u v := by
  have rows : Matrix.of ![P.val *ᵥ x, P.val *ᵥ u, P.val *ᵥ v] =
      Matrix.of ![x, u, v] * P.valᵀ := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  have determinant := congrArg Matrix.det rows
  rw [Matrix.det_mul, Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.mp P.property).2,
    mul_one] at determinant
  rw [triple_product_eq_det, triple_product_eq_det]
  exact determinant

-- Take scalar products against the three basis vectors to recover
-- the coordinates of the rotated cross product.
theorem rotateCrossProduct (P : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    P.val *ᵥ crossProduct u v = crossProduct (P.val *ᵥ u) (P.val *ᵥ v) := by
  have rotated : P.valᵀ *ᵥ crossProduct (P.val *ᵥ u) (P.val *ᵥ v) = crossProduct u v := by
    funext i
    have dot (x : Fin 3 → ℝ) : x ⬝ᵥ (P.valᵀ *ᵥ crossProduct (P.val *ᵥ u) (P.val *ᵥ v)) =
        x ⬝ᵥ crossProduct u v := by
      rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
      exact rotatedTripleProduct P x u v
    simpa only [single_dotProduct, one_mul] using dot (Pi.single i 1)
  have orthogonal := (Matrix.mem_specialOrthogonalGroup_iff.mp P.property).1
  rw [← rotated, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).mp orthogonal,
    Matrix.one_mulVec]

-- PDF 89:44–47. Apply the conjugate to an arbitrary vector and
-- use that P first cancels P⁻¹ on the argument.
theorem exercise_10_3_5_c (ω : Fin 3 → ℝ) :
    (∀ r, angularVelocityMatrix ω *ᵥ r = crossProduct ω r) ∧
      ∀ P : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        P.val * angularVelocityMatrix ω * (P⁻¹).val = angularVelocityMatrix (P.val *ᵥ ω) := by
  refine ⟨angularMatrixAction ω, ?_⟩
  intro P
  have inverse : P.val * (P⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel P)
  apply Matrix.mulVec_injective
  funext r
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, angularMatrixAction, angularMatrixAction,
    rotateCrossProduct, Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]

abbrev AngularVelocityUnderRotation := exercise_10_3_5_c

end
end Zorich.MathematicalAnalysis2.Chapter10
