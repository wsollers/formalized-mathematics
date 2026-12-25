import Zorich.MathematicalAnalysis2.Chapter10.InstantaneousTopRotation

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix.Norms.L2Operator ContDiff Matrix

-- PDF 90:5–7. A fixed change between the oriented orthonormal
-- frames of part (c) sends the matrix curve O to PO.
theorem exercise_10_3_5_h (motion : TopMotion)
    (smooth : ContDiff ℝ ∞ (frameMatrix motion)) (t : ℝ)
    (P : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    topAngularVelocity (fun s => P * motion s) t = P.val *ᵥ topAngularVelocity motion t := by
  let changed : TopMotion := fun s => P * motion s
  have smoothChanged : ContDiff ℝ ∞ (frameMatrix changed) :=
    (contDiff_const (c := P.val)).mul smooth
  have velocity : deriv (frameMatrix changed) t = P.val * deriv (frameMatrix motion) t :=
    (((smooth.differentiable (by simp) t).hasDerivAt).const_mul P.val).deriv
  have inverse : ((changed t)⁻¹).val = ((motion t)⁻¹).val * (P⁻¹).val := by
    unfold changed
    rw [mul_inv_rev]
    rfl
  -- The spatial matrix changes by conjugation. Part (c) then
  -- identifies the new components as those of the same vector.
  have matrices : angularVelocityMatrix (topAngularVelocity changed t) =
      angularVelocityMatrix (P.val *ᵥ topAngularVelocity motion t) := by
    rw [topAngularVelocityMatrix changed smoothChanged, velocity, inverse,
      ← (exercise_10_3_5_c (topAngularVelocity motion t)).2 P,
      topAngularVelocityMatrix motion smooth]
    simp only [mul_assoc]
  simpa only [recoverAngularCoordinates] using congrArg angularCoordinates matrices

-- If one also reverses the orientation of the coordinates, the
-- right-handed formula for reading off a vector acquires a minus
-- sign. Indeed, −P then has determinant one and the same conjugation.
theorem angularMatrixInReflectedFrame (P : Matrix.orthogonalGroup (Fin 3) ℝ)
    (reverses : P.val.det = -1) (spin : Fin 3 → ℝ) :
    P.val * angularVelocityMatrix spin * P.valᵀ = angularVelocityMatrix (-(P.val *ᵥ spin)) := by
  have rotation : -P.val ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    constructor
    · rw [Matrix.transpose_neg, neg_mul_neg]
      exact (Matrix.mem_orthogonalGroup_iff _ _).mp P.property
    · rw [Matrix.det_neg, reverses]
      norm_num
  let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ := ⟨-P.val, rotation⟩
  have inverse : (Q⁻¹).val = (-P.val)ᵀ := rfl
  have identity := (exercise_10_3_5_c spin).2 Q
  rw [inverse, show Q.val = -P.val from rfl, Matrix.transpose_neg, neg_mul,
    neg_mul_neg, Matrix.neg_mulVec] at identity
  exact identity

abbrev AngularVelocityIndependentOfFixedFrame := exercise_10_3_5_h

end
end Zorich.MathematicalAnalysis2.Chapter10
