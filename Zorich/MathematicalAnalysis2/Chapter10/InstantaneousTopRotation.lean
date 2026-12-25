import Zorich.MathematicalAnalysis2.Chapter10.BodyAndSpatialVelocity
import Zorich.MathematicalAnalysis2.Chapter10.RightHandedRotation
import Zorich.MathematicalAnalysis2.Chapter10.RotatedAngularVelocity

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix.Norms.L2Operator ContDiff Matrix
open InnerProductGeometry

-- Read the three components of O⁻¹ Ȯ in the body frame and carry
-- that vector into the fixed frame.
def topAngularVelocity (motion : TopMotion) (t : ℝ) : Fin 3 → ℝ :=
  frameMatrix motion t *ᵥ angularCoordinates (bodyAngularMatrix motion t)

-- Part (c) converts the body matrix of part (d) into the spatial
-- matrix occurring in the corrected velocity formula of part (e).
theorem topAngularVelocityMatrix (motion : TopMotion)
    (smooth : ContDiff ℝ ∞ (frameMatrix motion)) (t : ℝ) :
    angularVelocityMatrix (topAngularVelocity motion t) =
      deriv (frameMatrix motion) t * ((motion t)⁻¹).val := by
  have skew := exercise_10_3_5_d motion smooth t
  have inverse : (motion t).val * ((motion t)⁻¹).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (motion t))
  rw [topAngularVelocity, frameMatrix,
    ← (exercise_10_3_5_c (angularCoordinates (bodyAngularMatrix motion t))).2 (motion t),
    reconstructSkewMatrix skew, bodyAngularMatrix, ← mul_assoc, inverse, one_mul]

-- PDF 90:3–4. At every point the velocity agrees with the initial
-- velocity of the right-handed rotation in part (f).
theorem exercise_10_3_5_g (motion : TopMotion)
    (smooth : ContDiff ℝ ∞ (frameMatrix motion)) (t : ℝ) :
    let spin := topAngularVelocity motion t
    describesInstantaneousRotation motion t spin ∧
      ∀ x : Fin 3 → ℝ,
        let r := fun s => frameMatrix motion s *ᵥ x
        ∃ (point : definition_10_3_1 Set.univ r t ℝ)
          (rotation : definition_10_3_1 Set.univ (rightHandedRotation spin (r t)) 0 ℝ),
          (differentialAt point).val 1 = (differentialAt rotation).val 1 := by
  intro spin
  have action (x : Fin 3 → ℝ) : ∃ d : definition_10_3_1 Set.univ
      (fun s => frameMatrix motion s *ᵥ x) t ℝ,
      (differentialAt d).val 1 = crossProduct spin (frameMatrix motion t *ᵥ x) := by
    obtain ⟨d, velocity, _⟩ := exercise_10_3_5_e_corrected motion smooth t x
    refine ⟨d, ?_⟩
    rw [← angularMatrixAction, topAngularVelocityMatrix motion smooth]
    exact velocity
  constructor
  · intro x
    obtain ⟨point, velocity⟩ := action x
    refine ⟨point, velocity, ?_⟩
    rw [velocity, norm_toLp_symm_crossProduct, mul_assoc]
  · intro x r
    obtain ⟨point, velocity⟩ := action x
    obtain ⟨rotation, initial⟩ := exercise_10_3_5_f spin (r t) 0
    rw [initialRotationPosition] at initial
    exact ⟨point, rotation, velocity.trans initial.symm⟩

abbrev InstantaneousTopRotation := exercise_10_3_5_g

end
end Zorich.MathematicalAnalysis2.Chapter10
