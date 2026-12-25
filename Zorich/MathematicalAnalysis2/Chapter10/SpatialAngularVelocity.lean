import Zorich.MathematicalAnalysis2.Chapter10.AngularVelocityMatrix
import Zorich.MathematicalAnalysis2.Chapter10.CrossProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped Matrix.Norms.L2Operator
open InnerProductGeometry

-- PDF 87:22–27. The signs in the matrix give the right-handed cross
-- product in the chosen positively oriented orthonormal frame.
theorem angularMatrixAction (ω r : Fin 3 → ℝ) :
    (angularVelocityMatrix ω).mulVec r = crossProduct ω r := by
  funext i
  rw [cross_apply]
  fin_cases i <;> simp [angularVelocityMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

variable {motion : TopMotion} {t : ℝ} (d : definition_10_3_1 Set.univ (frameMatrix motion) t ℝ)

-- An arbitrary spatial radius r has body coordinates O(t)ᵀr at this
-- instant. The velocity matrix therefore acts on r as Ȯ(t)O(t)ᵀ.
def spatialAngularMatrix : FrameMatrix :=
  frameVelocity d * (frameMatrix motion t).transpose

theorem spatialAngularMatrixSkew :
    spatialAngularMatrix d = -(spatialAngularMatrix d).transpose := by
  rw [spatialAngularMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left (p086_l34 d)

def instantaneousAngularVelocity : Fin 3 → ℝ :=
  angularCoordinates (spatialAngularMatrix d)

theorem movingPointVelocity (x : Fin 3 → ℝ) :
    (frameVelocity d).mulVec x =
      crossProduct (instantaneousAngularVelocity d) ((frameMatrix motion t).mulVec x) := by
  have inverse : (frameMatrix motion t).transpose * frameMatrix motion t = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp (motion t).property).1
  rw [← angularMatrixAction, instantaneousAngularVelocity,
    reconstructSkewMatrix (spatialAngularMatrixSkew d), spatialAngularMatrix,
    Matrix.mulVec_mulVec, mul_assoc, inverse, mul_one]

-- In a right-handed frame the tangential velocity is ω × r. Its
-- length is the angular speed times the distance to the rotation axis.
def describesInstantaneousRotation (motion : TopMotion) (t : ℝ) (ω : Fin 3 → ℝ) : Prop :=
  ∀ x : Fin 3 → ℝ, ∃ point : definition_10_3_1 Set.univ
      (fun s => (frameMatrix motion s).mulVec x) t ℝ,
    let r := (frameMatrix motion t).mulVec x
    let v := (differentialAt point).val 1
    v = crossProduct ω r ∧
      ‖WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 ω‖ *
        (‖WithLp.toLp 2 r‖ * Real.sin (angle (WithLp.toLp 2 ω) (WithLp.toLp 2 r)))

include d in
theorem p087_l22 : ∃! ω, describesInstantaneousRotation motion t ω := by
  have velocities := (example_10_3_8 d).1
  refine ⟨instantaneousAngularVelocity d, ?_, ?_⟩
  · intro x
    obtain ⟨point, value⟩ := velocities x
    refine ⟨point, ?_⟩
    dsimp only
    rw [value, movingPointVelocity, norm_toLp_symm_crossProduct, mul_assoc]
    exact ⟨rfl, rfl⟩
  intro ω describes
  -- Apply both velocity formulas to the three unit vectors. Since the
  -- frame is invertible, the resulting spatial matrix is forced.
  have matrixEquality : angularVelocityMatrix ω * frameMatrix motion t = frameVelocity d := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨point, value⟩ := velocities (Pi.single i 1)
    obtain ⟨_, action, _⟩ := describes (Pi.single i 1)
    rw [← Matrix.mulVec_mulVec, angularMatrixAction]
    exact action.symm.trans value
  have spatial : angularVelocityMatrix ω = spatialAngularMatrix d := by
    rw [spatialAngularMatrix, ← matrixEquality, mul_assoc, formula_10_40, mul_one]
  rw [instantaneousAngularVelocity, ← spatial, recoverAngularCoordinates]

abbrev UniqueInstantaneousAngularVelocity := @p087_l22

end
end Zorich.MathematicalAnalysis2.Chapter10
