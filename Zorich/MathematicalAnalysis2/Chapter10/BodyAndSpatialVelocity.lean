import Zorich.MathematicalAnalysis2.Chapter10.BodyAngularVelocity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix.Norms.L2Operator ContDiff Matrix

-- PDF 89:51–52. A fixed point x in the moving frame has radius r = Ox
-- in the spatial frame. Express the velocity in each frame separately.
theorem exercise_10_3_5_e_corrected (motion : TopMotion)
    (smooth : ContDiff ℝ ∞ (frameMatrix motion)) (t : ℝ) (x : Fin 3 → ℝ) :
    let r := fun s => frameMatrix motion s *ᵥ x
    ∃ d : definition_10_3_1 Set.univ r t ℝ,
      (differentialAt d).val 1 =
        (deriv (frameMatrix motion) t * ((motion t)⁻¹).val) *ᵥ r t ∧
      ((motion t)⁻¹).val *ᵥ (differentialAt d).val 1 = bodyAngularMatrix motion t *ᵥ x := by
  obtain ⟨frame, value⟩ := textbookTimeDerivative ((smooth.differentiable (by simp) t).hasDerivAt)
  obtain ⟨d, velocity⟩ := (example_10_3_8 frame).1 x
  have rate : frameVelocity frame = deriv (frameMatrix motion) t := value
  have inverse : ((motion t)⁻¹).val * frameMatrix motion t = 1 :=
    congrArg Subtype.val (inv_mul_cancel (motion t))
  refine ⟨d, ?_, ?_⟩
  · rw [velocity, rate, Matrix.mulVec_mulVec, mul_assoc, inverse, mul_one]
  · rw [velocity, rate, Matrix.mulVec_mulVec, bodyAngularMatrix]

-- Choose the initial moving axes e₃, e₁, e₂ and rotate about e₃.
-- The first moving axis is stationary.
private def tiltedRotation (t : ℝ) : FrameMatrix :=
  !![0, Real.cos t, -Real.sin t; 0, Real.sin t, Real.cos t; 1, 0, 0]

private def tiltedMotion : TopMotion := fun t => ⟨tiltedRotation t, by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tiltedRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [tiltedRotation, Matrix.det_fin_three]
    nlinarith [Real.sin_sq_add_cos_sq t]⟩

private def fixedAxis : FrameMatrix := !![0, 0, 0; 0, 0, 0; 1, 0, 0]
private def cosinePart : FrameMatrix := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
private def sinePart : FrameMatrix := !![0, 0, -1; 0, 1, 0; 0, 0, 0]

private theorem tiltedFormula : frameMatrix tiltedMotion =
    fun t => fixedAxis + Real.cos t • cosinePart + Real.sin t • sinePart := by
  funext t
  change tiltedRotation t = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltedRotation, fixedAxis, cosinePart, sinePart]

private theorem tiltedSmooth : ContDiff ℝ ∞ (frameMatrix tiltedMotion) := by
  rw [tiltedFormula]
  exact (contDiff_const.add (Real.contDiff_cos.smul_const cosinePart)).add
    (Real.contDiff_sin.smul_const sinePart)

private theorem tiltedVelocity : deriv (frameMatrix tiltedMotion) 0 = sinePart := by
  rw [tiltedFormula]
  have derivative := ((hasDerivAt_const (0 : ℝ) fixedAxis).add
    ((Real.hasDerivAt_cos 0).smul_const cosinePart)).add ((Real.hasDerivAt_sin 0).smul_const sinePart)
  simpa using derivative.deriv

-- For x = e₁ the spatial position is e₃. Its actual velocity is
-- zero, whereas the printed product at time zero gives −e₂.
theorem exercise_10_3_5_e_obstruction :
    ∃ motion : TopMotion, ContDiff ℝ ∞ (frameMatrix motion) ∧
      ∃ (x : Fin 3 → ℝ) (d : definition_10_3_1 Set.univ
        (fun s => frameMatrix motion s *ᵥ x) 0 ℝ),
        (differentialAt d).val 1 ≠ bodyAngularMatrix motion 0 *ᵥ (frameMatrix motion 0 *ᵥ x) := by
  let x : Fin 3 → ℝ := ![1, 0, 0]
  obtain ⟨d, velocity, _⟩ := exercise_10_3_5_e_corrected tiltedMotion tiltedSmooth 0 x
  refine ⟨tiltedMotion, tiltedSmooth, x, d, ?_⟩
  have inverse : ((tiltedMotion 0)⁻¹).val = (tiltedRotation 0).transpose := rfl
  have position : frameMatrix tiltedMotion 0 *ᵥ x = ![0, 0, 1] := by
    change tiltedRotation 0 *ᵥ x = _
    funext i
    fin_cases i <;> simp [tiltedRotation, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  dsimp only at velocity
  rw [velocity, bodyAngularMatrix, tiltedVelocity, inverse, position,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  intro same
  have second := congrFun same 1
  simp [tiltedRotation, sinePart, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at second

abbrev SpatialVelocityCounterexample := exercise_10_3_5_e_obstruction
abbrev VelocityInBodyAndSpatialFrames := exercise_10_3_5_e_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
