import Zorich.MathematicalAnalysis2.Chapter10.SkewMatrixLieAlgebra

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

-- Read the (3,2), (1,3) and (2,1) entries of the commutator of
-- the two displayed matrices, in that order.
private theorem angularCommutatorCoordinates (u v : Fin 3 → ℝ) :
    angularCoordinates (angularVelocityMatrix u * angularVelocityMatrix v -
      angularVelocityMatrix v * angularVelocityMatrix u) = crossProduct u v := by
  funext i
  rw [cross_apply]
  fin_cases i <;> simp [angularCoordinates, angularVelocityMatrix] <;> ring

-- PDF 89:30–43. The linear equivalence of Example 8 already has
-- the given inverse. The commutator corresponds to the cross product.
theorem exercise_10_3_5_b :
    ∃ coordinates : skewFrameMatrices ≃ₗ[ℝ] (Fin 3 → ℝ),
      (∀ ω, (coordinates.symm ω).val = angularVelocityMatrix ω) ∧
      ∀ A B, coordinates (skewCommutator A B) = crossProduct (coordinates A) (coordinates B) := by
  refine ⟨angularParameters, fun _ => rfl, ?_⟩
  intro A B
  have identity :=
    angularCommutatorCoordinates (angularCoordinates A.val) (angularCoordinates B.val)
  rw [reconstructSkewMatrix A.property, reconstructSkewMatrix B.property] at identity
  exact identity

abbrev AngularCoordinatesLieIsomorphism := exercise_10_3_5_b

end
end Zorich.MathematicalAnalysis2.Chapter10
