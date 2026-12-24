import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity
import Zorich.MathematicalAnalysis2.Chapter10.EllipsoidAxes

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 77:19–20. Keep the arity separate from the dimension n.
-- By Exercise 1(b) finite dimension already gives joint continuity,
-- so the hypothesis at one point can be dropped in the proof.
theorem exercise_10_2_3 {n arity : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : (Fin arity → EuclideanCoordinates n) → Y} (linear : definition_10_2_2 ℝ A) :
    (∃ x, ContinuousAt A x) → ∀ x, ContinuousAt A x := by
  intro _ x
  have everywhere : Continuous A := exercise_10_2_1_b linear
  exact everywhere.continuousAt

abbrev EuclideanMultilinearContinuityEverywhere := @exercise_10_2_3

open scoped InnerProductSpace

variable {n : ℕ} (A : Module.End ℝ (EuclideanCoordinates n))

-- Keep the product in the printed order A A*. Move A to the
-- other side of the scalar product to obtain a squared length.
theorem adjointSquaredLength (x : EuclideanCoordinates n) :
    ‖LinearMap.adjoint A x‖ ^ 2 = ⟪(A ∘ₗ LinearMap.adjoint A) x, x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, LinearMap.adjoint_inner_right, LinearMap.comp_apply]

-- PDF 77:21–24. An eigenvector has strictly positive squared length.
theorem exercise_10_2_4_a {μ : ℝ}
    (eigenvalue : Module.End.HasEigenvalue (A ∘ₗ LinearMap.adjoint A) μ) : 0 ≤ μ := by
  obtain ⟨x, eigenvector⟩ := eigenvalue.exists_hasEigenvector
  have positive : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr eigenvector.2) 2
  have identity := adjointSquaredLength A x
  rw [eigenvector.apply_eq_smul, real_inner_smul_left, real_inner_self_eq_norm_sq] at identity
  exact nonneg_of_mul_nonneg_left (identity ▸ sq_nonneg (‖LinearMap.adjoint A x‖)) positive

abbrev NonnegativeEigenvaluesOfSelfTimesAdjoint := @exercise_10_2_4_a

end Zorich.MathematicalAnalysis2.Chapter10
