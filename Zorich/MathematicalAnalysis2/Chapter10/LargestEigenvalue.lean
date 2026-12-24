import Zorich.MathematicalAnalysis2.Chapter10.EuclideanOperators
import Zorich.MathematicalAnalysis2.Chapter10.InnerProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped InnerProductSpace ENNReal

variable {n : ℕ} (A : Module.End ℝ (EuclideanCoordinates n))

-- In orthonormal eigenvector coordinates for A A*, the squared length
-- of A* y is a sum of coordinate squares weighted by eigenvalues.
private theorem adjointLengthBound {μ : ℝ}
    (largest : IsGreatest {r : ℝ | Module.End.HasEigenvalue (A ∘ₗ LinearMap.adjoint A) r} μ)
    (y : EuclideanCoordinates n) : ‖LinearMap.adjoint A y‖ ≤ Real.sqrt μ * ‖y‖ := by
  have symmetric := LinearMap.isSymmetric_self_comp_adjoint A
  have dimension : Module.finrank ℝ (EuclideanCoordinates n) = n := finrank_euclideanSpace_fin
  let basis := symmetric.eigenvectorBasis dimension
  have nonnegative := exercise_10_2_4_a A largest.1
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [adjointSquaredLength, mul_pow, Real.sq_sqrt nonnegative]
  rw [← basis.repr.inner_map_map, ← basis.repr.norm_map y, PiLp.inner_apply,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have bound : symmetric.eigenvalues dimension i ≤ μ :=
    largest.2 (symmetric.hasEigenvalue_eigenvalues dimension i)
  rw [symmetric.eigenvectorBasis_apply_self_apply dimension, RCLike.inner_apply]
  simp only [RCLike.conj_to_real, RCLike.ofReal_real_eq_id, id_eq]
  convert mul_le_mul_of_nonneg_right bound (sq_nonneg (basis.repr y i)) using 1
  ring

-- Use the natural Euclidean norm to take square roots in (10.16).
private theorem euclideanInnerBound (x y : EuclideanCoordinates n) :
    ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := by
  have squared := formula_10_16 (realInnerProductLaws (EuclideanCoordinates n)) x y
  change ‖⟪x, y⟫_ℝ‖ ^ 2 ≤ ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ at squared
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at squared
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp squared

-- Move A across the inner product. Apply the Cauchy–Bunyakovskii inequality and
-- the preceding bound to A x for each unit vector x.
private theorem normUpperBound {μ : ℝ}
    (largest : IsGreatest {r : ℝ | Module.End.HasEigenvalue (A ∘ₗ LinearMap.adjoint A) r} μ) :
    linearTransformationNorm A ≤ ENNReal.ofReal (Real.sqrt μ) := by
  rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
  apply iSup₂_le
  intro x unit
  apply ENNReal.ofReal_le_ofReal
  by_cases zero : A x = 0
  · rw [zero, norm_zero]
    exact Real.sqrt_nonneg μ
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr zero)
  calc
    ‖A x‖ * ‖A x‖ = ⟪x, LinearMap.adjoint A (A x)⟫_ℝ := by
      rw [LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, sq]
    _ ≤ ‖x‖ * ‖LinearMap.adjoint A (A x)‖ := euclideanInnerBound _ _
    _ ≤ _ := by
      rw [unit, one_mul]
      exact adjointLengthBound A largest (A x)

-- For a positive largest eigenvalue, take x = A* y where y is a
-- corresponding eigenvector. The dilation ratio at x realizes the bound.
theorem normAtLargestEigenvalue {μ : ℝ}
    (largest : IsGreatest {r : ℝ | Module.End.HasEigenvalue (A ∘ₗ LinearMap.adjoint A) r} μ) :
    linearTransformationNorm A = ENNReal.ofReal (Real.sqrt μ) := by
  refine le_antisymm (normUpperBound A largest) ?_
  have nonnegative := exercise_10_2_4_a A largest.1
  rcases nonnegative.eq_or_lt with zero | positive
  · simp [← zero]
  obtain ⟨y, eigenvector⟩ := Module.End.HasEigenvalue.exists_hasEigenvector largest.1
  have length : ‖LinearMap.adjoint A y‖ = Real.sqrt μ * ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [adjointSquaredLength, eigenvector.apply_eq_smul, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mul_pow, Real.sq_sqrt nonnegative]
  have nonzero : LinearMap.adjoint A y ≠ 0 := by
    apply norm_pos_iff.mp
    rw [length]
    exact mul_pos (Real.sqrt_pos.mpr positive) (norm_pos_iff.mpr eigenvector.2)
  rw [(formula_10_26 A).1]
  refine le_iSup₂_of_le (LinearMap.adjoint A y) nonzero ?_
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (norm_pos_iff.mpr nonzero)).mpr
  change _ ≤ ‖(A ∘ₗ LinearMap.adjoint A) y‖
  rw [length, ← mul_assoc, Real.mul_self_sqrt nonnegative, eigenvector.apply_eq_smul,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg nonnegative]

-- PDF 77:25. In the nondecreasing list the final entry is greatest.
-- A list with a final entry has positive length, written here as m+1.
theorem exercise_10_2_4_b {m : ℕ} (T : Module.End ℝ (EuclideanCoordinates (m + 1)))
    (values : Fin (m + 1) → ℝ) (ordered : Monotone values)
    (complete : Set.range values = {r : ℝ | Module.End.HasEigenvalue (T ∘ₗ LinearMap.adjoint T) r}) :
    linearTransformationNorm T = ENNReal.ofReal (Real.sqrt (values (Fin.last m))) := by
  apply normAtLargestEigenvalue
  rw [← complete]
  refine ⟨Set.mem_range_self _, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact ordered (Fin.le_last i)

abbrev NormFromLargestEigenvalue := @exercise_10_2_4_b

end
end Zorich.MathematicalAnalysis2.Chapter10
