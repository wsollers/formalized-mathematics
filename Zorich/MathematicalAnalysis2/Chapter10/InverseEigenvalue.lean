import Zorich.MathematicalAnalysis2.Chapter10.LargestEigenvalue

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped InnerProductSpace ENNReal

variable {n : ℕ} (A : EuclideanCoordinates n ≃ₗ[ℝ] EuclideanCoordinates n)

-- The adjoint of the inverse cancels the adjoint. Verify this
-- directly by pairing with an arbitrary vector.
private theorem cancelAdjoints (y : EuclideanCoordinates n) :
    LinearMap.adjoint A.symm.toLinearMap (LinearMap.adjoint A.toLinearMap y) = y := by
  apply ext_inner_right ℝ
  intro x
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left]
  change ⟪y, A (A.symm x)⟫_ℝ = _
  rw [A.apply_symm_apply]

-- If y is an eigenvector of A A*, then A⁻¹ y is an eigenvector
-- of A⁻¹ (A⁻¹)*. In particular the eigenvalue cannot be zero.
private theorem reciprocalEigenvalue {μ : ℝ}
    (eigenvalue : Module.End.HasEigenvalue (A.toLinearMap ∘ₗ LinearMap.adjoint A.toLinearMap) μ) :
    0 < μ ∧ Module.End.HasEigenvalue
      (A.symm.toLinearMap ∘ₗ LinearMap.adjoint A.symm.toLinearMap) μ⁻¹ := by
  obtain ⟨y, eigenvector⟩ := eigenvalue.exists_hasEigenvector
  have nonzero : A.symm y ≠ 0 := (map_ne_zero_iff A.symm A.symm.injective).mpr eigenvector.2
  have relation : LinearMap.adjoint A.toLinearMap y = μ • A.symm y := by
    have equation := congrArg A.symm eigenvector.apply_eq_smul
    change A.symm (A (LinearMap.adjoint A.toLinearMap y)) = A.symm (μ • y) at equation
    rwa [A.symm_apply_apply, map_smul] at equation
  have scaled := cancelAdjoints A y
  rw [relation, map_smul] at scaled
  have positive : 0 < μ := by
    refine lt_of_le_of_ne (exercise_10_2_4_a _ eigenvalue) ?_
    intro zero
    rw [← zero, zero_smul] at scaled
    exact eigenvector.2 scaled.symm
  refine ⟨positive, Module.End.hasEigenvalue_of_hasEigenvector (x := A.symm y)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, nonzero⟩⟩
  apply (eq_inv_smul_iff₀ positive.ne').mpr
  change μ • A.symm (LinearMap.adjoint A.symm.toLinearMap (A.symm y)) = A.symm y
  rw [← map_smul, scaled]

-- PDF 77:26–27. Taking reciprocals reverses the order, so the
-- greatest eigenvalue for the inverse comes from the first entry.
theorem exercise_10_2_4_c {m : ℕ}
    (T : EuclideanCoordinates (m + 1) ≃ₗ[ℝ] EuclideanCoordinates (m + 1))
    (values : Fin (m + 1) → ℝ) (ordered : Monotone values)
    (complete : Set.range values =
      {r : ℝ | Module.End.HasEigenvalue (T.toLinearMap ∘ₗ LinearMap.adjoint T.toLinearMap) r}) :
    linearTransformationNorm T.symm.toLinearMap = ENNReal.ofReal (1 / Real.sqrt (values 0)) := by
  have smallest : IsLeast
      {r : ℝ | Module.End.HasEigenvalue (T.toLinearMap ∘ₗ LinearMap.adjoint T.toLinearMap) r}
      (values 0) := by
    rw [← complete]
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ordered (Fin.zero_le i)
  obtain ⟨positive, first⟩ := reciprocalEigenvalue T smallest.1
  rw [one_div, ← Real.sqrt_inv]
  apply normAtLargestEigenvalue
  refine ⟨first, ?_⟩
  intro ν eigenvalue
  obtain ⟨positiveInverse, original⟩ := reciprocalEigenvalue T.symm eigenvalue
  have bound := (inv_le_inv₀ (inv_pos.mpr positiveInverse) positive).mpr (smallest.2 original)
  rwa [inv_inv] at bound

abbrev InverseNormFromSmallestEigenvalue := @exercise_10_2_4_c

end
end Zorich.MathematicalAnalysis2.Chapter10
