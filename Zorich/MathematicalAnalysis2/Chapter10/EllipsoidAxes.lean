import Zorich.MathematicalAnalysis2.Chapter10.LinearTransformationNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal InnerProductSpace

abbrev EuclideanCoordinates (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m n : ℕ}

-- Allow zero semiaxes. A projection may carry the sphere onto a filled disk.
def centeredEllipsoid (axes : Fin m → EuclideanCoordinates n) : Set (EuclideanCoordinates n) :=
  {y | ∃ c : EuclideanCoordinates m, ‖c‖ = 1 ∧ (∑ i, c i • axes i) = y}

private theorem ellipsoidRadiusBound (axes : Fin m → EuclideanCoordinates n)
    (orthogonal : ∀ i j, i ≠ j → ⟪axes i, axes j⟫_ℝ = 0)
    (i : Fin m) (longest : ∀ j, ‖axes j‖ ≤ ‖axes i‖)
    (c : EuclideanCoordinates m) (unit : ‖c‖ = 1) :
    ‖∑ j, c j • axes j‖ ≤ ‖axes i‖ := by
  -- Squaring the distance to the center removes all mixed terms.
  have distance : ‖∑ j, c j • axes j‖ ^ 2 = ∑ j, (c j)^2 * ‖axes j‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    · intro k _ different
      rw [real_inner_smul_left, real_inner_smul_right, orthogonal j k different.symm,
        mul_zero, mul_zero]
    · exact fun absent => (absent (Finset.mem_univ j)).elim
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [distance]
  calc
    _ ≤ ∑ j, (c j)^2 * ‖axes i‖^2 := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (longest j) 2) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, unit, one_pow, one_mul]

-- PDF 70:11–15. The norm is the length of the largest semiaxis.
theorem p070_l11 (A : EuclideanCoordinates m →ₗ[ℝ] EuclideanCoordinates n) :
    ∃ axes : Fin m → EuclideanCoordinates n,
      (∀ i j, i ≠ j → ⟪axes i, axes j⟫_ℝ = 0) ∧
      A '' {x | ‖x‖ = 1} = centeredEllipsoid axes ∧
      linearTransformationNorm A = (⨆ i, ENNReal.ofReal ‖axes i‖) ∧
      (0 < m → ∃ i, linearTransformationNorm A = ENNReal.ofReal ‖axes i‖) := by
  -- Take orthonormal coordinates in which the squared distance ‖A x‖² is diagonal.
  have symmetric := LinearMap.isSymmetric_adjoint_comp_self A
  have dimension : Module.finrank ℝ (EuclideanCoordinates m) = m := finrank_euclideanSpace_fin
  let basis := symmetric.eigenvectorBasis dimension
  let axes := fun i => A (basis i)
  have orthogonal (i j : Fin m) (different : i ≠ j) : ⟪axes i, axes j⟫_ℝ = 0 := by
    change ⟪A (basis i), A (basis j)⟫_ℝ = 0
    rw [← LinearMap.adjoint_inner_left A]
    change ⟪(LinearMap.adjoint A ∘ₗ A) (basis i), basis j⟫_ℝ = 0
    rw [symmetric.apply_eigenvectorBasis dimension i, real_inner_smul_left,
      basis.orthonormal.inner_eq_zero different, mul_zero]
  have expansion (c : EuclideanCoordinates m) : A (basis.repr.symm c) = ∑ i, c i • axes i := by
    rw [← basis.sum_repr_symm c, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul A _ _
  have image : A '' {x | ‖x‖ = 1} = centeredEllipsoid axes := by
    ext y
    constructor
    · rintro ⟨x, (unit : ‖x‖ = 1), rfl⟩
      refine ⟨basis.repr x, (basis.repr.norm_map x).trans unit, ?_⟩
      rw [← expansion, basis.repr.symm_apply_apply]
    · rintro ⟨c, unit, rfl⟩
      exact ⟨basis.repr.symm c, (basis.repr.symm.norm_map c).trans unit, expansion c⟩
  -- By (10.26) we need precisely the supremum of distances on this ellipsoid.
  have radius : linearTransformationNorm A = ⨆ i, ENNReal.ofReal ‖axes i‖ := by
    rw [(formula_10_26 A).1.trans (formula_10_26 A).2]
    apply le_antisymm
    · apply iSup₂_le
      intro x unit
      have positive : 0 < m := by
        by_contra nonpositive
        have zero : x = 0 := by
          ext i
          exact (nonpositive (Nat.zero_lt_of_lt i.isLt)).elim
        simp [zero] at unit
      letI : Nonempty (Fin m) := ⟨⟨0, positive⟩⟩
      obtain ⟨i, longest⟩ := Finite.exists_max (fun j => ‖axes j‖)
      have member : A x ∈ centeredEllipsoid axes := by
        rw [← image]
        exact ⟨x, unit, rfl⟩
      obtain ⟨c, unitCoordinates, equation⟩ := member
      rw [← equation]
      exact le_iSup_of_le i (ENNReal.ofReal_le_ofReal
        (ellipsoidRadiusBound axes orthogonal i longest c unitCoordinates))
    · exact iSup_le fun i => le_iSup₂_of_le (basis i) (basis.orthonormal.1 i) le_rfl
  refine ⟨axes, orthogonal, image, radius, ?_⟩
  intro positive
  letI : Nonempty (Fin m) := ⟨⟨0, positive⟩⟩
  obtain ⟨i, largest⟩ := Finite.exists_max (fun j => ENNReal.ofReal ‖axes j‖)
  exact ⟨i, radius.trans (le_antisymm (iSup_le largest)
    (le_iSup (fun j => ENNReal.ofReal ‖axes j‖) i))⟩

abbrev EllipsoidSemiaxes := @p070_l11

end
end Zorich.MathematicalAnalysis2.Chapter10
