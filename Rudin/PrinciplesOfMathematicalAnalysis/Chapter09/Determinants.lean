import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Matrices
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Matrix Module
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ)

theorem theorem_9_34 (ι : Type*) [Fintype ι] [DecidableEq ι] : (1 : Matrix ι ι ℝ).det = 1 := det_one
noncomputable abbrev IdentityDeterminant := @theorem_9_34

theorem theorem_9_34_linear (i : ι) (u v : ι → ℝ) (c : ℝ) :
    (A.updateCol i (u + v)).det = (A.updateCol i u).det + (A.updateCol i v).det ∧
    (A.updateCol i (c • u)).det = c * (A.updateCol i u).det :=
  ⟨det_updateCol_add _ _ _ _, det_updateCol_smul _ _ _ _⟩
noncomputable abbrev ColumnLinearity := @theorem_9_34_linear

theorem theorem_9_34_swap {i j : ι} (h : i ≠ j) :
    (A.submatrix id (Equiv.swap i j)).det = -A.det ∧
    ((∀ k, A k i = A k j) → A.det = 0) := by
  exact ⟨by simp [det_permute',Equiv.Perm.sign_swap h], det_zero_of_column_eq h⟩
noncomputable abbrev AlternatingColumns := @theorem_9_34_swap

theorem theorem_9_35 (A B : Matrix ι ι ℝ) : (B * A).det = B.det * A.det := det_mul B A
noncomputable abbrev DeterminantProduct := @theorem_9_35

theorem theorem_9_35_expansion :
    (B * A).det = ∑ p : ι → ι, (B.submatrix id p).det * ∏ i, A (p i) i := by
  simp only [det_apply', mul_apply, Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ,
    Finset.sum_mul, submatrix_apply, id_eq]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [Finset.prod_mul_distrib, mul_assoc]
noncomputable abbrev ProductColumnExpansion := @theorem_9_35_expansion

theorem theorem_9_36 : IsUnit A ↔ A.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
noncomputable abbrev NonsingularDeterminant := @theorem_9_36

theorem theorem_9_36_column {i j : ι} (h : i ≠ j) (c : ℝ) :
    (A.updateCol i (fun k => A k i + c * A k j)).det = A.det :=
  det_updateCol_add_smul_self A h c
noncomputable abbrev ColumnReplacement := @theorem_9_36_column

theorem remark_9_37 {X : Type*} [AddCommGroup X] [Module ℝ X] (b d : Basis ι ℝ X)
    (L : X →ₗ[ℝ] X) :
    let M := LinearMap.toMatrix d b (LinearMap.id : X →ₗ[ℝ] X)
    IsUnit M ∧ M * LinearMap.toMatrix d d L = LinearMap.toMatrix b b L * M ∧
    (LinearMap.toMatrix b b L).det = (LinearMap.toMatrix d d L).det := by
  dsimp only
  refine ⟨?_, ?_, by rw [LinearMap.det_toMatrix, LinearMap.det_toMatrix]⟩
  · refine ⟨⟨_, LinearMap.toMatrix b d (LinearMap.id : X →ₗ[ℝ] X), ?_, ?_⟩, rfl⟩ <;>
      rw [← LinearMap.toMatrix_comp] <;> simp
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    simp
noncomputable abbrev BasisInvariantDeterminant := @remark_9_37

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def jacobian_9_38 (f : X → X) (x : X) := (fderiv ℝ f x).toLinearMap.det
noncomputable abbrev JacobianDeterminant := @jacobian_9_38

theorem jacobian_9_38_inverse (f : X → X) (x : X) :
    IsUnit (fderiv ℝ f x).toLinearMap ↔ jacobian_9_38 f x ≠ 0 := by
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rfl
noncomputable abbrev JacobianInvertibility := @jacobian_9_38_inverse

theorem jacobian_9_38_implicit {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X × Y → X) (p : X × Y) :
    let L := ((fderiv ℝ f p).comp (.inl ℝ X Y)).toLinearMap
    IsUnit L ↔ L.det ≠ 0 := by
  dsimp only
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
noncomputable abbrev PartialJacobian := @jacobian_9_38_implicit

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
