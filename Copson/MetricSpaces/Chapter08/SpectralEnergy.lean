import Copson.MetricSpaces.Chapter08.FiniteSystems
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace

noncomputable section
open Matrix Polynomial
open scoped Matrix
namespace Copson.MetricSpaces.Chapter08

variable {n : ℕ}

private lemma entryEnergy (A : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, ‖A i j‖^2) = (Matrix.trace (A * Aᴴ)).re := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma changeCoordinates (A U : Matrix (Fin n) (Fin n) ℂ) (inverse : U * Uᴴ = 1) :
    let B := Uᴴ * (A * U)
    B.charpoly = A.charpoly ∧ (∑ i, ∑ j, ‖B i j‖^2) = ∑ i, ∑ j, ‖A i j‖^2 := by
  intro B
  constructor
  · unfold B
    rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc, inverse, Matrix.mul_one]
  · have product : B * Bᴴ = Uᴴ * (A * Aᴴ) * U := by
      unfold B
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, inverse, Matrix.one_mul]
    rw [entryEnergy, entryEnergy, product, Matrix.trace_mul_cycle, inverse, Matrix.one_mul]

private lemma firstEigenline (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    ∃ (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (z : ℂ),
      B.charpoly = A.charpoly ∧ (∑ i, ∑ j, ‖B i j‖^2) = (∑ i, ∑ j, ‖A i j‖^2) ∧
      B 0 0 = z ∧ ∀ i, i ≠ 0 → B i 0 = 0 := by
  classical
  obtain ⟨z, eigenvalue⟩ := Module.End.exists_eigenvalue (Matrix.toEuclideanLin A)
  obtain ⟨v, eigenvector⟩ := eigenvalue.exists_hasEigenvector
  let w := (‖v‖⁻¹ : ℂ) • v
  have unit : ‖w‖ = 1 := norm_smul_inv_norm eigenvector.2
  have action : Matrix.toEuclideanLin A w = z • w := by
    unfold w
    rw [map_smul, eigenvector.apply_eq_smul, smul_comm]
  let line : Set (Fin (n+1)) := {0}
  have orthogonal : Orthonormal ℂ (line.restrict (fun _ => w)) := by
    refine ⟨fun _ => unit, fun i j different => ?_⟩
    exact (different (Subtype.ext ((show i.val = 0 from i.property).trans
      (show j.val = 0 from j.property).symm))).elim
  obtain ⟨basis, agrees⟩ := orthogonal.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace])
  let standard := EuclideanSpace.basisFun (Fin (n+1)) ℂ
  let U := standard.toBasis.toMatrix basis
  have left : Uᴴ * U = 1 := standard.toMatrix_orthonormalBasis_conjTranspose_mul_self basis
  have right : U * Uᴴ = 1 := standard.toMatrix_orthonormalBasis_self_mul_conjTranspose basis
  let B := Uᴴ * (A * U)
  have first : U *ᵥ Pi.single 0 1 = w.ofLp := by
    rw [mulVec_single_one]
    funext i
    change standard.toBasis.toMatrix basis i 0 = w i
    rw [Module.Basis.toMatrix_apply, agrees 0 (Set.mem_singleton 0)]
    exact standard.coe_toBasis_repr_apply w i
  have multiply : A *ᵥ (U *ᵥ Pi.single 0 1) = z • (U *ᵥ Pi.single 0 1) := by
    rw [first]
    exact congrArg WithLp.ofLp action
  have column : B.col 0 = z • Pi.single 0 1 := by
    unfold B
    rw [← mulVec_single_one, ← mulVec_mulVec, ← mulVec_mulVec, multiply, mulVec_smul,
      mulVec_mulVec, left, one_mulVec]
  obtain ⟨polynomial, energy⟩ := changeCoordinates A U right
  refine ⟨B, z, polynomial, energy, ?_, fun i nonzero => ?_⟩
  · change B.col 0 0 = z
    simp [column]
  · change B.col 0 i = 0
    simp [column, Pi.single_apply, nonzero]

private lemma removeEigenline (B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (z : ℂ)
    (corner : B 0 0 = z) (zeros : ∀ i, i ≠ 0 → B i 0 = 0) :
    B.charpoly = (X - C z) * (B.submatrix Fin.succ Fin.succ).charpoly := by
  have tail : (charmatrix B).submatrix Fin.succ Fin.succ =
      charmatrix (B.submatrix Fin.succ Fin.succ) := by
    ext i j : 1
    by_cases same : i = j
    · subst j; simp
    · rw [submatrix_apply, charmatrix_apply_ne _ _ _ (by simpa using same),
        charmatrix_apply_ne _ _ _ same, submatrix_apply]
  rw [Matrix.charpoly, Matrix.det_succ_column_zero, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
  · rw [show (0 : Fin (n+1)).succAbove = Fin.succ by funext i; exact Fin.zero_succAbove i,
      tail, charmatrix_apply_eq, corner]
    simp [Matrix.charpoly]
  · intro i _ nonzero
    simp [charmatrix_apply_ne _ _ _ nonzero, zeros i nonzero]

theorem p123_l15 (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.charpoly.roots.map (fun z => ‖z‖^2)).sum ≤ ∑ i, ∑ j, ‖A i j‖^2 := by
  induction n with
  | zero => simp [Matrix.charpoly_isEmpty]
  | succ n previous =>
    obtain ⟨B, z, polynomial, energy, corner, zeros⟩ := firstEigenline A
    let tail := B.submatrix Fin.succ Fin.succ
    have factor : B.charpoly = (X - C z) * tail.charpoly := removeEigenline B z corner zeros
    have nonzero : (X - C z) * tail.charpoly ≠ 0 := factor ▸ B.charpoly_monic.ne_zero
    rw [← polynomial, ← energy, factor, Polynomial.roots_mul nonzero, Polynomial.roots_X_sub_C,
      Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Fin.sum_univ_succ]
    refine add_le_add ?_ ((previous tail).trans (Finset.sum_le_sum fun i _ => ?_))
    · rw [Fin.sum_univ_succ, corner]
      exact le_add_of_nonneg_right (by positivity)
    · rw [Fin.sum_univ_succ (fun j => ‖B i.succ j‖^2)]
      exact le_add_of_nonneg_left (sq_nonneg _)
abbrev EigenvalueEnergyWithMultiplicity := @p123_l15

end Copson.MetricSpaces.Chapter08
