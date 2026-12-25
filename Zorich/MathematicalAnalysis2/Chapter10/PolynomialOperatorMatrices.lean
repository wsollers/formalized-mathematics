import Zorich.MathematicalAnalysis2.Chapter10.PolynomialExponential
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.FieldSimp

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Polynomial Module

-- PDF 88:51–55. Exact degree n excludes the zero polynomial.
-- Even for degree at most n, a basis needs n+1 vectors.
theorem exercise_10_3_1_c_obstruction (n : ℕ) :
    (¬ ∃ V : Submodule ℝ ℝ[X], ∀ P, P ∈ V ↔ P.degree = n) ∧
    ¬ Nonempty (Basis (Fin n) ℝ (degreeLT ℝ (n + 1))) := by
  constructor
  · rintro ⟨V, membership⟩
    have zero := (membership 0).mp V.zero_mem
    simp at zero
  rintro ⟨basis⟩
  have size := (finrank_eq_card_basis basis).symm.trans
    (finrank_eq_card_basis (degreeLT.basis ℝ (n + 1)))
  simp at size

-- Number the printed vectors from zero in Lean. Their exponents
-- decrease from n−1 to zero.
private def reciprocalFactorial {n : ℕ} (i : Fin n) : ℝˣ :=
  (Units.mk0 (i.rev.val.factorial : ℝ) (by exact_mod_cast i.rev.val.factorial_ne_zero))⁻¹

def descendingPolynomialBasis (n : ℕ) : Basis (Fin n) ℝ (degreeLT ℝ n) :=
  ((degreeLT.basis ℝ n).reindex Fin.revPerm).unitsSMul reciprocalFactorial

variable {n : ℕ}

theorem descendingPolynomialBasisValue (i : Fin n) :
    (descendingPolynomialBasis n i).val =
      (i.rev.val.factorial : ℝ)⁻¹ • (X ^ i.rev.val : ℝ[X]) := by
  rw [descendingPolynomialBasis, Basis.unitsSMul_apply, Units.smul_def, Basis.reindex_apply,
    Submodule.coe_smul_of_tower, degreeLT.basis_val]
  rfl

private theorem descendingCoordinates (P : degreeLT ℝ n) (i : Fin n) :
    (descendingPolynomialBasis n).repr P i =
      (i.rev.val.factorial : ℝ) * P.val.coeff i.rev.val := by
  rw [descendingPolynomialBasis, Basis.repr_unitsSMul, reciprocalFactorial, inv_inv,
    Units.smul_def, Basis.repr_reindex_apply, degreeLT.basis_repr]
  rfl

def restrictedDerivative (n : ℕ) : End ℝ (degreeLT ℝ n) :=
  (derivative : End ℝ ℝ[X]).restrict (p := degreeLT ℝ n) (q := degreeLT ℝ n)
    fun _ member => mem_degreeLT.mpr (degree_derivative_le.trans_lt (mem_degreeLT.mp member))

def restrictedTranslation (a : ℝ) (n : ℕ) : End ℝ (degreeLT ℝ n) :=
  (taylorLinearEquiv a n).toLinearMap

-- Differentiating Xᵐ/m! gives the next vector down the list.
private theorem derivativeEntry (i j : Fin n) :
    LinearMap.toMatrix (descendingPolynomialBasis n) (descendingPolynomialBasis n)
      (restrictedDerivative n) i j = if i.val = j.val + 1 then 1 else 0 := by
  rw [LinearMap.toMatrix_apply, descendingCoordinates]
  change _ * (derivative (descendingPolynomialBasis n j).val).coeff i.rev.val = _
  rw [descendingPolynomialBasisValue, map_smul, coeff_smul, smul_eq_mul,
    coeff_derivative, coeff_X_pow]
  by_cases next : i.val = j.val + 1
  · have shift : i.rev.val + 1 = j.rev.val := by
      simp only [Fin.val_rev]
      omega
    rw [if_pos next, if_pos shift, one_mul, ← shift, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have nonzero : (i.rev.val.factorial : ℝ) ≠ 0 := by exact_mod_cast i.rev.val.factorial_ne_zero
    field_simp
  have different : i.rev.val + 1 ≠ j.rev.val := by
    simp only [Fin.val_rev]
    omega
  rw [if_neg next, if_neg different, zero_mul, mul_zero, mul_zero]

-- In the translated column of degree q, restoring the factorial of
-- the row of degree p leaves a^(q−p)/(q−p)!.
private theorem translatedCoefficient (a : ℝ) {p q : ℕ} (order : p ≤ q) :
    (p.factorial : ℝ) * ((q.factorial : ℝ)⁻¹ * (a ^ (q - p) * q.choose p)) =
      a ^ (q - p) / (q - p).factorial := by
  have factorial : (q.choose p : ℝ) * p.factorial * (q - p).factorial = q.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial order
  have denominator : (q.factorial : ℝ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have difference : ((q - p).factorial : ℝ) ≠ 0 := by exact_mod_cast (q - p).factorial_ne_zero
  field_simp
  rw [← factorial]
  ring

private theorem translationEntry (a : ℝ) (i j : Fin n) :
    LinearMap.toMatrix (descendingPolynomialBasis n) (descendingPolynomialBasis n)
      (restrictedTranslation a n) i j =
        if j ≤ i then a ^ (i.val - j.val) / (i.val - j.val).factorial else 0 := by
  rw [LinearMap.toMatrix_apply, descendingCoordinates]
  change _ * (taylor a (descendingPolynomialBasis n j).val).coeff i.rev.val = _
  rw [descendingPolynomialBasisValue, map_smul, coeff_smul, smul_eq_mul,
    taylor_apply, X_pow_comp, coeff_X_add_C_pow]
  by_cases below : j ≤ i
  · have order : i.rev.val ≤ j.rev.val := Fin.rev_le_rev.mpr below
    have distance : j.rev.val - i.rev.val = i.val - j.val := by
      simp only [Fin.val_rev]
      omega
    rw [if_pos below, translatedCoefficient a order, distance]
  have above : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr (lt_of_not_ge below)
  rw [if_neg below, Nat.choose_eq_zero_of_lt above, Nat.cast_zero, mul_zero, mul_zero, mul_zero]

-- Columns are images of basis vectors. Taking n+1 in place of n
-- includes the missing highest power and treats degree at most n.
theorem exercise_10_3_1_c_corrected (a : ℝ) (n : ℕ) :
    (∀ P : degreeLT ℝ n, (restrictedTranslation a n P).val =
      polynomialDerivativeExponential a P.val) ∧
    LinearMap.toMatrix (descendingPolynomialBasis n) (descendingPolynomialBasis n)
      (restrictedDerivative n) =
        Matrix.of (fun i j : Fin n => if i.val = j.val + 1 then 1 else 0) ∧
    LinearMap.toMatrix (descendingPolynomialBasis n) (descendingPolynomialBasis n)
      (restrictedTranslation a n) =
        Matrix.of (fun i j : Fin n => if j ≤ i then
          a ^ (i.val - j.val) / (i.val - j.val).factorial else 0) := by
  refine ⟨?_, Matrix.ext (derivativeEntry (n := n)), Matrix.ext (translationEntry a)⟩
  intro P
  rw [(exercise_10_3_1_b_corrected a).2.1]
  rfl

abbrev PrintedPolynomialBasisObstruction := exercise_10_3_1_c_obstruction
abbrev MatricesOfDifferentiationAndTranslation := exercise_10_3_1_c_corrected

end
end Zorich.MathematicalAnalysis2.Chapter10
