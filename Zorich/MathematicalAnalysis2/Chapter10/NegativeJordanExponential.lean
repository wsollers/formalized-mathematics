import Zorich.MathematicalAnalysis2.Chapter10.MatrixExponentialSymmetries
import Zorich.MathematicalAnalysis2.Chapter10.ExponentialOfSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable {K : Type*} [RCLike K] {n : ℕ}

-- Transfer Exercise 2(b) to the usual coordinate matrices.
theorem exponentialOfCommutingMatrices {A B : Matrix (Fin n) (Fin n) K}
    (commute : Commute A B) :
    matrixExponential (A + B) = matrixExponential A * matrixExponential B := by
  have add : matrixOperator (A + B) = matrixOperator A + matrixOperator B := by
    rw [matrixOperator, map_add, map_add]
    rfl
  have operators : Commute (matrixOperator A) (matrixOperator B) := by
    have products := congrArg Matrix.toLin' commute.eq
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul] at products
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun products x
  unfold matrixExponential
  rw [add, exercise_10_3_2_b operators, ContinuousLinearMap.toLinearMap_mul,
    LinearMap.toMatrix'_mul]

-- For a real square B², its upper-right and lower-left entries
-- have the common factor B₁₁ + B₂₂.
private theorem noRealSquare (B : Matrix (Fin 2) (Fin 2) ℝ) :
    B * B ≠ !![-1, 0; 1, -1] := by
  intro square
  have diagonal := congrArg (fun M => M 0 0) square
  have upper := congrArg (fun M => M 0 1) square
  have lower := congrArg (fun M => M 1 0) square
  simp [Matrix.mul_apply, Fin.sum_univ_two] at diagonal upper lower
  have trace : B 0 0 + B 1 1 ≠ 0 := by
    intro zero
    have impossible : B 1 0 * (B 0 0 + B 1 1) = 1 := by
      rw [mul_add, mul_comm (B 1 0) (B 1 1), lower]
    rw [zero, mul_zero] at impossible
    exact zero_ne_one impossible
  have vanishing : B 0 1 * (B 0 0 + B 1 1) = 0 := by
    rw [mul_add, mul_comm (B 0 1) (B 0 0), upper]
  rw [(mul_eq_zero.mp vanishing).resolve_right trace, zero_mul, add_zero] at diagonal
  exact (mul_self_nonneg (B 0 0)).not_gt (diagonal.trans_lt (by norm_num))

-- PDF 89:12–13. Every real exponential has a real square root exp(A/2).
theorem exercise_10_3_4_e_corrected (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixExponential A ≠ !![-1, 0; 1, -1] := by
  let B := (2 : ℝ)⁻¹ • A
  have halves : B + B = A := by
    unfold B
    rw [← two_smul ℝ, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← halves, exponentialOfCommutingMatrices (Commute.refl B)]
  exact noRealSquare _

abbrev NegativeJordanBlockHasNoRealLogarithm := @exercise_10_3_4_e_corrected

-- For the complex reading compute the two commuting terms separately.
private theorem scalarMatrixExponential (z : ℂ) :
    matrixExponential (z • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.exp z • 1 := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, Complex.exp_eq_exp_ℂ]
  apply (matrixExponentialEntry _ i j).unique
  apply ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).mul_right _).congr_fun
  intro m
  rw [smul_pow, one_pow, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem squareZeroMatrixExponential (N : Matrix (Fin n) (Fin n) ℂ)
    (nilpotent : N ^ 2 = 0) : matrixExponential N = 1 + N := by
  ext i j
  have vanish (m : ℕ) (large : m ∉ Finset.range 2) :
      (m.factorial : ℂ)⁻¹ * (N ^ m) i j = 0 := by
    rw [pow_eq_zero_of_le (Nat.le_of_not_lt (mt Finset.mem_range.mpr large)) nilpotent,
      Matrix.zero_apply, mul_zero]
  apply (matrixExponentialEntry N i j).unique
  simpa [Finset.sum_range_succ] using
    (hasSum_sum_of_ne_finset_zero (f := fun m : ℕ => (m.factorial : ℂ)⁻¹ * (N ^ m) i j) vanish :
      HasSum _ _)

-- The complex case in the preceding part makes the field essential.
-- The logarithm πi I + N works for N with the single entry −1 below the diagonal.
theorem exercise_10_3_4_e_obstruction :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, matrixExponential A = !![-1, 0; 1, -1] := by
  let N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; -1, 0]
  let z : ℂ := Real.pi * Complex.I
  have nilpotent : N ^ 2 = 0 := by
    rw [pow_two, show N = !![0, 0; -1, 0] from rfl, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have commute : Commute (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) N := by
    show (z • 1) * N = N * (z • 1)
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  use z • 1 + N
  rw [exponentialOfCommutingMatrices commute, scalarMatrixExponential,
    squareZeroMatrixExponential N nilpotent, show Complex.exp z = -1 from Complex.exp_pi_mul_I,
    neg_one_smul, neg_mul, one_mul, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [N]

abbrev NegativeJordanBlockHasComplexLogarithm := exercise_10_3_4_e_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
