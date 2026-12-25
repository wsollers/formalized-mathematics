import Zorich.MathematicalAnalysis2.Chapter10.OperatorExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

open scoped Matrix ComplexConjugate

variable {K : Type*} [RCLike K] {n : ℕ}

-- Use the matrix of (10.37) in the usual basis of Kⁿ.
def matrixOperator (A : Matrix (Fin n) (Fin n) K) : (Fin n → K) →L[K] (Fin n → K) :=
  (Matrix.toLin' A).toContinuousLinearMap

def matrixExponential (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  LinearMap.toMatrix' (formula_10_37 (matrixOperator A)).toLinearMap

theorem matrixOperatorPower (A : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    ((matrixOperator A) ^ m).toLinearMap = Matrix.toLin' (A ^ m) := by
  rw [Matrix.toLin'_pow]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.toLinearMap_mul, ih]
    rfl

-- Evaluate the series on the jth basis vector and take coordinate i.
theorem matrixExponentialEntry (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    HasSum (fun m : ℕ => (m.factorial : K)⁻¹ * (A ^ m) i j)
      (matrixExponential A i j) := by
  let coordinate : (Fin n → K) →L[K] K := ContinuousLinearMap.proj i
  let basisVector : Fin n → K := Pi.single j 1
  let evaluate := ContinuousLinearMap.apply K (Fin n → K) basisVector
  have series := coordinate.hasSum (evaluate.hasSum (example_10_3_7 (matrixOperator A)).2)
  apply series.congr_fun
  intro m
  change _ = (m.factorial : K)⁻¹ * ((matrixOperator A ^ m).toLinearMap (Pi.single j 1)) i
  rw [matrixOperatorPower, ← LinearMap.toMatrix'_apply, LinearMap.toMatrix'_toLin']

-- PDF 89:9–11. The star in this exercise denotes the ordinary
-- transpose. Conjugation acts separately on each entry.
theorem exercise_10_3_4_d (A : Matrix (Fin n) (Fin n) ℂ) :
    (matrixExponential A)ᵀ = matrixExponential Aᵀ ∧
    (matrixExponential A).map conj = matrixExponential (A.map conj) := by
  constructor
  · ext i j
    apply (matrixExponentialEntry A j i).unique
    simpa only [← Matrix.transpose_pow, Matrix.transpose_apply] using
      matrixExponentialEntry Aᵀ i j
  · ext i j
    have conjugated := Complex.conjCLE.toContinuousLinearMap.hasSum
      (matrixExponentialEntry A i j)
    apply conjugated.unique
    apply (matrixExponentialEntry (A.map conj) i j).congr_fun
    intro m
    change conj ((m.factorial : ℂ)⁻¹ * (A ^ m) i j) = _
    rw [map_mul, map_inv₀, map_natCast, ← Matrix.map_pow]
    rfl

abbrev MatrixExponentialTransposeAndConjugation := @exercise_10_3_4_d

end
end Zorich.MathematicalAnalysis2.Chapter10
