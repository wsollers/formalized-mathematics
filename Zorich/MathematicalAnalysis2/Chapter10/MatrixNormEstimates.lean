import Zorich.MathematicalAnalysis2.Chapter10.EuclideanOperators
import Mathlib.LinearAlgebra.Basis.SMul

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {n : ℕ} (basis : Module.Basis (Fin n) ℝ (EuclideanCoordinates n))
  (A : Module.End ℝ (EuclideanCoordinates n))

-- PDF 77:28–37. Row i and column j contain the i-th coordinate of A eⱼ.
def matrixRowLength (i : Fin n) : ℝ :=
  Real.sqrt (∑ j, (basis.repr (A (basis j)) i) ^ 2)

def matrixSquareSum : ℝ :=
  ∑ i, ∑ j, (basis.repr (A (basis j)) i) ^ 2

-- The norm is finite by PDF 70:19–21. Write the printed chain
-- in the reals, keeping the arbitrary basis in its statement.
def matrixNormEstimates [NeZero n] : Prop :=
  let M := (linearTransformationNorm A).toReal
  let S := Real.sqrt (matrixSquareSum basis A)
  Finset.univ.sup' Finset.univ_nonempty (matrixRowLength basis A) ≤ M ∧
    M ≤ S ∧ S ≤ Real.sqrt n * M

-- The operator (x,y) ↦ (y,0) has norm one. In the basis (e₁, 2e₂)
-- the first row of its matrix is (0,2), contradicting the first estimate.
theorem exercise_10_2_4_d_obstruction :
    ∃ (b : Module.Basis (Fin 2) ℝ (EuclideanCoordinates 2))
      (T : Module.End ℝ (EuclideanCoordinates 2)), linearTransformationNorm T = 1 ∧
      matrixRowLength b T 0 = 2 ∧ ¬matrixNormEstimates b T := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : Module.End ℝ (EuclideanCoordinates 2) :=
    { toFun := fun v => v 1 • e 0
      map_add' := by intro x y; simp [add_smul]
      map_smul' := by intro c x; simp [mul_smul] }
  have first : T (e 0) = 0 := by
    change e 0 1 • e 0 = 0
    simp [e, EuclideanSpace.basisFun_apply]
  have second : T (e 1) = e 0 := by
    change e 1 1 • e 0 = e 0
    simp [e, EuclideanSpace.basisFun_apply]
  have normOne : linearTransformationNorm T = 1 := by
    rw [(formula_10_26 T).1.trans (formula_10_26 T).2]
    apply le_antisymm
    · apply iSup₂_le
      intro x unit
      change ENNReal.ofReal ‖x 1 • e 0‖ ≤ 1
      rw [norm_smul, e.orthonormal.1, mul_one]
      exact (ENNReal.ofReal_le_ofReal ((PiLp.norm_apply_le x 1).trans_eq unit)).trans_eq
        ENNReal.ofReal_one
    refine le_iSup₂_of_le (e 1) (e.orthonormal.1 1) ?_
    rw [second, e.orthonormal.1, ENNReal.ofReal_one]
  let twice : ℝˣ := Units.mk0 2 (by norm_num)
  let b := e.toBasis.unitsSMul (fun i => if i = 0 then 1 else twice)
  have b0 : b 0 = e 0 := by simp [b, Module.Basis.unitsSMul_apply]
  have b1 : b 1 = (2 : ℝ) • e 1 := by
    simp [b, Module.Basis.unitsSMul_apply, Units.smul_def, twice]
  have row : matrixRowLength b T 0 = 2 := by
    rw [matrixRowLength, Fin.sum_univ_two, b0, b1, first, map_smul, second, ← b0]
    norm_num [Finsupp.single_apply]
    exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
  refine ⟨b, T, normOne, row, ?_⟩
  intro estimates
  have lower := (Finset.le_sup' (matrixRowLength b T) (Finset.mem_univ 0)).trans estimates.1
  rw [row, normOne, ENNReal.toReal_one] at lower
  norm_num at lower

abbrev ScaledBasisViolatesMatrixNormEstimates := exercise_10_2_4_d_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
