import Tao.Analysis2.Chapter06.LinearTransformations

/-! Definitions 6.1.10–11 and Example 6.1.12 (PDF 128–130).
Multiplication acts on a transposed row. Expand the row coordinates
and check linearity by distributing the finite sums. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

abbrev definition_6_1_10 (m n : ℕ) [NeZero m] [NeZero n] := Matrix (Fin m) (Fin n) ℝ
abbrev RealMatrix := definition_6_1_10

variable {m n p : ℕ} [NeZero m] [NeZero n] [NeZero p]

def asRowMatrix (x : RowVector n) : RealMatrix 1 n := Matrix.of (fun _ j => x j)

theorem p128_l48 (x : RowVector n) :
    (asRowMatrix x).transpose = transposeRow x ∧
    (∀ A : RealMatrix 1 n, ∃ y : RowVector n, A = asRowMatrix y) ∧
    (∀ B : RealMatrix n 1, ∃ y : RowVector n, B = transposeRow y) := by
  refine ⟨rfl,fun A => ⟨WithLp.toLp 2 (fun j => A 0 j),?_⟩,
    fun B => ⟨columnToRow B,(remark_6_1_4 x x 0 B).2.1.symm⟩⟩
  ext i j
  fin_cases i
  rfl

abbrev RowsAndColumnsAsMatrices := @p128_l48

def definition_6_1_11 (A : RealMatrix m n) (B : RealMatrix n p) : RealMatrix m p :=
  Matrix.of (fun i k => ∑ j, A i j * B j k)

abbrev matrixProduct := @definition_6_1_11

theorem productBridge (A : RealMatrix m n) (B : RealMatrix n p) :
    matrixProduct A B = A * B := by
  ext i k
  rw [Matrix.mul_apply]
  rfl

theorem p129_l17 (A : RealMatrix m n) (x : RowVector n) (i : Fin m) :
    matrixProduct A (transposeRow x) i 0 = ∑ j, A i j * x j := rfl

abbrev ColumnProductFormula := @p129_l17

def p129_l32 (A : RealMatrix m n) (x : RowVector n) : RowVector m :=
  columnToRow (matrixProduct A (transposeRow x))

abbrev matrixAction := @p129_l32

theorem p129_l34 (A : RealMatrix m n) (x : RowVector n) :
    transposeRow (matrixAction A x) = matrixProduct A (transposeRow x) :=
  (remark_6_1_4 0 0 0 (matrixProduct A (transposeRow x))).2.1

abbrev MatrixActionColumnRule := @p129_l34

theorem p130_l03 (A : RealMatrix m n) (x : RowVector n) (i : Fin m) :
    matrixAction A x i = ∑ j, A i j * x j := p129_l17 A x i

abbrev MatrixActionFormula := @p130_l03

def sixEntries : RealMatrix 2 3 := !![1,2,3;4,5,6]

theorem example_6_1_12 (x : RowVector 3) :
    matrixAction sixEntries x =
      !₂[x 0 + 2*x 1 + 3*x 2,4*x 0 + 5*x 1 + 6*x 2] := by
  ext i
  fin_cases i <;> simp [p130_l03,sixEntries,Fin.sum_univ_succ] <;> ring

abbrev TwoByThreeAction := example_6_1_12

theorem p130_l15 (A : RealMatrix m n) : LinearTransformation (matrixAction A) := by
  constructor
  · intro x y
    ext i
    simp [p130_l03,mul_add,Finset.sum_add_distrib]
  · intro x c
    ext i
    simp only [p130_l03,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

abbrev MatrixActionLinear := @p130_l15

theorem p131_l32 (A : RealMatrix m n) (i : Fin m) (j : Fin n) :
    matrixAction A (basisRow j) i = A i j := by
  simp [p130_l03,basisRowValue]

abbrev MatrixColumnsFromBasisImages := @p131_l32

end

end Tao.Analysis2.Chapter06
