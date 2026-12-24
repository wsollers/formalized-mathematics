import Tao.Analysis2.Chapter01.FiniteMetrics
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Definitions 6.1.1, 6.1.3 and 6.1.5, PDF 126–128.
Rows carry the Euclidean norm of Chapter 1. Columns have a distinct
matrix type. The index k of Fin n represents component k+1. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

abbrev definition_6_1_1 (n : ℕ) [NeZero n] := EuclideanSpace ℝ (Fin n)
abbrev RowVector := definition_6_1_1

variable {n : ℕ} [NeZero n]

theorem euclideanBridge (x y : RowVector n) :
    dist x y = Chapter01.euclideanDistance x.ofLp y.ofLp := by
  simp only [EuclideanSpace.dist_eq,Real.dist_eq,sq_abs,Chapter01.euclideanDistance]

theorem p126_l16 (x y : RowVector n) (c : ℝ) (i : Fin n) :
    (x+y) i = x i + y i ∧ (c • x) i = c * x i ∧
    (0 : RowVector n) i = 0 ∧ (-1:ℝ) • x = -x :=
  ⟨rfl,rfl,rfl,neg_one_smul ℝ x⟩

abbrev RowVectorOperations := @p126_l16

theorem lemma_6_1_2 (x y z : RowVector n) (c d : ℝ) :
    x + y = y + x ∧ (x+y)+z = x+(y+z) ∧ x+0 = x ∧ 0+x = x ∧
    x + (-x) = 0 ∧ (-x)+x = 0 ∧ (c*d) • x = c • (d • x) ∧
    c • (x+y) = c • x + c • y ∧ (c+d) • x = c • x + d • x ∧ (1:ℝ) • x = x := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> ext i <;> simp <;> ring

abbrev RowVectorSpaceLaws := @lemma_6_1_2
abbrev exercise_6_1_1 := @lemma_6_1_2
abbrev VerifyRowVectorSpaceLaws := @exercise_6_1_1

abbrev ColumnVector (n : ℕ) [NeZero n] := Matrix (Fin n) (Fin 1) ℝ

def definition_6_1_3 (x : RowVector n) : ColumnVector n := Matrix.of (fun i _ => x i)
abbrev transposeRow := @definition_6_1_3

def columnToRow (v : ColumnVector n) : RowVector n := WithLp.toLp 2 (fun i => v i 0)

theorem remark_6_1_4 (x y : RowVector n) (c : ℝ) (v : ColumnVector n) :
    columnToRow (transposeRow x) = x ∧ transposeRow (columnToRow v) = v ∧
    transposeRow (x+y) = transposeRow x + transposeRow y ∧
    transposeRow (c • x) = c • transposeRow x := by
  refine ⟨rfl,?_,rfl,rfl⟩
  ext i j
  fin_cases j
  rfl

abbrev TransposePreservesOperations := @remark_6_1_4

def definition_6_1_5 (j : Fin n) : RowVector n := EuclideanSpace.single j 1
abbrev basisRow := @definition_6_1_5

theorem basisRowValue (i j : Fin n) : basisRow j i = if i = j then 1 else 0 :=
  PiLp.single_apply 2 ℝ j 1 i

theorem p127_l41 : basisRow (0:Fin 3) = !₂[1,0,0] ∧
    basisRow (1:Fin 3) = !₂[0,1,0] ∧ basisRow (2:Fin 3) = !₂[0,0,1] := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;> simp [basisRowValue]

abbrev ThreeDimensionalBasisRows := p127_l41

theorem rowSumAt {ι : Type*} (s : Finset ι) (u : ι → RowVector n) (i : Fin n) :
    (∑ j ∈ s, u j) i = ∑ j ∈ s, u j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha,PiLp.add_apply,ih]

theorem p127_l42 (x : RowVector n) : x = ∑ j, x j • basisRow j := by
  ext i
  rw [rowSumAt]
  simp [basisRowValue]

abbrev StandardRowExpansion := @p127_l42

theorem p128_l03 (x : RowVector n) : transposeRow x = ∑ j, x j • transposeRow (basisRow j) := by
  ext i k
  rw [Matrix.sum_apply]
  simp [transposeRow,definition_6_1_3,basisRowValue]

abbrev StandardColumnExpansion := @p128_l03

end

end Tao.Analysis2.Chapter06
