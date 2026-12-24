import Tao.Analysis2.Chapter06.DerivativeMatrix

/-! Example 6.3.9 (PDF 141) and the introductory map on PDF 132.
Compute component derivatives of the coordinate restrictions,
then use their continuity to certify the displayed matrices. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem coordinateAlongLine (x : RowVector n) (j i : Fin n) :
    HasDerivAt (fun t : ℝ => (x+t • basisRow j) i) (if i = j then 1 else 0) 0 := by
  simp_rw [p136_l48]
  by_cases h : i = j
  · simp only [if_pos h]
    exact (hasDerivAt_id' (0:ℝ)).const_add _
  · simp only [if_neg h]
    exact hasDerivAt_const _ _

def pairedPolynomial (x : RowVector 2) : RowVector 2 := !₂[x 0 ^ 2 + x 0 * x 1,x 1 ^ 2]
def pairedMatrix (x : RowVector 2) : RealMatrix 2 2 :=
  !![2*x 0 + x 1,x 0; 0,2*x 1]

def matrixColumn (A : RealMatrix m n) (j : Fin n) : RowVector m := WithLp.toLp 2 (fun i => A i j)

theorem p141_l15 (x : RowVector 2) (j : Fin 2) :
    HasPartial univ pairedPolynomial x j (matrixColumn (pairedMatrix x) j) := by
  rw [p136_l52 (by simp)]
  intro i
  have hx := coordinateAlongLine x j 0
  have hy := coordinateAlongLine x j 1
  fin_cases i
  · have he := (hx.pow 2).add (hx.mul hy)
    fin_cases j <;> simpa [pairedPolynomial,matrixColumn,pairedMatrix] using! he
  · have he := hy.pow 2
    fin_cases j <;> simpa [pairedPolynomial,matrixColumn,pairedMatrix] using! he

abbrev PairedPolynomialPartials := p141_l15

theorem polynomialCriterion {f : RowVector n → RowVector m} {A : RowVector n → RealMatrix m n}
    (hp : ∀ x j, HasPartial univ f x j (matrixColumn (A x) j))
    (hc : ∀ i j, Continuous (fun x => A x i j)) (x : RowVector n) :
    HasTotalDerivative univ f x (matrixAction (A x)) := by
  let D (j : Fin n) (y : RowVector n) := matrixColumn (A y) j
  have hu (j : Fin n) : ContinuousOn (D j) univ :=
    (rowContinuous (g := D j) (fun i => hc i j)).continuousOn
  exact (p140_l68 (D := D) (F := univ) (x := x) (subset_refl _) (by simp)
    (fun j y _ => hp y j) hu 0).1

theorem example_6_3_9 (x : RowVector 2) :
    HasTotalDerivative univ pairedPolynomial x (matrixAction (pairedMatrix x)) := by
  apply polynomialCriterion p141_l15 _ x
  intro i j
  fin_cases i <;> fin_cases j <;> simp [pairedMatrix] <;> fun_prop

abbrev PairedPolynomialDerivative := example_6_3_9

theorem p141_l28 (x v : RowVector 2) :
    HasDirectional univ pairedPolynomial x v !₂[(2*x 0+x 1)*v 0+x 0*v 1,2*x 1*v 1] := by
  have he : matrixAction (pairedMatrix x) v =
      !₂[(2*x 0+x 1)*v 0+x 0*v 1,2*x 1*v 1] := by
    ext i
    fin_cases i <;> simp [p130_l03,pairedMatrix,Fin.sum_univ_two]
  rw [← he]
  exact lemma_6_3_5 (by simp) (example_6_3_9 x) v

abbrev PairedPolynomialDirection := p141_l28

def p132_l25 (x : RowVector 3) : RowVector 4 :=
  !₂[x 0*x 1,x 1*x 2,x 0*x 2,x 0*x 1*x 2]

abbrev ProductCoordinates := p132_l25

def productMatrix (x : RowVector 3) : RealMatrix 4 3 :=
  !![x 1,x 0,0; 0,x 2,x 1; x 2,0,x 0; x 1*x 2,x 0*x 2,x 0*x 1]

theorem productPartials (x : RowVector 3) (j : Fin 3) :
    HasPartial univ ProductCoordinates x j (matrixColumn (productMatrix x) j) := by
  rw [p136_l52 (by simp)]
  intro i
  have hx := coordinateAlongLine x j 0
  have hy := coordinateAlongLine x j 1
  have hz := coordinateAlongLine x j 2
  fin_cases i
  · have he := hx.mul hy
    fin_cases j <;> simpa [ProductCoordinates,p132_l25,matrixColumn,productMatrix] using! he
  · have he := hy.mul hz
    fin_cases j <;> simpa [ProductCoordinates,p132_l25,matrixColumn,productMatrix] using! he
  · have he := hx.mul hz
    fin_cases j <;> simpa [ProductCoordinates,p132_l25,matrixColumn,productMatrix] using! he
  · have he := (hx.mul hy).mul hz
    fin_cases j <;> simpa [ProductCoordinates,p132_l25,matrixColumn,productMatrix] using! he

theorem p132_l25_derivative (x : RowVector 3) :
    HasTotalDerivative univ ProductCoordinates x (matrixAction (productMatrix x)) := by
  apply polynomialCriterion productPartials _ x
  intro i j
  fin_cases i <;> fin_cases j <;> simp [productMatrix] <;> fun_prop

abbrev ProductCoordinateDerivative := p132_l25_derivative

end

end Tao.Analysis2.Chapter06
