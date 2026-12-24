import Zorich.MathematicalAnalysis2.Chapter10.ProductFunctional
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Equiv

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  (basis : Module.Basis (Fin n) ℝ X)

-- PDF 67:23–28. Each row is the coordinate list of one input vector.
def coordinateDeterminant (x : Fin n → X) : ℝ :=
  (Matrix.of fun i j => basis.coord j (x i)).det

-- Each term of the determinant chooses just one entry from each row.
private def chosenEntries (σ : Perm (Fin n)) (x : Fin n → X) : Fin n → ℝ :=
  fun i => basis.coord (σ i) (x i)

private theorem determinantExpansion (x : Fin n → X) :
    coordinateDeterminant basis x =
      ∑ σ : Perm (Fin n), ((σ.sign : ℤ) : ℝ) * ∏ i, chosenEntries basis σ x i := by
  unfold coordinateDeterminant
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

-- Varying vector i changes only factor i of a given product.
-- Apply Example 5 to these factors and use linearity of the coordinate.
private theorem termProductLinear (σ : Perm (Fin n)) (x : Fin n → X) (i : Fin n) :
    definition_10_2_1 ℝ
      (fun v => ∏ j, chosenEntries basis σ (Function.update x i v) j) := by
  have changeRow (v : X) : chosenEntries basis σ (Function.update x i v) =
      Function.update (chosenEntries basis σ x) i (basis.coord (σ i) v) := by
    funext j
    by_cases same : j = i
    · subst j
      simp [chosenEntries]
    simp [chosenEntries, same]
  have linear := realProductIsMultilinear n (chosenEntries basis σ x) i
  constructor
  · intro u v
    simp only [changeRow, map_add]
    exact linear.additive _ _
  intro c u
  simp only [changeRow, map_smul]
  exact linear.homogeneous c _

-- The signs are fixed scalars, so summing preserves both laws.
theorem example_10_2_8 : definition_10_2_2 ℝ (coordinateDeterminant basis) := by
  intro x i
  constructor
  · intro u v
    simp only [determinantExpansion]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← mul_add]
    exact congrArg (fun z : ℝ => ((σ.sign : ℤ) : ℝ) * z)
      ((termProductLinear basis σ x i).additive u v)
  intro c u
  simp only [determinantExpansion, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_left_comm c]
  exact congrArg (fun z : ℝ => ((σ.sign : ℤ) : ℝ) * z)
    ((termProductLinear basis σ x i).homogeneous c u)

abbrev CoordinateDeterminantIsMultilinear := @example_10_2_8

end
end Zorich.MathematicalAnalysis2.Chapter10
