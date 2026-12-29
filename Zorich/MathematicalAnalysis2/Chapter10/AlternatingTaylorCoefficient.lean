import Zorich.MathematicalAnalysis2.Chapter10.TaylorCoefficientUniqueness
import Zorich.MathematicalAnalysis2.Chapter10.SymmetricPowerDerivatives
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Set

local notation "Plane" => Fin 2 → ℝ

-- The determinant is bilinear and alternating. It disappears
-- from a diagonal expansion yet takes value one on the basis.
def determinantCoefficient : ∀ i : ℕ, MultilinearMap ℝ (fun _ : Fin i => Plane) ℝ
  | 2 => Matrix.detRowAlternating.toMultilinearMap
  | _ => 0

-- PDF 112:8–15. Take the zero function on the real plane.
-- Its expansion with the determinant as L₂ has zero remainder.
theorem exercise_10_6_2_b_obstruction :
    let f := fun _ : Plane => (0 : ℝ)
    let F := definition_10_5_1 ℝ univ f 2
    (0 : Plane) ∈ F.domain ∧
    (∀ h, f (0 + h) = coefficientPolynomial determinantCoefficient 2 h) ∧
    ∃ v : Fin 2 → Plane, determinantCoefficient 2 v ≠
      (evaluateTuple ℝ ℝ 2 v).val (F.representative 0) := by
  let A : p074_l22 ℝ (fun _ : Fin 1 => Plane) ℝ := 0
  have top := (exercise_10_5_4 A (fun _ _ _ => rfl)).2
  have same : diagonalPower A = (fun _ : Plane => (0 : ℝ)) := rfl
  rw [same] at top
  refine ⟨top.1.symm ▸ mem_univ _, ?_, ?_⟩
  · intro h
    have alternating : determinantCoefficient 2 (fun _ => h) = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq (fun _ : Fin 2 => h)
        (i := 0) (j := 1) rfl (by decide)
    simp only [coefficientPolynomial, Finset.sum_range_succ, Finset.sum_range_zero, alternating,
      smul_zero, add_zero]
    simp [determinantCoefficient]
  · let basis : Matrix (Fin 2) (Fin 2) ℝ := 1
    refine ⟨basis, ?_⟩
    have unit : determinantCoefficient 2 basis = 1 := Matrix.det_one
    rw [unit, top.2, map_zero]
    exact one_ne_zero

abbrev AlternatingCoefficientInvisibleOnDiagonal := exercise_10_6_2_b_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
