import Zorich.MathematicalAnalysis2.Chapter10.BilinearInnerProduct
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.Ring

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 67:18–22. In positively oriented orthonormal coordinates
-- the same expression gives all three components, with cyclic indices.
private theorem crossCoordinate (x y : Fin 3 → ℝ) (i : Fin 3) :
    crossProduct x y i =
      x (i + 1) * y (i + 2) - x (i + 2) * y (i + 1) := by
  rw [cross_apply]
  fin_cases i <;> rfl

-- Expand the two products in each component while keeping
-- the other vector fixed.
theorem example_10_2_7 :
    bilinearTransformation ℝ
      (fun v : Fin 2 → Fin 3 → ℝ => crossProduct (v 0) (v 1)) := by
  apply bilinearOfLinearSections (fun x y : Fin 3 → ℝ => crossProduct x y)
  · intro y
    constructor
    · intro x z
      funext i
      simp only [crossCoordinate, Pi.add_apply]
      ring
    intro c x
    funext i
    simp only [crossCoordinate, Pi.smul_apply, smul_eq_mul]
    ring
  intro x
  constructor
  · intro y z
    funext i
    simp only [crossCoordinate, Pi.add_apply]
    ring
  intro c y
  funext i
  simp only [crossCoordinate, Pi.smul_apply, smul_eq_mul]
  ring

abbrev CrossProductIsBilinear := example_10_2_7

end Zorich.MathematicalAnalysis2.Chapter10
