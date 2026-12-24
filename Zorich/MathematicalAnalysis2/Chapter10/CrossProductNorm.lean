import Zorich.MathematicalAnalysis2.Chapter10.BilinearCrossProduct
import Zorich.MathematicalAnalysis2.Chapter10.UnitVectorNorm
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open InnerProductGeometry

abbrev EuclideanThreeSpace := EuclideanSpace ℝ (Fin 3)

-- Put the Euclidean norm on both arguments and on the output
-- of the coordinate cross product of Example 7.
def euclideanCrossProduct :
    multilinearTransformations ℝ (fun _ : Fin 2 => EuclideanThreeSpace) EuclideanThreeSpace :=
  let coordinates := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let bilinear := (p066_l27 ℝ (fun v : Fin 2 → Fin 3 → ℝ => crossProduct (v 0) (v 1))
    (fun _ : Fin 3 → Fin 3 → ℝ => (0 : Fin 3 → ℝ))).1.mpr example_10_2_7
  coordinates.symm.toLinearMap.compMultilinearMap
    (bilinear.toMultilinearMap.compLinearMap (fun _ => coordinates.toLinearMap))

-- PDF 71:36–40. The length of the cross product of unit vectors
-- is the sine of their angle, at most one.
theorem example_10_2_7_prime : definition_10_2_3 euclideanCrossProduct = 1 := by
  have length (v : Fin 2 → EuclideanThreeSpace) (unit : ∀ i, ‖v i‖ = 1) :
      ‖euclideanCrossProduct v‖ = Real.sin (angle (v 0) (v 1)) := by
    have formula := norm_ofLp_crossProduct (v 0) (v 1)
    rw [unit 0, unit 1, one_mul, one_mul] at formula
    exact formula
  rw [(formula_10_25 euclideanCrossProduct).1.trans (formula_10_25 euclideanCrossProduct).2]
  unfold unitOutputSup
  apply le_antisymm
  · apply iSup₂_le
    intro v unit
    rw [length v unit]
    exact (ENNReal.ofReal_le_ofReal (Real.sin_le_one _)).trans_eq ENNReal.ofReal_one
  -- The first two coordinate vectors are orthogonal, so the sine is one.
  let basis : OrthonormalBasis (Fin 3) ℝ EuclideanThreeSpace := EuclideanSpace.basisFun _ _
  let pair := fun i : Fin 2 => basis i.castSucc
  have unit (i : Fin 2) : ‖pair i‖ = 1 := basis.orthonormal.1 i.castSucc
  have rightAngle : angle (pair 0) (pair 1) = Real.pi / 2 :=
    (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp
      (basis.orthonormal.inner_eq_zero (show (0 : Fin 2).castSucc ≠ (1 : Fin 2).castSucc by decide))
  refine le_iSup₂_of_le pair unit ?_
  rw [length pair unit, rightAngle, Real.sin_pi_div_two, ENNReal.ofReal_one]

abbrev CrossProductTransformationNorm := example_10_2_7_prime

end
end Zorich.MathematicalAnalysis2.Chapter10
