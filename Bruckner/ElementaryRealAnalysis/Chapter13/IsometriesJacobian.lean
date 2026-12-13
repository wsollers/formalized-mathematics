import Bruckner.ElementaryRealAnalysis.Chapter13.IsometriesPlane
import Bruckner.ElementaryRealAnalysis.Chapter12.VectorChainArea

/-! Exercise 13.6.50, second question. Compute in the Euclidean
coordinates of Chapter 12, not in the two metrics being identified. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 MeasureTheory Set
open scoped Matrix

def euclideanHalfSum : Rn 2 →L[ℝ] Rn 2 :=
  (Matrix.toEuclideanLin !![(1 : ℝ) / 2, 1 / 2; 1 / 2, -1 / 2]).toContinuousLinearMap

theorem exercise_13_6_50_coordinates (x : Rn 2) :
    euclideanHalfSum x = planePoint (exercise_13_6_50 (x 0, x 1)).fst
      (exercise_13_6_50 (x 0, x 1)).snd := by
  ext i
  change (∑ j : Fin 2, (!![1 / 2, 1 / 2; 1 / 2, -1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) i j *
    x j) = planePoint ((x 0 + x 1) / 2) ((x 0 - x 1) / 2) i
  rw [Fin.sum_univ_two]
  fin_cases i
  · change 1 / 2 * x 0 + 1 / 2 * x 1 = (x 0 + x 1) / 2
    ring
  · change 1 / 2 * x 0 + -1 / 2 * x 1 = (x 0 - x 1) / 2
    ring

abbrev SameHalfSumFormulaInEuclideanCoordinates := exercise_13_6_50_coordinates

theorem exercise_13_6_50_jacobian (x : Rn 2) :
    (Chapter12.Jacobian euclideanHalfSum x).det = -1 / 2 ∧
    (Chapter12.Jacobian euclideanHalfSum x).det ≠ 1 := by
  have h : Chapter12.Jacobian euclideanHalfSum x = !![1 / 2, 1 / 2; 1 / 2, -1 / 2] := by
    apply Matrix.toEuclideanLin.injective
    exact congrArg (fun T : Rn 2 →L[ℝ] Rn 2 => T.toLinearMap)
      ((Chapter12.p801_l19 (x := x) euclideanHalfSum.differentiableAt).symm.trans
        (euclideanHalfSum.hasFDerivAt (x := x)).fderiv)
  rw [h, Matrix.det_fin_two_of]
  norm_num

abbrev SignedJacobianOfTheHalfSumIsometry := exercise_13_6_50_jacobian

theorem exercise_13_6_50_area :
    ¬ Isometry euclideanHalfSum ∧
    ∀ S : Set (Rn 2), volume (euclideanHalfSum '' S) =
      ENNReal.ofReal (1 / 2) * volume S := by
  constructor
  · intro h
    have he := congrArg (fun t : ℝ => t ^ 2)
      (h.dist_eq (planePoint 1 0) (planePoint 0 0))
    have hf (z : Rn 2) : euclideanHalfSum z =
        planePoint ((z 0 + z 1) / 2) ((z 0 - z 1) / 2) := exercise_13_6_50_coordinates z
    norm_num [hf, planeDistanceSquared] at he
  · intro S
    have hd : euclideanHalfSum.det = -1 / 2 := by
      simpa only [euclideanHalfSum.fderiv] using
        (Chapter12.p806_l69 (x := 0) euclideanHalfSum.differentiableAt).trans
          (exercise_13_6_50_jacobian 0).1
    rw [Measure.addHaar_image_continuousLinearMap]
    change ENNReal.ofReal |euclideanHalfSum.det| * volume S = _
    rw [hd, show |(-1 : ℝ) / 2| = 1 / 2 by norm_num]

abbrev HalfSumIsNotEuclideanAndHalvesOrdinaryArea := exercise_13_6_50_area

end Bruckner.ElementaryRealAnalysis.Chapter13
