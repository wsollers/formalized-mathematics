import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.CrossProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal
local notation "E₃" => EuclideanThreeSpace

-- Write the two slots of the cross product in §10.2 separately.
noncomputable def vectorCross (u v : E₃) : E₃ := euclideanCrossProduct ![u, v]

-- PDF 83:34–35. The two terms retain their argument order.
theorem example_10_3_5_c {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin 2 => E₃)) :
    ∃ d : definition_10_3_1 Set.univ
        (fun u : PiLp p (fun _ : Fin 2 => E₃) => vectorCross (u 0) (u 1)) x ℝ,
      ∀ h : PiLp p (fun _ : Fin 2 => E₃),
        (differentialAt d).val h = vectorCross (h 0) (x 1) + vectorCross (x 0) (h 1) := by
  have finite : definition_10_2_3 euclideanCrossProduct < ∞ := by
    rw [example_10_2_7_prime]
    exact ENNReal.one_lt_top
  have continuous : Continuous euclideanCrossProduct :=
    ((proposition_10_2_1 _).out 0 2).mp finite
  let product : p074_l22 ℝ (fun _ : Fin 2 => E₃) E₃ := ⟨euclideanCrossProduct, continuous⟩
  obtain ⟨d, formula⟩ := example_10_3_5 product x
  refine ⟨d, fun h => ?_⟩
  apply (formula h).trans
  rw [Fin.sum_univ_two]
  rfl

abbrev DifferentialOfVectorCrossProduct := @example_10_3_5_c

end Zorich.MathematicalAnalysis2.Chapter10
