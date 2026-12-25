import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.InnerProductNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal InnerProductSpace
local notation "E₃" => EuclideanSpace ℝ (Fin 3)

-- PDF 83:32–33. In the two summands of Example 5 replace the first
-- argument of the Euclidean inner product, then the second.
theorem example_10_3_5_b {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin 2 => E₃)) :
    ∃ d : definition_10_3_1 Set.univ
        (fun u : PiLp p (fun _ : Fin 2 => E₃) => ⟪u 0, u 1⟫_ℝ) x ℝ,
      ∀ h : PiLp p (fun _ : Fin 2 => E₃),
        (differentialAt d).val h = ⟪h 0, x 1⟫_ℝ + ⟪x 0, h 1⟫_ℝ := by
  have finite : definition_10_2_3 (realInnerProductMap E₃) < ∞ := by
    rw [(example_10_2_6_prime_corrected E₃).mpr inferInstance]
    exact ENNReal.one_lt_top
  have continuous : Continuous (realInnerProductMap E₃) :=
    ((proposition_10_2_1 _).out 0 2).mp finite
  let product : p074_l22 ℝ (fun _ : Fin 2 => E₃) ℝ := ⟨realInnerProductMap E₃, continuous⟩
  obtain ⟨d, formula⟩ := example_10_3_5 product x
  refine ⟨d, fun h => ?_⟩
  apply (formula h).trans
  rw [Fin.sum_univ_two]
  rfl

abbrev DifferentialOfEuclideanInnerProduct := @example_10_3_5_b

end Zorich.MathematicalAnalysis2.Chapter10
