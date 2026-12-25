import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.ProductFunctionalNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
open scoped ENNReal

-- PDF 83:28–31. Apply Example 5 to the product functional of §10.2.
-- In summand i the increment hᵢ replaces xᵢ, leaving all other factors intact.
theorem example_10_3_5_a {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (x : PiLp p (fun _ : Fin n => ℝ)) :
    ∃ d : definition_10_3_1 Set.univ
        (fun u : PiLp p (fun _ : Fin n => ℝ) => ∏ i, u i) x ℝ,
      ∀ h : PiLp p (fun _ : Fin n => ℝ),
        (differentialAt d).val h = ∑ i, h i * ∏ j ∈ Finset.univ \ {i}, x j := by
  let productMap := (realProductIsMultilinear n).toMultilinearMap
  have finite : definition_10_2_3 productMap < ∞ := by
    rw [example_10_2_5_prime]
    exact ENNReal.one_lt_top
  have continuous : Continuous productMap :=
    ((proposition_10_2_1 productMap).out 0 2).mp finite
  let product : p074_l22 ℝ (fun _ : Fin n => ℝ) ℝ := ⟨productMap, continuous⟩
  obtain ⟨d, formula⟩ := example_10_3_5 product x
  refine ⟨d, fun h => ?_⟩
  apply (formula h).trans
  exact Finset.sum_congr rfl fun i member =>
    Finset.prod_update_of_mem member x.ofLp (h i)

abbrev DifferentialOfNumericalProduct := @example_10_3_5_a

end Zorich.MathematicalAnalysis2.Chapter10
