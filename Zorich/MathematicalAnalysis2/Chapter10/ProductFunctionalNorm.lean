import Zorich.MathematicalAnalysis2.Chapter10.ProductFunctional
import Zorich.MathematicalAnalysis2.Chapter10.TransformationNorm

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 71:30–31. In Definition 3 the numerator for this functional
-- is exactly the product in the denominator.
theorem example_10_2_5_prime (n : ℕ) :
    definition_10_2_3 (realProductIsMultilinear n).toMultilinearMap = 1 := by
  let A := (realProductIsMultilinear n).toMultilinearMap
  have ratio (x : Fin n → ℝ) (nonzero : ∀ i, x i ≠ 0) :
      ENNReal.ofReal (‖A x‖ / ∏ i, ‖x i‖) = 1 := by
    have positive : 0 < ∏ i, ‖x i‖ :=
      Finset.prod_pos fun i _ => norm_pos_iff.mpr (nonzero i)
    change ENNReal.ofReal (‖∏ i, x i‖ / ∏ i, ‖x i‖) = 1
    rw [norm_prod, div_self positive.ne', ENNReal.ofReal_one]
  unfold definition_10_2_3
  apply le_antisymm
  · exact iSup₂_le fun x nonzero => (ratio x nonzero).le
  -- The tuple of ones is admissible in every arity.
  exact le_iSup₂_of_le (fun _ => 1) (fun _ => one_ne_zero)
    (ratio (fun _ => 1) (fun _ => one_ne_zero)).ge

abbrev RealProductFunctionalNorm := example_10_2_5_prime

end Zorich.MathematicalAnalysis2.Chapter10
