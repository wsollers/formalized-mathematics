import Zorich.MathematicalAnalysis2.Chapter10.FunctionalsAndOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10

-- PDF 67:13–14. Isolate factor i. The product of the remaining
-- factors is fixed while the argument in this position varies.
theorem realProductIsMultilinear (n : ℕ) :
    definition_10_2_2 ℝ (fun x : Fin n → ℝ => ∏ j, x j) := by
  intro x i
  let remaining := ∏ j ∈ Finset.univ \ {i}, x j
  have split (u : ℝ) : (∏ j, Function.update x i u j) = u * remaining :=
    Finset.prod_update_of_mem (Finset.mem_univ i) x u
  constructor
  · intro u v
    simp only [split, add_mul]
  intro c u
  simp only [split, smul_eq_mul, mul_assoc]

theorem example_10_2_5 (n : ℕ) :
    ∃! A : multilinearFunctionals ℝ (fun _ : Fin n => ℝ), ∀ x, A x = ∏ i, x i := by
  obtain ⟨A,formula,unique⟩ := multilinearTransformation_iff_unique_map.mp
    (realProductIsMultilinear n)
  exact ⟨A, fun x => congrFun formula x, fun B agrees => unique B (funext agrees)⟩

abbrev ProductOfRealNumbersFunctional := example_10_2_5

end Zorich.MathematicalAnalysis2.Chapter10
