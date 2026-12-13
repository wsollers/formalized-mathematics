import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProductAbsolute
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! §3.11. The two sine representations, including the missing leading factor. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset InfiniteProduct
open scoped Topology Real
noncomputable section

theorem p223_l08 (x : ℝ) :
    OrderedSum (fun k => (-1) ^ k * x ^ (2 * k + 1) / Nat.factorial (2 * k + 1))
      (Real.sin x) := by
  exact (Real.hasSum_sin x).tendsto_sum_nat

abbrev SineAsOrderedPowerSeries := p223_l08

theorem p223_l13_counterexample :
    OrderedProduct (fun k => 1 - (0 : ℝ) ^ 2 / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) 1 ∧
    Real.sin 0 ≠ 1 := by
  constructor
  · refine of_nonzero (fun _ => by norm_num) one_ne_zero ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    simp [ProductPrefix, p222_l32]
  · simp

abbrev SineProductAtZeroObstruction := p223_l13_counterexample

theorem p223_l13_corrected (x : ℝ) :
    ∃ p, OrderedProduct (fun k => 1 - x ^ 2 / (π ^ 2 * ((k : ℝ) + 1) ^ 2)) p ∧
      Real.sin x = x * p := by
  obtain ⟨p, hp⟩ := exercise_3_11_7_a (exercise_3_11_7_d (-((x / π) ^ 2)))
  simp only [neg_div, ← sub_eq_add_neg] at hp
  refine ⟨p, ?_, ?_⟩
  · simpa only [div_pow, div_div] using hp
  · have he := Real.tendsto_euler_sin_prod (x / π)
    rw [mul_div_cancel₀ x Real.pi_ne_zero] at he
    exact tendsto_nhds_unique he ((prefix_limit hp).const_mul x)

abbrev SineProductWithLeadingArgument := p223_l13_corrected

end

end Bruckner.ElementaryRealAnalysis.Chapter03
