import Tao.Analysis2.Chapter04.ExponentialTerms
import Tao.Analysis2.Chapter04.ProductPowerSeries

/-! Theorem 4.5.2(d), Exercise 4.5.1 (PDF 92–94). Multiply the
series for exp(xt) and exp(yt) on an interval containing t = 1. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set

theorem exponentialConvolution (x y : ℝ) :
    sequenceConvolution (expTerms x) (expTerms y) = expTerms (x+y) := by
  funext n
  -- Expand (x+y)ⁿ about y using the finite binomial formula.
  have binomial := exercise_4_2_5 0 y (x+y) n
  simp only [sub_zero, add_sub_cancel_right] at binomial
  unfold sequenceConvolution remark_4_4_2 expTerms
  rw [binomial, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [translated, sub_zero]
  field_simp

theorem exponentialScaled (x : ℝ) :
    Expansion (centered 0 2) (fun t => seriesExp (x*t)) 0 2 (expTerms x) := by
  refine expansionOfSums (by norm_num) Subset.rfl (fun t _ => ?_)
  have scaled : terms 0 (expTerms x) t = expTerms (x*t) := by
    funext n
    simp only [terms, PowerTerm, definition_4_1_1, expTerms, sub_zero, mul_pow]
    ring
  rw [scaled]
  exact exponentialSum _

theorem theorem_4_5_2_d (x y : ℝ) : seriesExp (x+y) = seriesExp x * seriesExp y := by
  have product := (theorem_4_4_1 (exponentialScaled x) (exponentialScaled y)).2
  rw [exponentialConvolution] at product
  have inside : (1:ℝ) ∈ centered 0 2 := by norm_num [centered]
  simpa using tendsto_nhds_unique ((exponentialScaled (x+y)).2.2.2 _ inside)
    (product.2.2.2 _ inside)

abbrev ExponentialAdditionFormula := theorem_4_5_2_d

end

end Tao.Analysis2.Chapter04
