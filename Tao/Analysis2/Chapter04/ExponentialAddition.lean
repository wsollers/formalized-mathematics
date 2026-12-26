import Tao.Analysis2.Chapter04.ExponentialTerms
import Tao.Analysis2.Chapter04.ProductPowerSeries

/-! Theorem 4.5.2(d–f), Exercise 4.5.1 (PDF 92–94). Multiply the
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

/-- At zero only the constant term contributes. -/
theorem seriesExpZero : seriesExp 0 = 1 := by
  have value := sumOfConvergentTerms (p079_l25 0 reciprocalFactorial).1
  simpa [seriesExp, definition_4_5_1, reciprocalFactorial] using value

lemma seriesExpTimesOpposite (x : ℝ) : seriesExp x * seriesExp (-x) = 1 := by
  rw [← theorem_4_5_2_d, add_neg_cancel, seriesExpZero]

theorem seriesExpPositive (x : ℝ) : 0 < seriesExp x := by
  have nonzero : seriesExp (x/2) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (seriesExpTimesOpposite (x/2))
  have square := theorem_4_5_2_d (x/2) (x/2)
  rw [add_halves] at square
  rw [square]
  exact mul_self_pos.mpr nonzero

/-- Theorem 4.5.2(e) (PDF 93). The product at opposite arguments
is one, so the negative argument gives the reciprocal. -/
theorem theorem_4_5_2_e :
    seriesExp 0 = 1 ∧ ∀ x, 0 < seriesExp x ∧ seriesExp (-x) = 1 / seriesExp x := by
  refine ⟨seriesExpZero, fun x => ⟨seriesExpPositive x, ?_⟩⟩
  rw [eq_div_iff (seriesExpPositive x).ne', mul_comm]
  exact seriesExpTimesOpposite x

abbrev ExponentialPositiveAndInverse := theorem_4_5_2_e

open Filter

/-- Exercise 4.5.1 (PDF 94). For positive x the first two terms
sum to 1+x and every remaining term is nonnegative. -/
theorem exercise_4_5_1_positive {x : ℝ} (hx : 0 < x) : 1 < seriesExp x := by
  have initial : (∑ i ∈ Finset.range 2, expTerms x i) = 1+x := by
    norm_num [Finset.sum_range_succ, expTerms]
  refine (lt_add_of_pos_right (1:ℝ) hx).trans_le ?_
  apply ge_of_tendsto (exponentialSum x)
  filter_upwards [eventually_ge_atTop 2] with n large
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
  rw [Finset.sum_range_add, initial]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro i _
  unfold expTerms
  positivity

abbrev PositiveArgumentExceedsOne := @exercise_4_5_1_positive

/-- Exercise 4.5.1(f). For x < y the positive quantity exp(x)
is increased by multiplication by exp(y−x). -/
theorem seriesExpStrictMono : StrictMono seriesExp := by
  intro x y less
  have factor := exercise_4_5_1_positive (sub_pos.mpr less)
  calc
    seriesExp x = seriesExp x * 1 := (mul_one _).symm
    _ < seriesExp x * seriesExp (y-x) := mul_lt_mul_of_pos_left factor (seriesExpPositive x)
    _ = seriesExp y := by rw [← theorem_4_5_2_d, show x + (y-x) = y by ring]

theorem theorem_4_5_2_f (x y : ℝ) : seriesExp x < seriesExp y ↔ x < y :=
  seriesExpStrictMono.lt_iff_lt

abbrev ExponentialOrderEquivalence := theorem_4_5_2_f

end

end Tao.Analysis2.Chapter04
