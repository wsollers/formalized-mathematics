import Tao.Analysis2.Chapter04.PowerSeriesCenter

/-! Exercise 4.3.1 (PDF 89). A sum over range N has N terms.
Taking N + 1 terms gives the two sums ending at index N in the hint. -/

namespace Tao.Analysis2.Chapter04

theorem exercise_4_3_1_hint (a b : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, (a (n+1) - a n) * b n) +
      (∑ n ∈ Finset.range N, a (n+1) * (b (n+1) - b n)) = a N * b N - a 0 * b 0 := by
  have productStep (n : ℕ) :
      (a (n+1) - a n) * b n + a (n+1) * (b (n+1) - b n) =
        a (n+1) * b (n+1) - a n * b n := by ring
  rw [← Finset.sum_add_distrib]
  simp_rw [productStep]
  exact Finset.sum_range_sub (fun n => a n * b n) N

abbrev SummationByPartsPrefixes := exercise_4_3_1_hint

end Tao.Analysis2.Chapter04
