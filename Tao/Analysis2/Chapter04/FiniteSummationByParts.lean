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

open Filter Topology

variable {a b : ℕ → ℝ} {A B L : ℝ}

/-- Lemma 4.3.2 (PDF 87). Subtract the first partial sum from the
boundary terms. The three limits then determine the second sum. -/
theorem lemma_4_3_2 (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hs : NumericalSeriesSumsTo (fun n => (a (n+1)-a n)*b n) L) :
    NumericalSeriesSumsTo (fun n => a (n+1)*(b (n+1)-b n)) (A*B - a 0*b 0 - L) := by
  have boundary := (ha.mul hb).sub_const (a 0*b 0)
  apply (boundary.sub hs).congr
  intro N
  exact sub_eq_of_eq_add' (exercise_4_3_1_hint a b N).symm

/-- Equivalently, keep the first sum on the left as in the printed formula. -/
theorem summationByPartsIdentity (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hs : NumericalSeriesSumsTo (fun n => (a (n+1)-a n)*b n) L) :
    ∃ M, NumericalSeriesSumsTo (fun n => a (n+1)*(b (n+1)-b n)) M ∧
      L = A*B - a 0*b 0 - M :=
  ⟨_, lemma_4_3_2 ha hb hs, (sub_sub_cancel _ _).symm⟩

abbrev SummationByParts := @lemma_4_3_2
abbrev exercise_4_3_1 := @lemma_4_3_2
abbrev VerifySummationByParts := @exercise_4_3_1

end Tao.Analysis2.Chapter04
