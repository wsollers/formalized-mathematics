import Tao.Analysis2.Chapter03.IntervalPolynomials
import Mathlib.Data.Nat.Choose.Sum

/-! Lemma 3.8.13, PDF 74–75. Interchange two finite sums by padding the
triangle with zeros, then collect all terms with the same power of x. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

def coefficientIntegrand (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (k : ℕ) (y : ℝ) :=
  f y * ∑ j ∈ Finset.Icc k n, c j * j.choose k * (-y)^(j-k)

theorem p075_l03 (f : ℝ → ℝ) (n : ℕ) (c : ℕ → ℝ) (x y : ℝ) :
    f y * expansion n c (x-y) =
      ∑ k ∈ Finset.range (n+1), x^k * coefficientIntegrand f n c k y := by
  -- Outside the triangle k ≤ j, the binomial coefficient vanishes.
  let A (j k : ℕ) := x^k * (f y * (c j * j.choose k * (-y)^(j-k)))
  calc
    _ = ∑ j ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1), A j k := by
      rw [expansion,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [sub_eq_add_neg,add_pow x (-y) j,Finset.mul_sum,Finset.mul_sum]
      refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono (show j+1 ≤ n+1 by omega))
        (f := A j) ?_)
      · exact Finset.sum_congr rfl (fun k _ => by dsimp [A]; ring)
      · intro k _ hk
        rw [Finset.mem_range] at hk
        simp [A,Nat.choose_eq_zero_of_lt (show j < k by omega)]
    _ = _ := by
      -- Each column k retains precisely the rows k through n.
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coefficientIntegrand,Finset.mul_sum,Finset.mul_sum]
      symm
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
      · intro j hj hn
        have hj' := Finset.mem_range.mp hj
        rw [Finset.mem_Icc] at hn
        simp [Nat.choose_eq_zero_of_lt (show j < k by omega)]

abbrev InterchangeBinomialSums := p075_l03

end
end Tao.Analysis2.Chapter03
