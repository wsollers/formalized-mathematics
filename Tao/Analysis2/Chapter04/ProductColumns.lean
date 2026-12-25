import Tao.Analysis2.Chapter04.BinomialRows

/-! Theorem 4.4.1 (PDF 90–91). Bound the absolute row sums by DC
before interchanging rows and columns. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {u v : ℕ → ℝ} {U V : ℝ}

def productArray (u v : ℕ → ℝ) (p : ℕ × ℕ) := u p.2 * v p.1

theorem p090_l51 (hv : Summable v) (u : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑' m, |productArray u v (n,m)|) ≤
      (∑' n, |v n|) * (∑' m, |u m|) := by
  simp only [productArray,abs_mul,tsum_mul_right,← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (hv.abs.sum_le_tsum (Finset.range N) (fun _ _ => abs_nonneg _))
    (tsum_nonneg fun _ => abs_nonneg _)

abbrev ProductAbsoluteRowBound := @p090_l51

theorem p090_l52 (hu : Summable u) (hv : Summable v) :
    Summable (productArray u v) := by
  rw [← summable_abs_iff]
  refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun n => ?_,?_⟩
  · exact (hu.mul_right (v n)).abs
  · exact summable_of_sum_range_le (fun n => tsum_nonneg fun m => abs_nonneg _)
      (p090_l51 hv u)

abbrev AbsoluteProductArray := @p090_l52

/-- For fixed n, pull vₙ out of the row sum. This leaves U times
the second sequence, whose ordered partial sums tend to U V. -/
theorem p091_l20 (hu : Summable u)
    (first : NumericalSeriesSumsTo u U) (second : NumericalSeriesSumsTo v V) :
    NumericalSeriesSumsTo (fun n => ∑' m, productArray u v (n,m)) (U*V) := by
  have firstSum : (∑' m, u m) = U := tendsto_nhds_unique hu.hasSum.tendsto_sum_nat first
  have row (n : ℕ) : (∑' m, productArray u v (n,m)) = U * v n := by
    simp only [productArray, tsum_mul_right, firstSum]
  simp_rw [row]
  simpa only [Finset.mul_sum] using second.const_mul U

abbrev ProductByRows := @p091_l20

/-- First interchange of the product series (PDF 91). Evaluate the
rows at U times the second sequence, then sum in the opposite order.
The absolute row estimate justifies this change of order. -/
theorem p091_l38 (hu : Summable u) (hv : Summable v)
    (hs : NumericalSeriesSumsTo u U) (ht : NumericalSeriesSumsTo v V) :
    NumericalSeriesSumsTo (fun m => ∑' n, productArray u v (n,m)) (U*V) := by
  exact (orderedSumByColumns (p090_l52 hu hv) (p091_l20 hu hs ht)).2

abbrev ProductByColumns := @p091_l38

end

end Tao.Analysis2.Chapter04
