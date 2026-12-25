import Tao.Analysis2.Chapter04.AbelRemainders
import Tao.Analysis2.Chapter04.ShiftedCoefficients

/-! Abel's theorem (PDF 87–89). Normalize at one and bound the remainder by
the series of absolute values. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter

variable {d : ℕ → ℝ} {D y : ℝ}

def weightedError (d : ℕ → ℝ) (D y : ℝ) (n : ℕ) :=
  |remainder d D (n+1)| * weight y n

def errorTotal (d : ℕ → ℝ) (D y : ℝ) := ∑' n, weightedError d D y n

theorem p088_l32 (hd : NumericalSeriesSumsTo d D) (hy : y ∈ Ico (0:ℝ) 1) :
    NumericalSeriesSumsTo (weightedError d D y) (errorTotal d D y) ∧
      |PowerSeriesSum 0 d y - D| ≤ errorTotal d D y := by
  have inside : |y| < 1 := by rw [abs_of_nonneg hy.1]; exact hy.2
  -- The null sequence of remainders is bounded. Compare against the
  -- telescoping series to justify summing the absolute values.
  obtain ⟨M, upper⟩ := (p087_l81 hd).2.1.abs.bddAbove_range
  have bound (n : ℕ) : |remainder d D n| ≤ M := upper ⟨n, rfl⟩
  have majorant : NumericalSeriesSumsTo (fun n => M * weight y n) M := by
    simpa only [Finset.mul_sum, zero_add, pow_zero, mul_one] using
      (p088_l78 inside 0).const_mul M
  have absolute : Chapter03.AbsolutelyConvergentNumericalSeries (weightedError d D y) := by
    apply orderedSeriesComparison _ ⟨_, majorant⟩
    intro n
    rw [abs_abs, weightedError, abs_of_nonneg (mul_nonneg (abs_nonneg _) (weightNonneg hy n))]
    exact mul_le_mul_of_nonneg_right (bound _) (weightNonneg hy n)
  have total : NumericalSeriesSumsTo (weightedError d D y) (errorTotal d D y) :=
    (summableOfAbsoluteSeries absolute).hasSum.tendsto_sum_nat
  refine ⟨total, ?_⟩
  have absoluteTerms : weightedError d D y =
      fun n => |remainder d D (n+1) * (y^(n+1)-y^n)| := by
    funext n
    rw [weightedError, abs_mul, abs_sub_comm (y^(n+1)),
      abs_of_nonneg (show 0 ≤ y^n-y^(n+1) from weightNonneg hy n), weight]
  rw [absoluteTerms] at total
  rw [abs_sub_comm]
  -- Apply the triangle inequality before taking the two limits.
  exact le_of_tendsto_of_tendsto (p088_l12 hd inside).abs total
    (Eventually.of_forall fun n => Finset.abs_sum_le_sum_abs _ (Finset.range n))

abbrev AbsoluteAbelEstimate := @p088_l32

end

end Tao.Analysis2.Chapter04
