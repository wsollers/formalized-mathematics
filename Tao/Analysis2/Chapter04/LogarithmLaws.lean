import Tao.Analysis2.Chapter04.LogarithmInverse

/-! Theorem 4.5.6(d), Exercise 4.5.5 (PDF 93–95).
Express a real power in terms of the exponential before taking logarithms. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

variable {x : ℝ}

theorem powerAsExponential (hx : 0 < x) (y : ℝ) :
    x ^ y = seriesExp (y * seriesLog x) := by
  have base : eulerNumber ^ seriesLog x = x := by
    rw [← proposition_4_5_4, seriesExpLog hx]
  calc
    x ^ y = (eulerNumber ^ seriesLog x) ^ y := by rw [base]
    _ = eulerNumber ^ (seriesLog x * y) := (Real.rpow_mul eulerPositive.le _ _).symm
    _ = seriesExp (y * seriesLog x) := by rw [mul_comm, proposition_4_5_4]

theorem theorem_4_5_6_d (hx : 0 < x) (y : ℝ) :
    seriesLog (x ^ y) = y * seriesLog x := by
  rw [powerAsExponential hx, seriesLogExp]

abbrev LogarithmOfRealPower := @theorem_4_5_6_d

end

end Tao.Analysis2.Chapter04
