import Tao.Analysis2.Chapter04.LogarithmInverse
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Theorem 4.5.6(d), Exercise 4.5.5 (PDF 93–95).
Express a real power in terms of the exponential before taking logarithms. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter11

variable {x : ℝ}

theorem powerAsExponential (hx : 0 < x) (y : ℝ) :
    x^y = seriesExp (y * seriesLog x) := by
  have h := MultiplyRealExponents _ eulerPositive (seriesLog x) y
  simp only [AnalyticPowerBridge] at h
  rw [← exercise_4_5_3,seriesExpLog hx,mul_comm,← exercise_4_5_3] at h
  exact h

theorem theorem_4_5_6_d (hx : 0 < x) (y : ℝ) :
    seriesLog (x^y) = y * seriesLog x := by
  rw [powerAsExponential hx,seriesLogExp]

abbrev LogarithmOfRealPower := @theorem_4_5_6_d

end

end Tao.Analysis2.Chapter04
