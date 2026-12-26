import Tao.Analysis2.Chapter04.LogarithmInverse

/-! Theorem 4.5.6(d), Exercise 4.5.5 (PDF 93–95).
Express a real power in terms of the exponential before taking logarithms.
Exercise 4.5.10 uses the same identity to prove joint continuity. -/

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

open Set

/-- Exercise 4.5.10 (PDF 95). Use both projections on the product
domain to obtain joint continuity of y log x before composing with exp. -/
theorem exercise_4_5_10 :
    ContinuousOn (fun z : ℝ × ℝ => z.1 ^ z.2) (Ioi 0 ×ˢ univ) := by
  have logarithm : ContinuousOn (fun z : ℝ × ℝ => seriesLog z.1) (Ioi 0 ×ˢ univ) :=
    p093_l35.1.comp continuous_fst.continuousOn (fun _ inside => inside.1)
  have product : ContinuousOn (fun z : ℝ × ℝ => z.2 * seriesLog z.1) (Ioi 0 ×ˢ univ) :=
    continuous_snd.continuousOn.mul logarithm
  have exponential := theorem_4_5_2_c.1.comp_continuousOn product
  exact exponential.congr (fun z inside => powerAsExponential inside.1 z.2)

abbrev RealPowerJointContinuity := exercise_4_5_10

end

end Tao.Analysis2.Chapter04
