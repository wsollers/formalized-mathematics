import Tao.Analysis2.Chapter04.LogarithmInverse
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Theorem 4.5.6(a–d), Exercise 4.5.5 (PDF 93–95).
The inverse theorem gives the derivative. The addition and power
identities for the exponential give the algebraic logarithm laws. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter11

variable {a b x y : ℝ}

theorem theorem_4_5_6_a (ha : 0 < a) (hab : a ≤ b) :
    RI (Icc a b) (fun t => 1/t) (seriesLog b - seriesLog a) := by
  apply primitiveIntegral hab
  · exact continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  exact fun _ h => theorem_4_5_6_a_derivative (ha.trans_le h.1)

abbrev LogarithmIntegral := @theorem_4_5_6_a

theorem theorem_4_5_6_b (hx : 0 < x) (hy : 0 < y) :
    seriesLog (x*y) = seriesLog x + seriesLog y := by
  apply seriesExpStrictMono.injective
  rw [seriesExpLog (mul_pos hx hy),theorem_4_5_2_d,seriesExpLog hx,seriesExpLog hy]

abbrev LogarithmOfProduct := @theorem_4_5_6_b

theorem theorem_4_5_6_c :
    seriesLog 1 = 0 ∧ ∀ x, 0 < x → seriesLog (1/x) = -seriesLog x := by
  refine ⟨by rw [← seriesExpZero,seriesLogExp],fun x hx => ?_⟩
  apply seriesExpStrictMono.injective
  rw [seriesExpLog (by positivity : 0 < 1/x),(theorem_4_5_2_e.2 _).2,seriesExpLog hx]

abbrev LogarithmOfOneAndReciprocal := theorem_4_5_6_c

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
