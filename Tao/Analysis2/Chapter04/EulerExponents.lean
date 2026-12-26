import Tao.Analysis2.Chapter04.EulerSeries

/-! Exercise 4.5.3 (PDF 94–95). Start with natural exponents,
using the addition formula at the induction step. -/

namespace Tao.Analysis2.Chapter04

theorem expNaturalMultiple (x : ℝ) (n : ℕ) :
    seriesExp (x * n) = seriesExp x ^ n := by
  induction n with
  | zero => simp [seriesExpZero]
  | succ n previous =>
    calc
      seriesExp (x * ((n+1:ℕ):ℝ)) = seriesExp (x * n + x) := by
        rw [Nat.cast_succ, mul_add, mul_one]
      _ = seriesExp (x * n) * seriesExp x := theorem_4_5_2_d _ _
      _ = seriesExp x ^ (n+1) := by rw [previous, pow_succ]

theorem exercise_4_5_3_natural (n : ℕ) : seriesExp n = eulerNumber ^ n := by
  simpa only [one_mul, eulerNumber, definition_4_5_3] using expNaturalMultiple 1 n

abbrev EulerNaturalExponents := exercise_4_5_3_natural

/-- The negative integer −(n+1) is covered by the reciprocal identity
applied to the positive natural exponent n+1. -/
theorem exercise_4_5_3_integer (z : ℤ) : seriesExp z = eulerNumber ^ z := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using
      exercise_4_5_3_natural n
  | negSucc n =>
    rw [Int.cast_negSucc, zpow_negSucc]
    calc
      seriesExp (-((n+1 : ℕ) : ℝ)) = 1 / seriesExp ((n+1 : ℕ) : ℝ) :=
        (theorem_4_5_2_e.2 _).2
      _ = (eulerNumber ^ (n+1))⁻¹ := by rw [exercise_4_5_3_natural, one_div]

abbrev EulerIntegerExponents := exercise_4_5_3_integer

end Tao.Analysis2.Chapter04
