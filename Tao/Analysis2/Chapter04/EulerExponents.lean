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

/-- For q = m/n both positive candidates have nth power eᵐ.
The denominator n is positive, so the two candidates are equal. -/
theorem exercise_4_5_3_rational (q : ℚ) :
    seriesExp q = eulerNumber ^ (q:ℝ) := by
  have numerator : (q:ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  have positive : 0 < eulerNumber ^ (q:ℝ) := Real.rpow_pos_of_pos eulerPositive _
  apply (pow_left_inj₀ (seriesExpPositive _).le positive.le q.den_pos.ne').mp
  calc
    seriesExp q ^ q.den = seriesExp ((q:ℝ) * q.den) := (expNaturalMultiple _ _).symm
    _ = eulerNumber ^ q.num := by rw [numerator, exercise_4_5_3_integer]
    _ = eulerNumber ^ ((q:ℝ) * q.den) := by rw [numerator, Real.rpow_intCast]
    _ = (eulerNumber ^ (q:ℝ)) ^ q.den := Real.rpow_mul_natCast eulerPositive.le _ _

abbrev EulerRationalExponents := exercise_4_5_3_rational

end Tao.Analysis2.Chapter04
