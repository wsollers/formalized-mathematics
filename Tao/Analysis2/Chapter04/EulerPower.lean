import Tao.Analysis2.Chapter04.EulerNumber
import Tao.Analysis1.Chapter06.RealPowers

/-! Proposition 4.5.4 and Exercise 4.5.3 (PDF 93–95).
Natural, integer and rational exponents, followed by rational approximation. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Tao.Analysis1.Chapter05 Tao.Analysis1.Chapter06

theorem eulerPositive : 0 < eulerNumber := seriesExpPositive 1

theorem p093_l27 : 1 < eulerNumber := exercise_4_5_1_positive zero_lt_one

abbrev EulerNumberGreaterThanOne := p093_l27

theorem expNaturalMultiple (x : ℝ) (n : ℕ) :
    seriesExp (x * n) = seriesExp x ^ n := by
  induction n with
  | zero => simp [seriesExpZero]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,theorem_4_5_2_d,ih,pow_succ]

theorem exercise_4_5_3_natural (n : ℕ) : seriesExp n = eulerNumber ^ n := by
  simpa only [one_mul,eulerNumber,definition_4_5_3] using expNaturalMultiple 1 n

abbrev EulerNaturalExponents := exercise_4_5_3_natural

theorem exercise_4_5_3_integer (z : ℤ) : seriesExp z = eulerNumber ^ z := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast,Int.cast_natCast,zpow_natCast] using exercise_4_5_3_natural n
  | negSucc n =>
    rw [Int.cast_negSucc,(theorem_4_5_2_e.2 _).2,one_div,zpow_negSucc,
      exercise_4_5_3_natural]

abbrev EulerIntegerExponents := exercise_4_5_3_integer

theorem exercise_4_5_3_rational (q : ℚ) :
    seriesExp q = RationalPower eulerNumber eulerPositive q := by
  apply (pow_left_inj₀ (seriesExpPositive _).le
    (RationalPowerPositive _ _ q).le q.den_pos.ne').mp
  have hq : (q:ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
  rw [← expNaturalMultiple,hq,exercise_4_5_3_integer,← RationalPowerAgreement]
  have h (x : ℝ) (hx : 0 < x) (n : ℕ) : x^n = RealPower x hx n := by
    rw [AnalyticPowerBridge,Real.rpow_natCast]
  rw [h _ (RealPowerPositive ..),MultiplyRealExponents,hq,AnalyticPowerBridge,Real.rpow_intCast]

abbrev EulerRationalExponents := exercise_4_5_3_rational

theorem proposition_4_5_4 (x : ℝ) : seriesExp x = RealPower eulerNumber eulerPositive x := by
  obtain ⟨q,hq⟩ := RationalApproximants x
  have hc := (theorem_4_5_2_c.1.tendsto x).comp hq
  apply tendsto_nhds_unique hc
  apply (RealPowerByAnyStream _ eulerPositive _ _ hq).congr
  intro n
  exact (exercise_4_5_3_rational (q n)).symm

abbrev ExponentialAsEulerPower := proposition_4_5_4

theorem exercise_4_5_3 (x : ℝ) : seriesExp x = eulerNumber ^ x :=
  (proposition_4_5_4 x).trans (AnalyticPowerBridge ..)

abbrev VerifyEulerPowerIdentity := exercise_4_5_3

end

end Tao.Analysis2.Chapter04
