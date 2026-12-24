import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! §1.4. The five decimal truncations in Example 1.4.8 (PDF 31, line 9). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Real

def rationalPi (n : ℕ) : ℚ := ⌊π * 10 ^ n⌋ / (10 : ℚ) ^ n

theorem piDecimalCast (n : ℕ) :
    (rationalPi n : ℝ) = (⌊π * 10 ^ n⌋ : ℝ) / 10 ^ n := by
  simp [rationalPi]

theorem p031_l09 :
    (rationalPi 0 : ℝ) = 3 ∧ (rationalPi 1 : ℝ) = 3.1 ∧
    (rationalPi 2 : ℝ) = 3.14 ∧ (rationalPi 3 : ℝ) = 3.141 ∧ (rationalPi 4 : ℝ) = 3.1415 := by
  have truncation (places : ℕ) (digits : ℤ)
      (bounds : digits ≤ π * 10 ^ places ∧ π * 10 ^ places < (digits : ℝ) + 1) :
      (rationalPi places : ℝ) = (digits : ℝ) / 10 ^ places := by
    rw [piDecimalCast, Int.floor_eq_iff.mpr bounds]
  have lower := Real.pi_gt_d4
  have upper := Real.pi_lt_d4
  rw [truncation 0 3, truncation 1 31, truncation 2 314, truncation 3 3141, truncation 4 31415]
  all_goals norm_num
  all_goals constructor <;> linarith

abbrev InitialPiDecimals := p031_l09

end
end Tao.Analysis2.Chapter01
