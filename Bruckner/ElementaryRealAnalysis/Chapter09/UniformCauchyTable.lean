import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchyPowers
import Mathlib.Tactic.NormNum

/-! Example 9.8, PDF 570. The last exponent drawn is 100; it is not
the first exponent at which the sample at 0.99 is below 0.1. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set

theorem figure_9_4 :
    PointwiseLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
    ¬ UniformLimitOn (fun n x => x ^ (n + 1)) PowerEndpointLimit (Icc 0 1) ∧
    (∀ n ∈ ({2, 4, 22, 100} : Set ℕ), (0 : ℝ) ^ n = 0 ∧ (1 : ℝ) ^ n = 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, x ^ 100 < x ^ 22 ∧ x ^ 22 < x ^ 4 ∧ x ^ 4 < x ^ 2) ∧
    (1 / 10 : ℝ) ^ 2 < 1 / 10 ∧ (1 / 2 : ℝ) ^ 4 < 1 / 10 ∧
      (9 / 10 : ℝ) ^ 22 < 1 / 10 ∧ 1 / 10 < (99 / 100 : ℝ) ^ 100 := by
  refine ⟨p571_l19.1, p571_l19.2, ?_, ?_, ?_⟩
  · intro n hn
    have h : n ≠ 0 := by
      rintro rfl
      norm_num at hn
    exact ⟨zero_pow h, one_pow n⟩
  · intro x hx
    exact ⟨pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 (by decide),
      pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 (by decide),
      pow_lt_pow_right_of_lt_one₀ hx.1 hx.2 (by decide)⟩
  · norm_num

abbrev FourPowerCurvesAndTheirTenthToleranceSamples := figure_9_4

private theorem firstBelowTenth (p q n : ℕ) (hp : p ≤ q) (hq : 0 < q)
    (before : q ^ (n - 1) ≤ 10 * p ^ (n - 1)) (after : 10 * p ^ n < q ^ n) :
    IsLeast {j : ℕ | ((p : ℝ) / q) ^ j < 1 / 10} n := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : (0 : ℝ) < 10 := by norm_num
  have hb : 1 / 10 ≤ ((p : ℝ) / q) ^ (n - 1) := by
    rw [div_pow, div_le_div_iff₀ ht (pow_pos hq' (n - 1)), one_mul, mul_comm]
    exact_mod_cast before
  constructor
  · change ((p : ℝ) / q) ^ n < 1 / 10
    rw [div_pow, div_lt_div_iff₀ (pow_pos hq' n) ht, one_mul, mul_comm]
    exact_mod_cast after
  · intro j hj
    apply le_of_not_gt
    intro hjn
    have h₀ : (0 : ℝ) ≤ p / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hq'.le
    have h₁ : (p : ℝ) / q ≤ 1 := (div_le_one hq').mpr (by exact_mod_cast hp)
    exact (hb.trans (pow_le_pow_of_le_one h₀ h₁ (Nat.le_sub_one_of_lt hjn))).not_gt hj

theorem p570_l08 :
    IsLeast {n : ℕ | (1 / 10 : ℝ) ^ n < 1 / 10} 2 ∧
    IsLeast {n : ℕ | (1 / 2 : ℝ) ^ n < 1 / 10} 4 ∧
    IsLeast {n : ℕ | (9 / 10 : ℝ) ^ n < 1 / 10} 22 ∧
    IsLeast {n : ℕ | (99 / 100 : ℝ) ^ n < 1 / 10} 230 ∧
    IsLeast {n : ℕ | (999 / 1000 : ℝ) ^ n < 1 / 10} 2302 ∧
    IsLeast {n : ℕ | (9999 / 10000 : ℝ) ^ n < 1 / 10} 23025 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      firstBelowTenth 1 10 2 (by decide) (by decide) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_one, Nat.cast_ofNat] using
      firstBelowTenth 1 2 4 (by decide) (by decide) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      firstBelowTenth 9 10 22 (by decide) (by decide) (by norm_num) (by norm_num)
  · simpa only [Nat.cast_ofNat] using
      firstBelowTenth 99 100 230 (by decide) (by decide) (by norm_num) (by norm_num)
  · have hb : (1000 : ℕ) ^ (2302 - 1 : ℕ) ≤ 10 * 999 ^ (2302 - 1 : ℕ) := by
      simp only [show 2302 - 1 = 23 * 100 + 1 by rfl, pow_add, pow_mul]
      norm_num
    have ha : 10 * 999 ^ 2302 < (1000 : ℕ) ^ 2302 := by
      simp only [show 2302 = 23 * 100 + 2 by rfl, pow_add, pow_mul]
      norm_num
    simpa only [Nat.cast_ofNat] using firstBelowTenth 999 1000 2302 (by decide) (by decide) hb ha
  · have hb : (10000 : ℕ) ^ (23025 - 1 : ℕ) ≤ 10 * 9999 ^ (23025 - 1 : ℕ) := by
      simp only [show 23025 - 1 = 150 * 153 + 74 by rfl, pow_add, pow_mul]
      norm_num
    have ha : 10 * 9999 ^ 23025 < (10000 : ℕ) ^ 23025 := by
      simp only [show 23025 = 150 * 153 + 75 by rfl, pow_add, pow_mul]
      norm_num
    simpa only [Nat.cast_ofNat] using firstBelowTenth 9999 10000 23025 (by decide) (by decide) hb ha

abbrev FirstExponentsBelowOneTenthAtSixSamples := p570_l08

end Bruckner.ElementaryRealAnalysis.Chapter09
