import Bridger.RealAnalysisConstructive.Chapter00.Naturals
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exercises 5 and 6. Explicit induction steps and an effective eventual threshold. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

-- The backwards calculation is only a necessary condition until we prove the converse.
theorem exercise_0_2_5_first (n : ℕ) (hn : 1 < n) :
    ((n + 1) ^ 2 > (n + 1) + 1 ↔ n ^ 2 + n > 1) ∧ n ^ 2 + n > 1 := by
  rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
  omega

abbrev RepairBackwardInductionStep := exercise_0_2_5_first

theorem exercise_0_2_5 (n : ℕ) (hn : 1 < n) : n ^ 2 > n + 1 := by
  have h : 2 ≤ n := hn
  clear hn
  induction n, h using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h₁ : k ^ 2 + 2 * k + 1 > 3 * k + 2 := by omega
    have h₂ : 3 * k + 2 > k + 2 := by omega
    rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]
    exact lt_trans h₂ h₁

abbrev ForwardSquareInduction := exercise_0_2_5

theorem exercise_0_2_6_a (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, (i + 1) ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  have h : n * (n + 1) * (2 * n + 1) =
      6 * ∑ i ∈ Finset.range n, (i + 1) ^ 2 := by
    replace hn : 1 ≤ n := hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [Finset.sum_range_succ, mul_add 6, ← ih]
      ring
  rw [h, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

abbrev FirstSquareSum := exercise_0_2_6_a

theorem exercise_0_2_6_b (n : ℕ) (hn : 4 ≤ n) : Nat.factorial n > 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2))
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ k + 1))

abbrev FactorialBeatsPowersOfTwo := exercise_0_2_6_b

theorem exercise_0_2_6_c (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : R) (hx : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≥ 1 + n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + x by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := R) n) (sq_nonneg x)]

abbrev BernoulliByPositiveMultiplier := exercise_0_2_6_c

theorem exercise_0_2_6_c_range (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : R) (hx : -2 ≤ x) (n : ℕ) : (1 + x) ^ n ≥ 1 + n * x :=
  one_add_mul_le_pow hx n

abbrev WiderBernoulliRange := exercise_0_2_6_c_range

theorem exercise_0_2_6_c_failure : ¬ (1 + (-4 : ℤ)) ^ 3 ≥ 1 + 3 * (-4 : ℤ) := by norm_num

abbrev UnrestrictedBernoulliFails := exercise_0_2_6_c_failure

theorem exercise_0_2_6_d (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : R) (hu : 0 ≤ u) (h : u ≤ 1) (n : ℕ) (hn : 0 < n) :
    (1 - u) ^ n ≤ 1 - u ^ n := by
  replace hn : 1 ≤ n := hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    have h₁ := mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr h) n)
      (show 1 - u ≤ 1 by linarith)
    have h₂ := mul_le_of_le_one_right (pow_nonneg hu n) h
    linarith

abbrev ComplementaryPowers := exercise_0_2_6_d

theorem exercise_0_2_6_d_zero (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : R) : ¬ (1 - u) ^ 0 ≤ 1 - u ^ 0 := by simp

abbrev ComplementaryZerothPowers := exercise_0_2_6_d_zero

theorem exercise_0_2_6_e (R : Type) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (u : R) (hu : 0 ≤ u) (n : ℕ) (hn : 0 < n) : 1 - u ^ n ≤ n * (1 - u) := by
  have h := exercise_0_2_6_c R (u - 1) (by linarith) n
  rw [show 1 + (u - 1) = u by ring] at h
  linarith

abbrev PowerDeficit := exercise_0_2_6_e

theorem exercise_0_2_6_f (n : ℕ) (hn : 4 < n) : 2 ^ n > n ^ 2 := by
  have h : 5 ≤ n := hn
  clear hn
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2 : ℕ)]
    nlinarith [Nat.mul_le_mul_left n hn]

abbrev BinaryGrowthBeatsSquares := exercise_0_2_6_f

theorem exercise_0_2_6_f_eventually (n : ℕ) (hn : 20000 ≤ n) : 100 ^ n > n ^ 100 := by
  let m := n / 100
  have hm : 200 ≤ m := by unfold m; omega
  have hnm : n < 100 * (m + 1) := by unfold m; omega
  have hsq : n < m ^ 2 := by nlinarith [Nat.mul_le_mul_left m hm]
  have hpow : n < 2 ^ m := lt_trans hsq (exercise_0_2_6_f m (by omega))
  calc
    n ^ 100 < (2 ^ m) ^ 100 := pow_lt_pow_left₀ hpow (Nat.zero_le _) (by decide)
    _ = 2 ^ (m * 100) := (pow_mul _ _ _).symm
    _ ≤ (2 : ℕ) ^ n := pow_le_pow_right₀ (by decide) (by unfold m; omega)
    _ ≤ 100 ^ n := Nat.pow_le_pow_left (by decide) n

abbrev HundredthPowerThreshold := exercise_0_2_6_f_eventually

end Bridger.RealAnalysisConstructive.Chapter00
