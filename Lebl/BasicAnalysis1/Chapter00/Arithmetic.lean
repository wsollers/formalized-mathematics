import Lebl.BasicAnalysis1.Chapter00.Induction
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arithmetic exercises. The term with index `i` in a range sum has
one-based position `i + 1`. -/

namespace Lebl.BasicAnalysis1.Chapter00

theorem exercise_0_3_11 (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

abbrev ExponentialDominatesIndex := exercise_0_3_11

theorem exercise_0_3_13 (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * (i + 2)) = (n : ℝ) / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    field_simp
    <;> ring

abbrev ConsecutiveReciprocalSum := exercise_0_3_13

theorem exercise_0_3_14 (n : ℕ) :
    ∑ i ∈ Finset.range n, (i + 1) ^ 3 = (n * (n + 1) / 2) ^ 2 := by
  have scaled (m : ℕ) :
      4 * (∑ i ∈ Finset.range m, (i + 1) ^ 3) = (m * (m + 1)) ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  have h := scaled n
  rw [hk, ← two_mul] at h
  rw [hk, ← two_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [mul_pow] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h

abbrev SumOfCubes := exercise_0_3_14

theorem exercise_0_3_15 (n : ℕ) : 6 ∣ n ^ 3 + 5 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
    refine ⟨k + m + 1, ?_⟩
    calc
      (n+1)^3 + 5*(n+1) = (n^3 + 5*n) + 3*(n*(n+1)) + 6 := by ring
      _ = 6 * (k + m + 1) := by rw [hk, hm]; ring

abbrev CubicDivisibleBySix := exercise_0_3_15

theorem exercise_0_3_16 :
    IsLeast {n : ℕ | 1 ≤ n ∧ 2 * (n + 5)^2 < n^3} 7 ∧
    ∀ n : ℕ, 7 ≤ n → 2 * (n + 5)^2 < n^3 := by
  constructor
  · refine ⟨⟨by decide, by decide⟩, ?_⟩
    rintro n ⟨hn, h⟩
    by_contra! hsmall
    interval_cases n <;> norm_num at h
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]

abbrev CubicThresholdSeven := exercise_0_3_16

theorem exercise_0_3_17 (n : ℕ) (hn : 1 ≤ n) : n^2 < 2^n ↔ n = 1 ∨ 5 ≤ n := by
  constructor
  · intro h
    by_cases hlarge : 5 ≤ n
    · exact Or.inr hlarge
    · have : n ≤ 4 := by omega
      interval_cases n <;> norm_num at *
  · rintro (rfl | hlarge)
    · decide
    · refine p012_l49 5 (fun k => k^2 < 2^k) (by decide) ?_ n hlarge
      intro k hk ih
      rw [pow_succ (2 : ℕ) k]
      nlinarith [Nat.mul_le_mul_right k hk]

abbrev SquaresBelowPowersOfTwo := exercise_0_3_17

end Lebl.BasicAnalysis1.Chapter00
