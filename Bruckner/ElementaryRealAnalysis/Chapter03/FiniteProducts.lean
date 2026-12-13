import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! Exercises 3.2.15–16 and 3.2.18–20. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset

theorem exercise_3_2_15 (n : ℕ) :
    ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 3) * (k + 5)) =
      (1 / 3 + 1 / 8 - 1 / ((n + 1 : ℝ) * (n + 3)) - 1 / ((n + 2 : ℝ) * (n + 4))) / 4 := by
  let f := fun k : ℕ =>
    (1 / (((k : ℝ) + 1) * (k + 3)) + 1 / (((k : ℝ) + 2) * (k + 4))) / 4
  calc
    _ = ∑ k ∈ range n, (f k - f (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [f, Nat.cast_succ]
      field_simp
      <;> ring
    _ = _ := by
      rw [sum_range_sub']
      simp only [f, Nat.cast_zero, zero_add]
      ring

abbrev ReciprocalStepTwoTripleSum := exercise_3_2_15

/-- Alternative reading with the running index in the numerator. -/
theorem exercise_3_2_16_index (n : ℕ) (a b : ℝ) :
    ∑ k ∈ range n, (a * ((k : ℝ) + 1) + b) / ((k + 1 : ℝ) * (k + 2) * (k + 3)) =
      (a + b / 2) / 2 - (a * (n + 1 : ℝ) + b / 2) / ((n + 1 : ℝ) * (n + 2)) := by
  let f := fun k : ℕ => (a * ((k : ℝ) + 1) + b / 2) / ((k + 1 : ℝ) * (k + 2))
  calc
    _ = ∑ k ∈ range n, (f k - f (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      simp only [f, Nat.cast_succ]
      field_simp
      <;> ring
    _ = _ := by rw [sum_range_sub']; simp [f]

/-- The printed `r` is free, so the numerator is constant in `k`. -/
theorem exercise_3_2_16 (n : ℕ) (a b r : ℝ) :
    ∑ k ∈ range n, (a * r + b) / ((k + 1 : ℝ) * (k + 2) * (k + 3)) =
      (a * r + b) / 4 - (a * r + b) / (2 * (n + 1 : ℝ) * (n + 2)) := by
  have h := exercise_3_2_16_index n 0 (a * r + b)
  simp only [zero_mul, zero_add] at h
  rw [h, div_div, div_div, mul_assoc (2 : ℝ)]
  norm_num

abbrev LinearNumeratorTripleSum := exercise_3_2_16_index
abbrev FixedNumeratorTripleSum := exercise_3_2_16

theorem exercise_3_2_18 (p r : ℝ) (hr : r ≠ 0) (hd : 1 + r ≠ 0) (n : ℕ) :
    ∑ k ∈ range n, p / (1 + r) ^ (k + 1) = p / r * (1 - 1 / (1 + r) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    field_simp
    <;> ring

abbrev PresentValueOfAnnuity := exercise_3_2_18

theorem exercise_3_2_18_zero (p : ℝ) (n : ℕ) :
    ∑ k ∈ range n, p / (1 + 0 : ℝ) ^ (k + 1) = n * p := by
  simp

abbrev AnnuityAtZeroInterest := exercise_3_2_18_zero

theorem exercise_3_2_19 (a b : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ range 0, a i) = 1 ∧
    (∏ i ∈ range (n + 1), a i) = (∏ i ∈ range n, a i) * a n ∧
    (∏ i ∈ range n, a i * b i) = (∏ i ∈ range n, a i) * (∏ i ∈ range n, b i) ∧
    ((∏ i ∈ range n, a i) = 0 ↔ ∃ i < n, a i = 0) := by
  refine ⟨by simp, prod_range_succ _ _, prod_mul_distrib, ?_⟩
  simp only [prod_eq_zero_iff, mem_range]

abbrev FiniteProductLaws := exercise_3_2_19

theorem exercise_3_2_20 (n : ℕ) :
    ∏ k ∈ range (n + 1), (((k : ℝ) + 1) ^ 3 - 1) / (((k : ℝ) + 1) ^ 3 + 1) = 0 := by
  exact prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ n)) (by norm_num)

abbrev CubicProductVanishesAtFirstFactor := exercise_3_2_20

end Bruckner.ElementaryRealAnalysis.Chapter03
