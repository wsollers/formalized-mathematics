import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Exercises 3.2.13–14 and 3.2.17. Bounds on finite prefixes. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset

private noncomputable def alternatingBlock (m n : ℕ) : ℝ :=
  ∑ k ∈ range n, (-1 : ℝ) ^ k / ((m : ℝ) + k + 1)

private theorem alternatingStep (m n : ℕ) :
    alternatingBlock m (n + 1) = 1 / (m + 1 : ℝ) - alternatingBlock (m + 1) n := by
  unfold alternatingBlock
  rw [sum_range_succ', sub_eq_neg_add, ← sum_neg_distrib]
  simp only [Nat.cast_zero, add_zero, pow_zero, Nat.cast_succ, pow_succ, mul_neg_one, neg_div]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show (m : ℝ) + (k + 1) + 1 = m + 1 + k + 1 by ring]

private theorem alternatingBounds (m n : ℕ) :
    0 ≤ alternatingBlock m n ∧ alternatingBlock m n ≤ 1 / (m + 1 : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [alternatingBlock, range_zero, sum_empty, le_refl, true_and]
    positivity
  | succ n ih =>
    rw [alternatingStep]
    obtain ⟨hl, hu⟩ := ih (m + 1)
    have h : 1 / (↑(m + 1) + 1 : ℝ) ≤ 1 / (m + 1 : ℝ) := by
      apply one_div_le_one_div_of_le (by positivity)
      rw [Nat.cast_succ]
      linarith
    exact ⟨sub_nonneg.mpr (hu.trans h), sub_le_self _ hl⟩

theorem exercise_3_2_13 (n : ℕ) :
    (∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / ((k : ℝ) + 1)) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have h := alternatingStep 0 n
  have hb := alternatingBounds 1 n
  norm_num at h hb
  have hs : alternatingBlock 0 (n + 1) ∈ Set.Icc (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hb.1, hb.2]
  simpa only [alternatingBlock, Nat.cast_zero, zero_add] using hs

abbrev AlternatingHarmonicPartialSumBounds := exercise_3_2_13

private theorem harmonicBlock (m : ℕ) (hm : 0 < m) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ range m, 1 / (((m + k : ℕ) : ℝ) + 1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  calc
    (1 / 2 : ℝ) = ∑ _k ∈ range m, 1 / (2 * (m : ℝ)) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp <;> ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      apply one_div_le_one_div_of_le (by positivity)
      have h : (m + k) + 1 ≤ 2 * m := by
        have := mem_range.mp hk
        omega
      exact_mod_cast h

theorem exercise_3_2_14 (n : ℕ) : 1 + (n : ℝ) / 2 ≤ (harmonic (2 ^ n) : ℝ) := by
  rw [p128_l64]
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ, mul_two, sum_range_add, Nat.cast_succ]
    linarith [harmonicBlock (2 ^ n) (by positivity)]

abbrev HarmonicDyadicLowerBound := exercise_3_2_14

/-- The printed hypotheses permit a negative first weight. -/
theorem exercise_3_2_17_counterexample :
    ∃ a b : ℕ → ℝ, StrictAnti b ∧ (∀ n, |∑ i ∈ range (n + 1), a i| ≤ 1) ∧
      1 * b 0 < |∑ i ∈ range 1, a i * b i| := by
  refine ⟨fun _ => 0, fun i => -((i : ℝ) + 1), ?_, ?_, ?_⟩
  · intro i j hij
    exact neg_lt_neg (add_lt_add_of_lt_of_le (Nat.cast_lt.mpr hij) le_rfl)
  · intro n
    simp
  · norm_num

abbrev NegativeWeightViolatesAbelBound := exercise_3_2_17_counterexample

theorem exercise_3_2_17_corrected (a b : ℕ → ℝ) (K : ℝ) (hb : Antitone b)
    (hpos : ∀ k, 0 ≤ b k) (hK : ∀ k, |∑ i ∈ range (k + 1), a i| ≤ K) (n : ℕ) :
    |∑ i ∈ range (n + 1), a i * b i| ≤ K * b 0 := by
  let s := fun k => ∑ i ∈ range (k + 1), a i
  have h (k : ℕ) : |s k * (b k - b (k + 1))| ≤ K * (b k - b (k + 1)) := by
    have hd := sub_nonneg.mpr (hb (Nat.le_succ k))
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_right (hK k) hd
  have ht : |s n * b n| ≤ K * b n := by
    rw [abs_mul, abs_of_nonneg (hpos n)]
    exact mul_le_mul_of_nonneg_right (hK n) (hpos n)
  rw [p130_l35 a b n]
  calc
    _ ≤ (∑ k ∈ range n, |s k * (b k - b (k + 1))|) + |s n * b n| :=
      (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)
    _ ≤ (∑ k ∈ range n, K * (b k - b (k + 1))) + K * b n :=
      add_le_add (sum_le_sum fun k _ => h k) ht
    _ = _ := by rw [← mul_sum, sum_range_sub']; ring

abbrev AbelBoundForNonnegativeWeights := exercise_3_2_17_corrected

end Bruckner.ElementaryRealAnalysis.Chapter03
