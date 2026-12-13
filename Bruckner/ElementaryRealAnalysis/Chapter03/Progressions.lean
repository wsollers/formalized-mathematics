import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Bernoulli

/-! Exercises 3.2.6–10. Finite formulas do not imply convergence of a series. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset Filter
open scoped Topology

theorem exercise_3_2_6 (a d : ℝ) (n : ℕ) :
    ∑ k ∈ range n, (a + k * d) = (n : ℝ) * (2 * a + (n - 1) * d) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

abbrev ArithmeticProgressionSum := exercise_3_2_6

theorem exercise_3_2_6_limit (a d : ℝ) :
    (∃ x, OrderedSum (fun k => a + k * d) x) ↔ a = 0 ∧ d = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    have h := p149_l27 hx
    have hs := (tendsto_add_atTop_iff_nat 1).mpr h
    have he : (fun k : ℕ => a + (↑(k + 1) : ℝ) * d - (a + k * d)) = fun _ => d := by
      funext k
      rw [Nat.cast_succ]
      ring
    have hd : Tendsto (fun _ : ℕ => d) atTop (𝓝 0) := by
      rw [← he]
      simpa only [sub_zero] using hs.sub h
    have hd0 : d = 0 := tendsto_nhds_unique tendsto_const_nhds hd
    have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 0) := by simpa [hd0] using h
    exact ⟨tendsto_nhds_unique tendsto_const_nhds ha, hd0⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨0, by simpa [OrderedSum, definition_3_6] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))⟩

abbrev OnlyZeroArithmeticSeriesConverges := exercise_3_2_6_limit

theorem exercise_3_2_7 (n p : ℕ) :
    (∑ k ∈ Ico 1 (n + 1), (k : ℚ) ^ p) =
      ∑ i ∈ range (p + 1), bernoulli' i * (p + 1).choose i * (n : ℚ) ^ (p + 1 - i) / (p + 1) := by
  exact sum_Ico_pow n p

abbrev FaulhaberPositiveIndexFormula := exercise_3_2_7

theorem exercise_3_2_7_limit (p : ℕ) :
    ¬ ∃ x, OrderedSum (fun k => ((k : ℝ) + 1) ^ p) x := by
  rintro ⟨x, hx⟩
  have h : (1 : ℝ) ≤ 0 := ge_of_tendsto' (p149_l27 hx)
    (fun k => one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  exact zero_lt_one.not_ge h

abbrev PositivePowerSeriesDiverges := exercise_3_2_7_limit

/-- Note 38: the forward difference undoes prefix summation. -/
theorem exercise_3_2_8 (a b : ℕ → ℝ) (n : ℕ) :
    let s := fun k => ∑ i ∈ range k, a i
    s (n + 1) - s n = a n ∧
    s (n + 1) * b (n + 1) - s n * b n =
      a n * b n + s (n + 1) * (b (n + 1) - b n) := by
  intro s
  have h : s (n + 1) = s n + a n := sum_range_succ _ _
  rw [h]
  constructor <;> ring

abbrev DiscreteProductRule := exercise_3_2_8

theorem exercise_3_2_9 (n : ℕ) :
    ∑ k ∈ range n, (-1 : ℝ) ^ (k + 1) = ((-1 : ℝ) ^ n - 1) / 2 := by
  simp_rw [pow_succ]
  rw [← sum_mul, geom_sum_eq (by norm_num : (-1 : ℝ) ≠ 1)]
  ring

abbrev AlternatingSignsFromMinusOne := exercise_3_2_9

theorem exercise_3_2_10 (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt 2 ^ (2 * m) = (2 : ℝ) ^ m ∧
    ∑ k ∈ range (2 * m - 1), Real.sqrt 2 ^ (k + 2) =
      2 * (Real.sqrt 2 ^ (2 * m - 1) - 1) / (Real.sqrt 2 - 1) := by
  have hr : Real.sqrt 2 ≠ 1 := (Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)).ne'
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · rw [pow_mul, hs]
  · have hend : 2 * m - 1 = (2 * m - 2) + 1 := by omega
    rw [hend]
    simp_rw [show ∀ k : ℕ, Real.sqrt 2 ^ (k + 2) = Real.sqrt 2 ^ k * 2 from
      fun k => by rw [pow_add, hs]]
    rw [← sum_mul, geom_sum_eq hr]
    ring

abbrev GeometricSumThroughPowerOfTwo := exercise_3_2_10

end Bruckner.ElementaryRealAnalysis.Chapter03
