import Bruckner.ElementaryRealAnalysis.Chapter03.Finite
import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic

/-! §8.1 and Exercise 8.2.1. Cell `i` has book index `i + 1`.
The two endpoint sums and their common limit are computed before invoking
any integral. Only positive subdivision counts matter at `atTop`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Filter Set
open scoped Topology

noncomputable section

variable {n : ℕ}

abbrev p508_l22 (n i : ℕ) : ℝ := 1 + (i : ℝ) / n

abbrev CubicGrid := p508_l22

theorem p508_l21 (hn : 0 < n) :
    OrderedPartition 1 2 n (CubicGrid n) ∧
      ∀ i : ℕ, CubicGrid n (i + 1) - CubicGrid n i = 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw (i : ℕ) : CubicGrid n (i + 1) - CubicGrid n i = 1 / (n : ℝ) := by
    simp only [CubicGrid, p508_l22, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨⟨hn, by simp [CubicGrid, p508_l22], ?_, ?_⟩, hw⟩
  · norm_num [CubicGrid, p508_l22, div_self hn'.ne']
  · intro i _
    rw [← sub_pos, hw]
    exact div_pos zero_lt_one hn'

abbrev EqualSubdivisionOfOneToTwo := @p508_l21

abbrev p508_l26 (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, CubicGrid n (i + 1) ^ 3 * (1 / (n : ℝ))

abbrev CubicUpperArea := p508_l26

abbrev p509_l12 (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, CubicGrid n i ^ 3 * (1 / (n : ℝ))

abbrev CubicLowerArea := p509_l12

/-- Note 226. A cube is the increment of the square of a triangular number. -/
theorem note_226 (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 3) = ((n : ℝ) * (n + 1) / 2) ^ 2 := by
  let s := fun k : ℕ => (∑ j ∈ Finset.range k, ((j : ℝ) + 1)) ^ 2
  calc
    _ = ∑ i ∈ Finset.range n, (s (i + 1) - s i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [s, Chapter03.p128_l54, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [Chapter03.p129_l11 s]; simp [s, Chapter03.p128_l54]

abbrev SumOfCountingCubes := note_226

/-- Clearing the mesh denominator leaves the block of cubes from `n+1` to `2n`. -/
theorem exercise_8_2_1_finite (hn : 0 < n) :
    CubicUpperArea n = 15 / 4 + 7 / 2 * (1 / (n : ℝ)) + 3 / 4 * (1 / (n : ℝ)) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'
  calc
    _ = (∑ i ∈ Finset.range n, (((n + i : ℕ) : ℝ) + 1) ^ 3) / (n : ℝ) ^ 4 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [CubicGrid, p508_l22, Nat.cast_add, Nat.cast_one]
      field_simp
      <;> ring
    _ = _ := by
      rw [← Finset.sum_range_add_sub_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ 3) n n,
        note_226, note_226, Nat.cast_add]
      field_simp
      <;> ring

abbrev CubicRightSumPolynomial := @exercise_8_2_1_finite

theorem p509_l17_gap (hn : 0 < n) :
    CubicUpperArea n - CubicLowerArea n = 7 * (1 / (n : ℝ)) := by
  have hp := (p508_l21 hn).1
  let s := fun i => CubicGrid n i ^ 3 * (1 / (n : ℝ))
  change (∑ i ∈ Finset.range n, s (i + 1)) - (∑ i ∈ Finset.range n, s i) = _
  rw [← Finset.sum_sub_distrib, Chapter03.p129_l11 s]
  simp only [s, hp.2.2.1, hp.2.1]
  ring

abbrev CubicEndpointAreaGap := @p509_l17_gap

theorem p509_l12_finite (hn : 0 < n) :
    CubicLowerArea n = 15 / 4 - 7 / 2 * (1 / (n : ℝ)) + 3 / 4 * (1 / (n : ℝ)) ^ 2 := by
  linarith only [exercise_8_2_1_finite hn, p509_l17_gap hn]

abbrev CubicLeftSumPolynomial := @p509_l12_finite

theorem exercise_8_2_1 : Tendsto CubicUpperArea atTop (𝓝 (15 / 4)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu : Tendsto (fun n : ℕ =>
      15 / 4 + 7 / 2 * (1 / (n : ℝ)) + 3 / 4 * (1 / (n : ℝ)) ^ 2) atTop (𝓝 (15 / 4)) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      ((tendsto_const_nhds (x := (15 : ℝ) / 4)).add (h.const_mul (7 / 2))).add
        ((h.pow 2).const_mul (3 / 4))
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (exercise_8_2_1_finite hn).symm

abbrev CubicRightEndpointLimit := exercise_8_2_1

theorem p509_l17 :
    Tendsto CubicLowerArea atTop (𝓝 (15 / 4)) ∧ Tendsto CubicUpperArea atTop (𝓝 (15 / 4)) := by
  have h := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hl := exercise_8_2_1.sub (h.const_mul 7)
  simp only [mul_zero, sub_zero] at hl
  refine ⟨hl.congr' ?_, exercise_8_2_1⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  linarith only [p509_l17_gap hn]

abbrev CubicExhaustionLimits := p509_l17

theorem p509_l18 : Continuous (fun x : ℝ => x ^ 3) ∧ StrictMono (fun x : ℝ => x ^ 3) :=
  ⟨continuous_id.pow 3, (show Odd 3 from ⟨1, rfl⟩).strictMono_pow⟩

abbrev CubicContinuityAndStrictIncrease := p509_l18

theorem p509_l19 {t : ℕ → ℕ → ℝ} (ht : ∀ n, 0 < n → TagsOn n (CubicGrid n) (t n)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, t n i ^ 3 * (1 / (n : ℝ))) atTop (𝓝 (15 / 4)) := by
  have hm := p509_l18.2.monotone
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' p509_l17.1 p509_l17.2 ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hm (ht n hn i (Finset.mem_range.mp hi)).1) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hm (ht n hn i (Finset.mem_range.mp hi)).2) (by positivity)

abbrev CubicArbitraryTagLimit := @p509_l19

end

end Bruckner.ElementaryRealAnalysis.Chapter08
