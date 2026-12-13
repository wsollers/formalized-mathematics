import Bruckner.ElementaryRealAnalysis.Chapter03.InfiniteProductExercises
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! §3.11.7. Absolute convergence is applied to the increments, not the factors. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset InfiniteProduct
open scoped Topology
noncomputable section

def exercise_3_11_7 (a : ℕ → ℝ) : Prop :=
  ∃ p, OrderedProduct (fun k => 1 + |a k|) p

abbrev AbsoluteProduct := exercise_3_11_7

theorem exercise_3_11_7_b (a : ℕ → ℝ) :
    AbsoluteProduct a ↔ ∃ s, OrderedSum (fun k => |a k|) s := by
  exact nonnegative_criterion fun k => abs_nonneg (a k)

abbrev AbsoluteProductIffAbsoluteSeries := exercise_3_11_7_b

namespace InfiniteProduct

lemma absolute_iff (a : ℕ → ℝ) : AbsoluteProduct a ↔ Summable a := by
  rw [exercise_3_11_7_b, ordered_nonneg (fun k => abs_nonneg (a k)), summable_abs_iff]

end InfiniteProduct

theorem exercise_3_11_7_a {a : ℕ → ℝ} (ha : AbsoluteProduct a) :
    ∃ p, OrderedProduct (fun k => 1 + a k) p := by
  have hs := (absolute_iff a).mp ha
  rw [log_criterion]
  refine ⟨?_, ⟨_, (Real.summable_log_one_add_of_summable hs).hasSum.tendsto_sum_nat⟩⟩
  filter_upwards [hs.tendsto_atTop_zero.eventually_const_lt neg_one_lt_zero] with k hk
  linarith

abbrev AbsoluteProductConverges := @exercise_3_11_7_a

theorem exercise_3_11_7_c (x : ℝ) :
    AbsoluteProduct (fun k => x / ((k : ℝ) + 1)) ↔ x = 0 := by
  rw [absolute_iff]
  by_cases hx : x = 0
  · simp [hx]
  have h : ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 1)) := by
    simpa only [Real.rpow_one, lt_self_iff_false, iff_false] using pseries 1
  have he := summable_mul_left_iff (f := fun k : ℕ => 1 / ((k : ℝ) + 1)) hx
    (L := SummationFilter.unconditional ℕ)
  simpa only [mul_one_div, iff_false, h, hx] using he

abbrev AbsoluteHarmonicProductParameter := exercise_3_11_7_c

theorem exercise_3_11_7_d (x : ℝ) :
    AbsoluteProduct (fun k => x / ((k : ℝ) + 1) ^ 2) := by
  apply (absolute_iff _).mpr
  simpa only [Real.rpow_two, mul_one_div] using ((pseries 2).mpr (by norm_num)).mul_left x

abbrev AbsoluteReciprocalSquareProduct := exercise_3_11_7_d

theorem exercise_3_11_7_e (x : ℝ) :
    AbsoluteProduct (fun k => x ^ (k + 1)) ↔ x ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [Set.mem_Ioo, absolute_iff, summable_nat_add_iff (f := fun k : ℕ => x ^ k) 1,
    summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_lt]

abbrev AbsoluteGeometricProductInterval := exercise_3_11_7_e

namespace InfiniteProduct

-- The initial zero is not paired. Each following even/odd pair multiplies to one.
def pairedTail (k : ℕ) : ℝ := 1 + (-1 : ℝ) ^ k / ((k : ℝ) + 2)

lemma pair_cancel (m : ℕ) : pairedTail (2 * m) * pairedTail (2 * m + 1) = 1 := by
  unfold pairedTail
  rw [pow_add, pow_mul, Nat.cast_add, Nat.cast_one]
  norm_num
  field_simp
  ring

lemma even_prefix (m : ℕ) : ProductPrefix pairedTail (2 * m) = 1 := by
  unfold ProductPrefix p222_l32
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, prod_range_succ,
      prod_range_succ, ih, one_mul, pair_cancel]

lemma paired_bounds (n : ℕ) : 1 ≤ ProductPrefix pairedTail n ∧
    ProductPrefix pairedTail n ≤ 1 + 1 / ((n : ℝ) + 1) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [even_prefix]
    exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
  · have h : ProductPrefix pairedTail (2 * m + 1) = 1 + 1 / (((2 * m : ℕ) : ℝ) + 2) := by
      have hstep : ProductPrefix pairedTail (2 * m + 1) =
          ProductPrefix pairedTail (2 * m) * pairedTail (2 * m) := prod_range_succ _ _
      rw [hstep, even_prefix, one_mul, pairedTail, pow_mul]
      norm_num
    rw [h, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    exact ⟨le_add_of_nonneg_right (by positivity), le_rfl⟩

lemma paired_limit : Tendsto (ProductPrefix pairedTail) atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (paired_bounds n).1) (fun n => (paired_bounds n).2)

end InfiniteProduct

theorem exercise_3_11_7_f :
    OrderedProduct (fun k => 1 + (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) 0 ∧
    ¬ AbsoluteProduct (fun k => (-1 : ℝ) ^ (k + 1) / ((k : ℝ) + 1)) := by
  constructor
  · have he (k : ℕ) :
        1 + (-1 : ℝ) ^ (1 + k + 1) / (((1 + k : ℕ) : ℝ) + 1) = pairedTail k := by
      rw [Nat.add_comm 1 k, show k + 1 + 1 = k + 2 by rfl, pow_add, pairedTail]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨1, 1, ?_, one_ne_zero, ?_, ?_⟩
    · intro k
      dsimp only
      rw [he]
      intro hk
      have hn : ProductPrefix pairedTail (k + 1) = 0 :=
        prod_eq_zero (mem_range.mpr (Nat.lt_succ_self k)) hk
      exact not_le_of_gt zero_lt_one (hn ▸ (paired_bounds (k + 1)).1)
    · simp_rw [he]
      exact paired_limit
    · norm_num [ProductPrefix, p222_l32]
  · have h : ¬ AbsoluteProduct (fun k => 1 / ((k : ℝ) + 1)) :=
      mt (exercise_3_11_7_c 1).mp one_ne_zero
    simpa only [AbsoluteProduct, exercise_3_11_7, abs_div, abs_pow, abs_neg, abs_one,
      one_pow] using h

abbrev AlternatingHarmonicProductIsConditional := exercise_3_11_7_f

end

end Bruckner.ElementaryRealAnalysis.Chapter03
