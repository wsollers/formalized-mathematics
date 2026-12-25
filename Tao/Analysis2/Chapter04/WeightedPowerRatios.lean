import Tao.Analysis2.Chapter04.ConvergenceThreshold
import Tao.Analysis2.Chapter03.ClosedGeometricSeries

/-! Example 4.1.7 (PDF 81). The coefficient of degree zero vanishes.
Start the ratio test with the term of degree one. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology

def indexTail (x : ℝ) (i : ℕ) := terms 1 (fun n => n) x (1+i)

theorem indexTailFormula (x : ℝ) (i : ℕ) :
    indexTail x i = ((i:ℝ)+1) * (x-1)^(i+1) := by
  simp [indexTail, terms, PowerTerm, definition_4_1_1, Nat.add_comm 1 i]

theorem indexTailNonzero {x : ℝ} (hx : x ≠ 1) (i : ℕ) : indexTail x i ≠ 0 := by
  rw [indexTailFormula]
  exact mul_ne_zero (by positivity) (pow_ne_zero _ (sub_ne_zero.mpr hx))

def absoluteRatios (u : ℕ → ℝ) (i : ℕ) := |u (i+1)| / |u i|

theorem example_4_1_7_ratio {x : ℝ} (hx : x ≠ 1) :
    Tendsto (absoluteRatios (indexTail x)) atTop (𝓝 |x-1|) := by
  have reciprocal := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have limit := (reciprocal.const_add 1).mul_const |x-1|
  rw [add_zero, one_mul] at limit
  apply limit.congr'
  filter_upwards with i
  have distance : 0 < |x-1| := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [absoluteRatios, indexTailFormula, indexTailFormula, abs_mul, abs_mul,
    abs_pow, abs_pow, abs_of_pos (by positivity : 0 < ((i+1:ℕ):ℝ)+1),
    abs_of_pos (by positivity : 0 < (i:ℝ)+1), pow_succ _ (i+1), Nat.cast_succ]
  field_simp

abbrev RatioOfWeightedPowers := @example_4_1_7_ratio

/-- Adding back a finite initial segment changes only the limiting sum. -/
lemma convergenceFromTail {u : ℕ → ℝ} (k : ℕ)
    (tail : Chapter03.NumericalSeriesConverges (fun i => u (k+i))) :
    Chapter03.NumericalSeriesConverges u := by
  obtain ⟨L, limit⟩ := tail
  let initial := ∑ j ∈ Finset.range k, u j
  refine ⟨initial + L, (tendsto_add_atTop_iff_nat k).mp ?_⟩
  apply (limit.const_add initial).congr'
  filter_upwards with n
  rw [Nat.add_comm n k, Finset.sum_range_add]

/-- Once consecutive ratios fall below q < 1, iteration bounds the
remaining terms by a multiple of the geometric series of ratio q. -/
lemma ratioTestConvergence {u : ℕ → ℝ} {L : ℝ} (nonzero : ∀ i, u i ≠ 0)
    (ratios : Tendsto (absoluteRatios u) atTop (𝓝 L)) (below : L < 1) :
    Chapter03.AbsolutelyConvergentNumericalSeries u := by
  obtain ⟨q, larger, smaller⟩ := exists_between (max_lt below zero_lt_one)
  obtain ⟨above, positive⟩ := max_lt_iff.mp larger
  obtain ⟨N, bound⟩ := eventually_atTop.1 (ratios.eventually (gt_mem_nhds above))
  have geometric (n : ℕ) : |u (N+n)| ≤ |u N| * q^n := by
    induction n with
    | zero => simp
    | succ n previous =>
      have step : |u (N+n+1)| ≤ q * |u (N+n)| :=
        ((div_lt_iff₀ (abs_pos.mpr (nonzero _))).mp (bound (N+n) (by omega))).le
      rw [pow_succ, ← mul_assoc, mul_comm _ q]
      exact step.trans (mul_le_mul_of_nonneg_left previous positive.le)
  have comparison : Chapter03.NumericalSeriesConverges (fun i : ℕ => |u N| * q^(i+1)) := by
    obtain ⟨sum, limit⟩ := (Chapter03.p066_l27 positive smaller).2
    refine ⟨|u N| * sum, ?_⟩
    simpa only [Finset.mul_sum] using limit.const_mul |u N|
  apply convergenceFromTail (N+1)
  apply orderedSeriesComparison _ comparison
  intro i
  rw [abs_abs, add_assoc, Nat.add_comm 1 i]
  exact geometric (i+1)

theorem example_4_1_7_inner (x : ℝ) (h : |x-1| < 1) :
    Chapter03.NumericalSeriesConverges (terms 1 (fun n => n) x) := by
  by_cases center : x = 1
  · subst x
    exact ⟨_, (p079_l25 _ _).1⟩
  have absolute := ratioTestConvergence (indexTailNonzero center) (example_4_1_7_ratio center) h
  exact convergenceFromTail 1 (numericalConvergenceOfAbsolute absolute)

abbrev WeightedPowersConvergeInside := example_4_1_7_inner

end

end Tao.Analysis2.Chapter04
